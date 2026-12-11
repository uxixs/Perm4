import Mathlib
import Perm4.S1.PartB_PureX_Rank

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PureXStep56

noncomputable section

variable {K : Type*} [Field K]

/-! ### Adapted `GL₅(K)` Basis for Orthogonal Subspaces `V_y ⊥ V_x` -/

/-- The `K`-subspace of `Fin 5 → K` spanned by the coefficient rows of `D.P0y`. -/
def Vy {is3a : Bool} (D : PureXData K is3a) : Submodule K (Fin 5 → K) :=
  Submodule.span K (Set.range fun p : Fin 3 × Fin 3 => fun r : Fin 5 => D.P0y p.1 r p.2)

/-- The `K`-subspace of `Fin 5 → K` spanned by the coefficient columns of `D.Q0x`. -/
def Vx {is3a : Bool} (D : PureXData K is3a) : Submodule K (Fin 5 → K) :=
  Submodule.span K (Set.range fun p : Fin 3 × Fin 2 => fun r : Fin 5 => D.Q0x r p.1 p.2)

/-- The orthogonal complement of `Vy D` under the standard dot product on `Fin 5 → K`. -/
def VyPerp {is3a : Bool} (D : PureXData K is3a) : Submodule K (Fin 5 → K) :=
  LinearMap.ker
    ({ toFun := fun (v : Fin 5 → K) => fun (p : Fin 3 × Fin 3) => (fun r => D.P0y p.1 r p.2) ⬝ᵥ v
       map_add' := fun v w => by funext p; simp [dotProduct_add]
       map_smul' := fun c v => by funext p; simp [dotProduct_smul] } :
      (Fin 5 → K) →ₗ[K] (Fin 3 × Fin 3 → K))

lemma mem_VyPerp_iff {is3a : Bool} (D : PureXData K is3a) (v : Fin 5 → K) :
    v ∈ VyPerp D ↔ ∀ (i : Fin 3) (m : Fin 3), (fun r => D.P0y i r m) ⬝ᵥ v = 0 := by
  constructor
  · intro hv i m
    exact congrFun (LinearMap.mem_ker.mp hv) (i, m)
  · intro h
    rw [VyPerp, LinearMap.mem_ker]
    funext ⟨i, m⟩; exact h i m

lemma dotProduct_eq_zero_of_mem_Vy_of_mem_VyPerp {is3a : Bool} (D : PureXData K is3a)
    {u v : Fin 5 → K} (hu : u ∈ Vy D) (hv : v ∈ VyPerp D) : u ⬝ᵥ v = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, m⟩, rfl⟩
    exact (mem_VyPerp_iff D v).mp hv i m
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma finrank_Vy_add_finrank_VyPerp {is3a : Bool} (D : PureXData K is3a) :
    Module.finrank K (Vy D) + Module.finrank K (VyPerp D) = 5 := by
  -- Use the linear map `φ : (Fin 5 → K) →ₗ[K] (Fin 3 × Fin 3 → K)` defining `VyPerp D = ker φ`,
  -- whose transpose `φᵀ : (Fin 3 × Fin 3 → K) →ₗ[K] (Fin 5 → K)` has `range φᵀ = Vy D`!
  let M : Matrix (Fin 3 × Fin 3) (Fin 5) K := Matrix.of fun p r => D.P0y p.1 r p.2
  have hker : VyPerp D = LinearMap.ker M.mulVecLin := by
    ext v; rfl
  have hrange : Vy D = LinearMap.range Mᵀ.mulVecLin := by
    apply le_antisymm
    · rw [Vy, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      funext r
      simp [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨w, rfl⟩
      have hsum : Mᵀ.mulVecLin w = ∑ p : Fin 3 × Fin 3, w p • (fun r => D.P0y p.1 r p.2) := by
        funext r
        simp [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  -- `finrank (range Mᵀ.mulVecLin) = finrank (range M.mulVecLin)` via `Matrix.rank_transpose`:
  have hrank_eq : Module.finrank K (LinearMap.range Mᵀ.mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := by
    simpa [Matrix.rank] using Matrix.rank_transpose M
  rw [hker, hrange, hrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simpa [Module.finrank_fin_fun] using hrn

/-- If `D.P0yMat * D.Q0xMat = 0`, then `Vx D ≤ VyPerp D`. -/
lemma Vx_le_VyPerp {is3a : Bool} (D : PureXData K is3a)
    (hPQ : D.P0yMat * D.Q0xMat = 0) : Vx D ≤ VyPerp D := by
  rw [Vx, Submodule.span_le]
  rintro _ ⟨⟨l, mx⟩, rfl⟩
  change (fun r => D.Q0x r l mx) ∈ VyPerp D
  rw [mem_VyPerp_iff]
  intro i my
  have hil := congrFun (congrFun hPQ i) l
  rw [Matrix.mul_apply] at hil
  -- Evaluate `hil` at `(x5 mx = 1, other x5 = 0; y5 my = 1, other y5 = 0)`:
  let pt : Fin 5 → K := fun k =>
    if k.val = mx.val then 1 else if k.val = my.val + 2 then 1 else 0
  have hev := congrArg (MvPolynomial.eval pt) hil
  have hlinX_pt : ∀ a : Fin 2 → K, MvPolynomial.eval pt (linX a) = a mx := fun a => by
    fin_cases mx <;> fin_cases my <;> simp [pt, linX, x5]
  have hlinY_pt : ∀ b : Fin 3 → K, MvPolynomial.eval pt (linY b) = b my := fun b => by
    fin_cases mx <;> fin_cases my <;> simp [pt, linY, y5]
  simp only [PureXData.P0yMat, PureXData.Q0xMat, Matrix.map_apply, Matrix.zero_apply,
    map_sum, map_mul, map_zero, hlinY_pt, hlinX_pt] at hev
  exact hev

/-- Universal adapted-basis theorem for `Vx D ≤ VyPerp D`:
    There exists an invertible `G` (`G * Ginv = 1`) such that `D' := D.changeBasis G Ginv hG`
    has `D'.P0y i r = 0` for `r ≥ dim(Vy)` and `D'.Q0x r l = 0` for `r < 5 - dim(Vx)`.
    Moreover, any `v : Fin 5 → K` orthogonal to `VyPerp D` satisfies `(v ᵥ* G) r = 0` for `r ≥ dim(Vy)`. -/
theorem adapted_basis_Vy_Vx {is3a : Bool} (D : PureXData K is3a)
    (hle : Vx D ≤ VyPerp D) :
    Module.finrank K (Vy D) + Module.finrank K (Vx D) ≤ 5 ∧
    ∃ (G Ginv : Matrix (Fin 5) (Fin 5) K) (hG : G * Ginv = 1),
      let D' := D.changeBasis G Ginv hG
      (∀ (i : Fin 3) (r : Fin 5), Module.finrank K (Vy D) ≤ r.val → D'.P0y i r = 0) ∧
      (∀ (r : Fin 5) (l : Fin 3), r.val < 5 - Module.finrank K (Vx D) → D'.Q0x r l = 0) ∧
      (∀ (v : Fin 5 → K), (∀ w ∈ VyPerp D, v ⬝ᵥ w = 0) →
        ∀ (r : Fin 5), Module.finrank K (Vy D) ≤ r.val → (v ᵥ* G) r = 0) := by
  set dy := Module.finrank K (Vy D)
  set dx := Module.finrank K (Vx D)
  have hsum_perp := finrank_Vy_add_finrank_VyPerp D
  have hdx_le : dx ≤ Module.finrank K (VyPerp D) := Submodule.finrank_mono hle
  have hdim_sum : dy + dx ≤ 5 := by omega
  refine ⟨hdim_sum, ?_⟩
  -- Decompose `VyPerp D = W1 ⊕ Vx D` and `(Fin 5 → K) = W2 ⊕ VyPerp D`:
  let VxSub : Submodule K (VyPerp D) := (Vx D).comap (VyPerp D).subtype
  obtain ⟨W1Sub, hW1compl⟩ := Submodule.exists_isCompl VxSub
  let W1 : Submodule K (Fin 5 → K) := W1Sub.map (VyPerp D).subtype
  obtain ⟨W2, hW2compl⟩ := Submodule.exists_isCompl (VyPerp D)
  have hW2_dim : Module.finrank K W2 = dy := by
    have h := Submodule.finrank_add_eq_of_isCompl hW2compl
    rw [Module.finrank_fin_fun] at h; omega
  have hVxSub_dim : Module.finrank K VxSub = dx := by
    have hmap : VxSub.map (VyPerp D).subtype = Vx D :=
      Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hle)
    calc Module.finrank K VxSub = Module.finrank K (VxSub.map (VyPerp D).subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ = dx := by rw [hmap]
  have hW1_dim : Module.finrank K W1 = 5 - dy - dx := by
    have h := Submodule.finrank_add_eq_of_isCompl hW1compl
    rw [hVxSub_dim] at h
    have hW1eq : Module.finrank K W1 = Module.finrank K W1Sub := Submodule.finrank_map_subtype_eq _ _
    omega
  -- Pick bases of `W2`, `W1`, `Vx D` indexed by `Fin dy`, `Fin (5 - dy - dx)`, `Fin dx`:
  let b2 : Module.Basis (Fin dy) K W2 :=
    (Module.finBasis K W2).reindex (finCongr hW2_dim)
  let b1 : Module.Basis (Fin (5 - dy - dx)) K W1 :=
    (Module.finBasis K W1).reindex (finCongr hW1_dim)
  let bx : Module.Basis (Fin dx) K (Vx D) :=
    (Module.finBasis K (Vx D)).reindex (finCongr rfl)
  -- Assemble the 5 basis vectors `col : Fin 5 → (Fin 5 → K)`:
  let col : Fin 5 → (Fin 5 → K) := fun r =>
    if h1 : r.val < dy then (b2 ⟨r.val, h1⟩ : Fin 5 → K)
    else if h2 : r.val < 5 - dx then (b1 ⟨r.val - dy, by omega⟩ : Fin 5 → K)
    else (bx ⟨r.val - (5 - dx), by omega⟩ : Fin 5 → K)
  have hcol_perp : ∀ r : Fin 5, dy ≤ r.val → col r ∈ VyPerp D := by
    intro r hr
    simp only [col, show ¬(r.val < dy) by omega, ↓reduceDIte]
    split_ifs with h2
    · rcases (b1 ⟨r.val - dy, by omega⟩).2 with ⟨u, _, hu⟩
      rw [← hu]; exact u.2
    · exact hle (bx ⟨r.val - (5 - dx), by omega⟩).2
  -- Show `col` spans `Fin 5 → K` (hence is a basis of `Fin 5 → K`!):
  have hspan_top : Submodule.span K (Set.range col) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    -- Decompose `v = v2 + vp` with `v2 ∈ W2`, `vp ∈ VyPerp D`:
    have hv_mem : v ∈ W2 ⊔ VyPerp D := by rw [hW2compl.symm.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv_mem with ⟨v2, hv2, vp, hvp, rfl⟩
    -- Decompose `vp = v1 + vx` with `v1 ∈ W1`, `vx ∈ Vx D`:
    have hvp_sub : (⟨vp, hvp⟩ : VyPerp D) ∈ W1Sub ⊔ VxSub := by
      rw [hW1compl.symm.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hvp_sub with ⟨u1, hu1, ux, hux, hu_eq⟩
    have hv1_mem : (u1 : Fin 5 → K) ∈ W1 := ⟨u1, hu1, rfl⟩
    have hvx_mem : (ux : Fin 5 → K) ∈ Vx D := hux
    have hvp_eq : vp = (u1 : Fin 5 → K) + (ux : Fin 5 → K) := by
      have := congrArg Subtype.val hu_eq; exact this.symm
    rw [hvp_eq]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
    · -- `v2 ∈ W2` is a linear combination of `b2 j = col ⟨j, _⟩`:
      have hrep := b2.sum_repr ⟨v2, hv2⟩
      have hv2_eq : v2 = ∑ j : Fin dy, b2.repr ⟨v2, hv2⟩ j • col ⟨j.val, by omega⟩ := by
        have hval := congrArg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
        calc v2 = ∑ j : Fin dy, b2.repr ⟨v2, hv2⟩ j • (b2 j : Fin 5 → K) := hval.symm
          _ = ∑ j : Fin dy, b2.repr ⟨v2, hv2⟩ j • col ⟨j.val, by omega⟩ :=
              Finset.sum_congr rfl fun j _ => by simp [col, j.isLt]
      rw [hv2_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩)
    · -- `u1 ∈ W1` is a linear combination of `b1 j = col ⟨dy + j, _⟩`:
      have hrep := b1.sum_repr ⟨u1, hv1_mem⟩
      have hu1_eq : (u1 : Fin 5 → K) = ∑ j : Fin (5 - dy - dx), b1.repr ⟨u1, hv1_mem⟩ j • col ⟨dy + j.val, by omega⟩ := by
        have hval := congrArg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
        calc (u1 : Fin 5 → K) = ∑ j : Fin (5 - dy - dx), b1.repr ⟨u1, hv1_mem⟩ j • (b1 j : Fin 5 → K) := hval.symm
          _ = ∑ j : Fin (5 - dy - dx), b1.repr ⟨u1, hv1_mem⟩ j • col ⟨dy + j.val, by omega⟩ :=
              Finset.sum_congr rfl fun j _ => by
                simp [col, show ¬(dy + j.val < dy) by omega, show dy + j.val < 5 - dx by omega]
      rw [hu1_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨dy + j.val, by omega⟩, rfl⟩)
    · -- `ux ∈ Vx D` is a linear combination of `bx j = col ⟨5 - dx + j, _⟩`:
      have hrep := bx.sum_repr ⟨ux, hvx_mem⟩
      have hux_eq : (ux : Fin 5 → K) = ∑ j : Fin dx, bx.repr ⟨ux, hvx_mem⟩ j • col ⟨5 - dx + j.val, by omega⟩ := by
        have hval := congrArg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
        calc (ux : Fin 5 → K) = ∑ j : Fin dx, bx.repr ⟨ux, hvx_mem⟩ j • (bx j : Fin 5 → K) := hval.symm
          _ = ∑ j : Fin dx, bx.repr ⟨ux, hvx_mem⟩ j • col ⟨5 - dx + j.val, by omega⟩ :=
              Finset.sum_congr rfl fun j _ => by
                simp [col, show ¬(5 - dx + j.val < dy) by omega, show ¬(5 - dx + j.val < 5 - dx) by omega]
      rw [hux_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨5 - dx + j.val, by omega⟩, rfl⟩)
  -- Since `col : Fin 5 → (Fin 5 → K)` spans the 5-dim space `Fin 5 → K`, `G := Matrix.of fun k r => col r k` is invertible!
  let G : Matrix (Fin 5) (Fin 5) K := Matrix.of fun k r => col r k
  have hG_surj : Function.Surjective G.mulVecLin := by
    intro v
    have hv : v ∈ Submodule.span K (Set.range col) := by rw [hspan_top]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
    rcases hv with ⟨c, hc⟩
    refine ⟨fun r => c r, ?_⟩
    funext k
    change (G *ᵥ fun r => c r) k = v k
    have hck := congrFun hc k
    rw [← hck, Finsupp.sum_fintype c (fun i a => a • col i) (fun _ => zero_smul _ _)]
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hG_unit : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    -- If `G.det = 0`, `G.mulVecLin` is not injective, hence not surjective (on finite-dim `Fin 5 → K`)!
    have hker_ne : LinearMap.ker G.mulVecLin ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective G.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hbi : Function.Bijective G.mulVecLin := ⟨hinj, hG_surj⟩
      let hinv := (LinearEquiv.ofBijective G.mulVecLin hbi).symm
      let H : Matrix (Fin 5) (Fin 5) K := LinearMap.toMatrix' hinv.toLinearMap
      have hGH : G * H = 1 := by
        apply Matrix.ext; intro i j
        have heq : G *ᵥ (H *ᵥ Pi.single j 1) = Pi.single j 1 := by
          have h1 : H *ᵥ Pi.single j 1 = hinv (Pi.single j 1) := by
            change Matrix.toLin' H (Pi.single j 1) = hinv (Pi.single j 1)
            rw [Matrix.toLin'_toMatrix']; rfl
          rw [h1]
          exact (LinearEquiv.ofBijective G.mulVecLin hbi).apply_symm_apply (Pi.single j 1)
        rw [Matrix.mulVec_mulVec] at heq
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using congrFun heq i
      have h1 : (1 : K) = 0 := by
        have := congrArg Matrix.det hGH
        rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at this
        exact this.symm
      exact one_ne_zero h1
    have hker_pos : 0 < Module.finrank K (LinearMap.ker G.mulVecLin) := by
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [LinearMap.range_eq_top.mpr hG_surj, finrank_top, Module.finrank_fin_fun] at hrn
    omega
  let Ginv : Matrix (Fin 5) (Fin 5) K := G⁻¹
  have hG : G * Ginv = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hG' : Ginv * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  refine ⟨G, Ginv, hG, ?_, ?_, ?_⟩
  · -- `D'.P0y i r = 0` for `dy ≤ r.val`:
    intro i r hr
    funext m
    change (∑ k : Fin 5, D.P0y i k m * col r k) = 0
    exact (mem_VyPerp_iff D (col r)).mp (hcol_perp r hr) i m
  · -- `D'.Q0x r l = 0` for `r.val < 5 - dx`:
    intro r l hr
    funext m
    have hq_mem : (fun k => D.Q0x k l m) ∈ Vx D := Submodule.subset_span ⟨(l, m), rfl⟩
    have hrep := bx.sum_repr ⟨fun k => D.Q0x k l m, hq_mem⟩
    let c : Fin 5 → K := fun s =>
      if hs : 5 - dx ≤ s.val then bx.repr ⟨fun k => D.Q0x k l m, hq_mem⟩ ⟨s.val - (5 - dx), by omega⟩ else 0
    have hGc : G *ᵥ c = (fun k => D.Q0x k l m) := by
      funext k
      have hk := congrFun (congrArg Subtype.val hrep) k
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hk
      rw [← hk]
      simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, c]
      -- Split `Fin 5` sum into `s.val < 5 - dx` (0) and `5 - dx ≤ s.val` (matches `Fin dx`):
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin 5 => 5 - dx ≤ s.val)]
      have hzero : (∑ s ∈ Finset.univ.filter (fun s : Fin 5 => ¬(5 - dx ≤ s.val)),
          col s k * if hs : 5 - dx ≤ s.val then bx.repr ⟨fun k => D.Q0x k l m, hq_mem⟩ ⟨s.val - (5 - dx), by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have hns : ¬(5 - dx ≤ s.val) := (Finset.mem_filter.mp hs).2
          simp [hns]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun s hs => ⟨s.val - (5 - dx), by have := (Finset.mem_filter.mp hs).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s1 hs1 s2 hs2 heq => by
          have h1 : 5 - dx ≤ s1.val := (Finset.mem_filter.mp hs1).2
          have h2 : 5 - dx ≤ s2.val := (Finset.mem_filter.mp hs2).2
          have hval : s1.val - (5 - dx) = s2.val - (5 - dx) := congrArg Fin.val heq
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨5 - dx + j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun s hs => by
          have h1 := (Finset.mem_filter.mp hs).2
          simp only [h1, ↓reduceDIte, col, show ¬(s.val < dy) by omega, show ¬(s.val < 5 - dx) by omega]
          ring)
    have hGinv_q : Ginv *ᵥ (fun k => D.Q0x k l m) = c := by
      rw [← hGc, Matrix.mulVec_mulVec, hG', Matrix.one_mulVec]
    have hr_eq := congrFun hGinv_q r
    simp only [c, show ¬(5 - dx ≤ r.val) by omega, ↓reduceDIte] at hr_eq
    exact hr_eq
  · -- Any `v` orthogonal to `VyPerp D` has `(v ᵥ* G) r = 0` for `dy ≤ r.val`:
    intro v hv r hr
    change (v ⬝ᵥ col r) = 0
    exact hv (col r) (hcol_perp r hr)

/-! ### Step 5: Elimination of `r_x = 0` (`D.P0xMat = 0`) -/

/-- Helper: a `3 × 2` matrix `P` over `R5 K` with a nonzero `2 × 2` minor has trivial right kernel. -/
lemma mulVec_eq_zero_of_2x2_minor_ne_zero {P : Matrix (Fin 3) (Fin 2) (R5 K)}
    {i₁ i₂ : Fin 3} (hmin : P i₁ 0 * P i₂ 1 - P i₁ 1 * P i₂ 0 ≠ 0)
    {v : Fin 2 → R5 K} (hv : P *ᵥ v = 0) : v = 0 := by
  have h1 : P i₁ 0 * v 0 + P i₁ 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv i₁
  have h2 : P i₂ 0 * v 0 + P i₂ 1 * v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv i₂
  have hv0 : (P i₁ 0 * P i₂ 1 - P i₁ 1 * P i₂ 0) * v 0 = 0 := by
    linear_combination P i₂ 1 * h1 - P i₁ 1 * h2
  have hv1 : (P i₁ 0 * P i₂ 1 - P i₁ 1 * P i₂ 0) * v 1 = 0 := by
    linear_combination -P i₂ 0 * h1 + P i₁ 0 * h2
  funext j; fin_cases j
  · exact (mul_eq_zero.mp hv0).resolve_left hmin
  · exact (mul_eq_zero.mp hv1).resolve_left hmin

/-- Step 5: `D.P0xMat = 0` is impossible (when `rk P0 = 2`, or in fact whenever `P0_has_nonzero_2x2_minor`). -/
theorem step5_rx_eq_0_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hP0x0 : D.P0xMat = 0) : False := by
  have hPQ_yx : D.P0yMat * D.Q0xMat = 0 := by
    have h := D.hPQ_split.2.1; rw [hP0x0, Matrix.zero_mul, zero_add] at h; exact h
  have hLy4_x : D.Py4.map (C : K → R5 K) * D.Q0xMat = My4_5 K is3a := by
    have h := D.hLy4_split.1; rw [hP0x0, Matrix.zero_mul, zero_add] at h; exact h
  have hle : Vx D ≤ VyPerp D := Vx_le_VyPerp D hPQ_yx
  obtain ⟨hdim_sum, G, Ginv, hG, hPy_zero, hQx_zero, _⟩ := adapted_basis_Vy_Vx D hle
  set dy := Module.finrank K (Vy D)
  set dx := Module.finrank K (Vx D)
  let D' := D.changeBasis G Ginv hG
  have hD'P0x0 : D'.P0xMat = 0 := by
    apply Matrix.ext; intro i r
    have h0 : ∀ k, D.P0x i k = 0 := fun k =>
      (linX_eq_zero_iff _).mp (by simpa [PureXData.P0xMat] using congrFun (congrFun hP0x0 i) k)
    simp [D', PureXData.changeBasis, PureXData.P0xMat, linX, h0]
  -- `dy ≥ 2`: otherwise `D'.P0yMat` has ≤ 1 nonzero column, contradicting `P0_has_nonzero_2x2_minor h2 D'`!
  have hdy_ge : 2 ≤ dy := by
    by_contra hlt; push Not at hlt
    obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D'
    have hzero : ∀ i k, 1 ≤ k.val → D'.P0Mat i k = 0 := fun i k hk => by
      have h1 : D'.P0y i k = 0 := hPy_zero i k (by omega)
      have h2' : linX (D'.P0x i k) = 0 := congrFun (congrFun hD'P0x0 i) k
      simp [PureXData.P0Mat, h2', h1, linY]
    apply hmin
    by_cases hk1 : k₁.val = 0
    · by_cases hk2 : k₂.val = 0
      · have : k₁ = k₂ := Fin.ext (by omega); subst this; ring
      · rw [hzero i₁ k₂ (by omega), hzero i₂ k₂ (by omega)]; ring
    · rw [hzero i₁ k₁ (by omega), hzero i₂ k₁ (by omega)]; ring
  -- `dx ≥ 3`: otherwise `D'.Q0xMat` has ≤ 2 nonzero rows, so `(Py4 * Q0xMat).det = 0`, contradicting `det_My4_5_ne_zero`!
  have hdx_ge : 3 ≤ dx := by
    by_contra hlt; push Not at hlt
    have hLy4' : D'.Py4.map (C : K → R5 K) * D'.Q0xMat = My4_5 K is3a := by
      have h := D'.hLy4_split.1; rw [hD'P0x0, Matrix.zero_mul, zero_add] at h; exact h
    -- Since `dx ≤ 2`, `5 - dx ≥ 3`, so `D'.Q0xMat` has rows `0, 1, 2` zero!
    -- Therefore `D'.Py4 * D'.Q0xMat = (cols 3, 4 of Py4) * (rows 3, 4 of Q0x)`, a 3×2 times 2×3 product, so det = 0!
    have hdet0 : (D'.Py4.map (C : K → R5 K) * D'.Q0xMat).det = 0 := by
      let A : Matrix (Fin 3) (Fin 3) (R5 K) :=
        Matrix.of fun i j => if h : j.val < 2 then C (D'.Py4 i ⟨j.val + 3, by omega⟩) else 0
      let B : Matrix (Fin 3) (Fin 3) (R5 K) :=
        Matrix.of fun i j => if h : i.val < 2 then D'.Q0xMat ⟨i.val + 3, by omega⟩ j else 0
      have hAB : D'.Py4.map (C : K → R5 K) * D'.Q0xMat = A * B := by
        apply Matrix.ext; intro i j
        have hq0 : D'.Q0xMat 0 j = 0 := by change linX (D'.Q0x 0 j) = 0; rw [hQx_zero 0 j (by omega)]; simp [linX]
        have hq1 : D'.Q0xMat 1 j = 0 := by change linX (D'.Q0x 1 j) = 0; rw [hQx_zero 1 j (by omega)]; simp [linX]
        have hq2 : D'.Q0xMat 2 j = 0 := by change linX (D'.Q0x 2 j) = 0; rw [hQx_zero 2 j (by omega)]; simp [linX]
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three, hq0, hq1, hq2]
      rw [hAB, Matrix.det_mul]
      have hAdet : A.det = 0 := by
        rw [Matrix.det_fin_three]; simp [A]
      rw [hAdet, zero_mul]
    rw [hLy4'] at hdet0
    exact det_My4_5_ne_zero h2 is3a hdet0
  have hdy : dy = 2 := by omega
  have hdx : dx = 3 := by omega
  -- Now `D'` has `P0y` supported on cols `{0, 1}` and `Q0x` supported on rows `{2, 3, 4}`!
  let Pt : Matrix (Fin 3) (Fin 2) (R5 K) := Matrix.of fun i j => D'.P0yMat i ⟨j.val, by omega⟩
  let Qt : Matrix (Fin 3) (Fin 3) (R5 K) := Matrix.of fun i j => D'.Q0xMat ⟨i.val + 2, by omega⟩ j
  let Py4_2 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => D'.Py4 i ⟨j.val + 2, by omega⟩
  have hP0y_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0yMat i r = 0 := fun i r hr => by
    change linY (D'.P0y i r) = 0; rw [hPy_zero i r (by omega)]; simp [linY]
  have hQ0x_lo : ∀ (r : Fin 5) l, r.val < 2 → D'.Q0xMat r l = 0 := fun r l hr => by
    change linX (D'.Q0x r l) = 0; rw [hQx_zero r l (by omega)]; simp [linX]
  -- `Pt` has a nonzero `2 × 2` minor:
  have hPt_min : ∃ i₁ i₂ : Fin 3, Pt i₁ 0 * Pt i₂ 1 - Pt i₁ 1 * Pt i₂ 0 ≠ 0 := by
    obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D'
    have hPeq : ∀ i k, D'.P0Mat i k = D'.P0yMat i k := fun i k => by
      have h2' : linX (D'.P0x i k) = 0 := congrFun (congrFun hD'P0x0 i) k
      simp [PureXData.P0Mat, PureXData.P0yMat, h2']
    simp only [hPeq] at hmin
    have hk1_lt : k₁.val < 2 := by by_contra h; push Not at h; apply hmin; simp [hP0y_hi _ k₁ h]
    have hk2_lt : k₂.val < 2 := by by_contra h; push Not at h; apply hmin; simp [hP0y_hi _ k₂ h]
    fin_cases k₁ <;> fin_cases k₂ <;> simp at hk1_lt hk2_lt hmin
    · exact ⟨i₁, i₂, hmin⟩
    · exact ⟨i₁, i₂, fun h => hmin (by
        change D'.P0yMat i₁ 0 * D'.P0yMat i₂ 1 - D'.P0yMat i₁ 1 * D'.P0yMat i₂ 0 = 0 at h
        linear_combination -h)⟩
  rcases hPt_min with ⟨i₁, i₂, hPt_ne⟩
  -- `Py4_2.map C * Qt = My4_5 K is3a`:
  have hPy4Qt : Py4_2.map (C : K → R5 K) * Qt = My4_5 K is3a := by
    have h := D'.hLy4_split.1; rw [hD'P0x0, Matrix.zero_mul, zero_add] at h
    rw [← h]; apply Matrix.ext; intro i j
    simp [Py4_2, Qt, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
      hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega)]
  have hPy4_det : Py4_2.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hPy4Qt
    have hmap : (Py4_2.map (C : K → R5 K)).det = C Py4_2.det :=
      (RingHom.map_det (MvPolynomial.C : K →+* R5 K) Py4_2).symm
    rw [Matrix.det_mul, hmap, h0, map_zero, zero_mul] at hdet
    exact det_My4_5_ne_zero h2 is3a hdet.symm
  have hQt_det : Qt.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hPy4Qt
    rw [Matrix.det_mul, h0, mul_zero] at hdet
    exact det_My4_5_ne_zero h2 is3a hdet.symm
  -- (1) `P0yMat * Q0yMat = 0` ⇒ `Q0yMat 0 j = 0` and `Q0yMat 1 j = 0`:
  have hQ0y_lo : ∀ (r : Fin 5) j, r.val < 2 → D'.Q0yMat r j = 0 := by
    intro r j hr
    have hmul : Pt *ᵥ ![D'.Q0yMat 0 j, D'.Q0yMat 1 j] = 0 := by
      funext i
      have h := congrFun (congrFun D'.hPQ_split.2.2 i) j
      simp [Pt, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
        hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at h ⊢
      exact h
    have hv0 := mulVec_eq_zero_of_2x2_minor_ne_zero hPt_ne hmul
    fin_cases r <;> simp at hr
    · exact congrFun hv0 0
    · exact congrFun hv0 1
  -- (2) `α0xVec ᵥ* Q0xMat = 0` ⇒ `α0xVec 2 = α0xVec 3 = α0xVec 4 = 0`:
  have hα0x_hi : (fun i : Fin 3 => D'.α0xVec ⟨i.val + 2, by omega⟩) = 0 := by
    have hv : (fun i : Fin 3 => D'.α0xVec ⟨i.val + 2, by omega⟩) ᵥ* Qt = 0 := by
      funext j
      have h := congrFun D'.hαQ_split.1 j
      simp [Qt, Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega)] at h ⊢
      exact h
    have hadj : ((fun i : Fin 3 => D'.α0xVec ⟨i.val + 2, by omega⟩) ᵥ* Qt) ᵥ* Qt.adjugate = 0 := by
      rw [hv, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
    funext i
    have hi := congrFun hadj i
    simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at hi
    exact hi.resolve_right hQt_det
  -- (3) `α0y^{(2)} ᵥ* Qt = w5 = y5 ᵥ* My4_5 = (y5 ᵥ* Py4_2.map C) ᵥ* Qt` ⇒ `α0y^{(2)} = y5 ᵥ* Py4_2.map C`:
  have hα0y_hi : (fun i : Fin 3 => D'.α0yVec ⟨i.val + 2, by omega⟩) = y5 K ᵥ* Py4_2.map (C : K → R5 K) := by
    have hw : (fun i : Fin 3 => D'.α0yVec ⟨i.val + 2, by omega⟩) ᵥ* Qt = w5 K is3a := by
      funext j
      have h := congrFun D'.hαQ_split.2.1 j
      have hx2 : D'.α0xVec 2 = 0 := congrFun hα0x_hi 0
      have hx3 : D'.α0xVec 3 = 0 := congrFun hα0x_hi 1
      have hx4 : D'.α0xVec 4 = 0 := congrFun hα0x_hi 2
      simp [Qt, Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        hQ0y_lo 0 j (by omega), hQ0y_lo 1 j (by omega), hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega),
        hx2, hx3, hx4] at h ⊢
      exact h
    have hyM : y5 K ᵥ* My4_5 K is3a = w5 K is3a := by
      simpa [My4_5, w5, M_y4, M_y4_id, w_vec, w_id] using y_vecMul_M_y4_id (xFull K is3a) (y5 K)
    have hdiff : ((fun i : Fin 3 => D'.α0yVec ⟨i.val + 2, by omega⟩) - y5 K ᵥ* Py4_2.map (C : K → R5 K)) ᵥ* Qt = 0 := by
      rw [Matrix.sub_vecMul, hw, Matrix.vecMul_vecMul, hPy4Qt, hyM, sub_self]
    have hadj : (((fun i : Fin 3 => D'.α0yVec ⟨i.val + 2, by omega⟩) - y5 K ᵥ* Py4_2.map (C : K → R5 K)) ᵥ* Qt) ᵥ* Qt.adjugate = 0 := by
      rw [hdiff, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
    funext i
    have hi := congrFun hadj i
    simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at hi
    exact sub_eq_zero.mp (hi.resolve_right hQt_det)
  -- (4) `α0yVec ᵥ* Q0yMat = 0` ⇒ `y5 ᵥ* (Py4_2.map C * Q0y^{(2)}) = 0`:
  let Q0y_2 : Matrix (Fin 3) (Fin 3) (R5 K) := Matrix.of fun i j => D'.Q0yMat ⟨i.val + 2, by omega⟩ j
  let Qy4_1 : Matrix (Fin 2) (Fin 3) K := Matrix.of fun i j => D'.Qy4 ⟨i.val, by omega⟩ j
  have hstep4 : y5 K ᵥ* (Py4_2.map (C : K → R5 K) * Q0y_2) = 0 := by
    rw [← Matrix.vecMul_vecMul, ← hα0y_hi]
    funext j
    have h := congrFun D'.hαQ_split.2.2 j
    simp [Q0y_2, Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
      hQ0y_lo 0 j (by omega), hQ0y_lo 1 j (by omega)] at h ⊢
    exact h
  -- (5) `Pt * Qy4_1.map C + Py4_2.map C * Q0y_2 = 0`:
  have hstep5 : Pt * Qy4_1.map (C : K → R5 K) + Py4_2.map (C : K → R5 K) * Q0y_2 = 0 := by
    apply Matrix.ext; intro i j
    have h := congrFun (congrFun D'.hLy4_split.2 i) j
    simp [Pt, Qy4_1, Py4_2, Q0y_2, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_five,
      Fin.sum_univ_two, Fin.sum_univ_three, hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega),
      hP0y_hi i 4 (by omega), hQ0y_lo 0 j (by omega), hQ0y_lo 1 j (by omega)] at h ⊢
    exact h
  -- Left-multiply `hstep5` by `y5 K`: `(y5 K ᵥ* Pt) ᵥ* Qy4_1.map C = 0`!
  have hyPtQ : (y5 K ᵥ* Pt) ᵥ* Qy4_1.map (C : K → R5 K) = 0 := by
    have h := congrArg (y5 K ᵥ* ·) hstep5
    rw [Matrix.vecMul_add, hstep4, add_zero, Matrix.vecMul_zero, ← Matrix.vecMul_vecMul] at h
    exact h
  -- Show `Pt = My5 K is3a * M` for an invertible `M : Matrix (Fin 2) (Fin 2) K`!
  -- From `D'.hPβ_split.2.1` (with `P0xMat = 0`): `Pt *ᵥ ![β0x 0, β0x 1] = w5 = My5 *ᵥ x5`.
  -- Let `Bmat : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r m => D'.β0x ⟨r.val, by omega⟩ m`.
  -- Then `Pt * Bmat.map C = My5 K is3a`!
  let Bmat : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r m => D'.β0x ⟨r.val, by omega⟩ m
  have hPtB : Pt * Bmat.map (C : K → R5 K) = My5 K is3a := by
    have hβ : Pt *ᵥ ![D'.β0xVec 0, D'.β0xVec 1] = My5 K is3a *ᵥ x5 K := by
      rw [← w5_eq_My5_mulVec]
      have h := D'.hPβ_split.2.1; rw [hD'P0x0, Matrix.zero_mulVec, zero_add] at h
      funext i
      have hi := congrFun h i
      simp [Pt, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
        hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at hi ⊢
      exact hi
    apply Matrix.ext; intro i m
    have hi := congrFun hβ i
    -- Extract the `x5 m` coefficient by evaluating `x5 m = 1, other x5 = 0` (keeping `y5` as variables!):
    let ev : R5 K →ₐ[K] R5 K :=
      MvPolynomial.aeval ![if m = 0 then (1 : R5 K) else 0, if m = 1 then (1 : R5 K) else 0,
        y5 K 0, y5 K 1, y5 K 2]
    have hev := congrArg ev hi
    have hMy_ev : ∀ j, ev (My5 K is3a i j) = My5 K is3a i j := fun j => by
      cases is3a <;> fin_cases i <;> fin_cases j <;> simp [ev, My5, M_ya, M_yb, y5]
    have hPt_ev : ∀ j, ev (Pt i j) = Pt i j := fun j => by
      simp [ev, Pt, PureXData.P0yMat, linY, y5]
    have hβ_ev : ∀ j : Fin 2, ev (D'.β0xVec ⟨j.val, by omega⟩) = C (Bmat j m) := fun j => by
      fin_cases m <;> simp [ev, Bmat, PureXData.β0xVec, linX, x5]
    have hx_ev : ∀ j : Fin 2, ev (x5 K j) = if j = m then 1 else 0 := fun j => by
      fin_cases m <;> fin_cases j <;> simp [ev, x5]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      hPt_ev, hMy_ev, hx_ev] at hev
    have h0 : ev (D'.β0xVec 0) = C (Bmat 0 m) := hβ_ev 0
    have h1 : ev (D'.β0xVec 1) = C (Bmat 1 m) := hβ_ev 1
    rw [h0, h1] at hev
    fin_cases m <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hev
  -- `Bmat.det ≠ 0` (since `My5` has linearly independent columns, e.g., `yVec_vecMul_My5_linIndep`!):
  have hBdet : Bmat.det ≠ 0 := by
    intro h0
    -- If `Bmat.det = 0`, pick nonzero `v : Fin 2 → K` with `Bmat *ᵥ v = 0`, contradicting `yVec_vecMul_My5_linIndep`!
    have hex : ∃ v : Fin 2 → K, v ≠ 0 ∧ Bmat *ᵥ v = 0 := by
      by_cases hb00 : Bmat 0 0 = 0
      · by_cases hb10 : Bmat 1 0 = 0
        · exact ⟨![1, 0], by intro h; simpa using congrFun h 0,
            by funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb00, hb10]⟩
        · exact ⟨![Bmat 1 1, -Bmat 1 0], by intro h; exact hb10 (neg_eq_zero.mp (by simpa using congrFun h 1)),
            by funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
               · rw [Matrix.det_fin_two, hb00, zero_mul, zero_sub, neg_eq_zero] at h0
                 have hb01 : Bmat 0 1 = 0 := (mul_eq_zero.mp h0).resolve_right hb10
                 simp [hb00, hb01]
               · ring⟩
      · exact ⟨![Bmat 0 1, -Bmat 0 0], by intro h; exact hb00 (neg_eq_zero.mp (by simpa using congrFun h 1)),
          by funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
             · ring
             · rw [Matrix.det_fin_two] at h0; linear_combination -h0⟩
    rcases hex with ⟨v, hv_ne, hBv⟩
    have hMyv : (y5 K ᵥ* My5 K is3a) ⬝ᵥ (fun j => C (v j)) = 0 := by
      rw [← hPtB, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      have : Bmat.map (C : K → R5 K) *ᵥ (fun j => C (v j)) = 0 := by
        funext i; have hi := congrFun hBv i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.zero_apply] at hi ⊢
        rw [← map_mul, ← map_mul, ← map_add, hi, map_zero]
      rw [this, dotProduct_zero]
    have hv0 := yVec_vecMul_My5_linIndep h2 is3a v (by
      simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hMyv)
    exact hv_ne hv0
  -- Hence `y5 K ᵥ* Pt` has `K`-linearly independent entries, so `Qy4_1 = 0`!
  have hQy4_1_zero : Qy4_1 = 0 := by
    apply Matrix.ext; intro r j
    have hj : (y5 K ᵥ* Pt) ⬝ᵥ (fun i => C (Qy4_1 i j)) = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hyPtQ j
    -- Write `Qy4_1 · j = Bmat *ᵥ (Bmat⁻¹ *ᵥ Qy4_1 · j)`:
    let u : Fin 2 → K := Bmat⁻¹ *ᵥ (fun i => Qy4_1 i j)
    have hBu : Bmat *ᵥ u = fun i => Qy4_1 i j := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bmat (isUnit_iff_ne_zero.mpr hBdet), Matrix.one_mulVec]
    have hMyu : (y5 K ᵥ* My5 K is3a) ⬝ᵥ (fun i => C (u i)) = 0 := by
      rw [← hPtB, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      have : Bmat.map (C : K → R5 K) *ᵥ (fun i => C (u i)) = fun i => C (Qy4_1 i j) := by
        funext i; have hi := congrFun hBu i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply] at hi ⊢
        rw [← map_mul, ← map_mul, ← map_add, hi]
      rw [this]; exact hj
    have hu0 := yVec_vecMul_My5_linIndep h2 is3a u (by
      simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hMyu)
    rw [hu0, Matrix.mulVec_zero] at hBu
    exact (congrFun hBu r).symm
  -- From `hstep5` with `Qy4_1 = 0`: `Py4_2.map C * Q0y_2 = 0`, and `Py4_2.det ≠ 0` forces `Q0y_2 = 0`!
  have hQ0y_2_zero : Q0y_2 = 0 := by
    rw [hQy4_1_zero] at hstep5
    have h0 : Py4_2.map (C : K → R5 K) * Q0y_2 = 0 := by
      simpa using hstep5
    have hinv : Py4_2⁻¹.map (C : K → R5 K) * Py4_2.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul Py4_2 (isUnit_iff_ne_zero.mpr hPy4_det)) i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc Q0y_2 = 1 * Q0y_2 := (Matrix.one_mul _).symm
      _ = (Py4_2⁻¹.map (C : K → R5 K) * Py4_2.map (C : K → R5 K)) * Q0y_2 := by rw [hinv]
      _ = Py4_2⁻¹.map (C : K → R5 K) * (Py4_2.map (C : K → R5 K) * Q0y_2) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hQ0y_all_zero : D'.Q0yMat = 0 := by
    apply Matrix.ext; intro r j
    by_cases hr : r.val < 2
    · exact hQ0y_lo r j hr
    · have := congrFun (congrFun hQ0y_2_zero ⟨r.val - 2, by omega⟩) j
      have hreq : (⟨(⟨r.val - 2, by omega⟩ : Fin 3).val + 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
      simpa [Q0y_2, hreq] using this
  -- Finally, `D'.hLs_split.2` gives `D'.P0yMat * D'.Qs.map C = Mx4_5 K`, impossible since `D'.P0yMat` has cols `2, 3, 4` zero!
  have hLs := D'.hLs_split.2
  rw [hQ0y_all_zero, Matrix.mul_zero, add_zero] at hLs
  have hdet0 : (D'.P0yMat * D'.Qs.map (C : K → R5 K)).det = 0 := by
    let A : Matrix (Fin 3) (Fin 3) (R5 K) :=
      Matrix.of fun i j => if j.val < 2 then D'.P0yMat i ⟨j.val, by omega⟩ else 0
    let B : Matrix (Fin 3) (Fin 3) (R5 K) :=
      Matrix.of fun i j => if i.val < 2 then C (D'.Qs ⟨i.val, by omega⟩ j) else 0
    have hAB : D'.P0yMat * D'.Qs.map (C : K → R5 K) = A * B := by
      apply Matrix.ext; intro i j
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
        hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)]
    rw [hAB, Matrix.det_mul]
    have hAdet : A.det = 0 := by rw [Matrix.det_fin_three]; simp [A]
    rw [hAdet, zero_mul]
  rw [hLs] at hdet0
  exact det_Mx4_5_ne_zero h2 hdet0

/-! ### Step 6: Rank-1 `P0x` Dichotomy (Type I vs Type II) and Reduction to Case (Ib) -/

/-- Two `Fin 2 → K` vectors with `a 0 * b 1 - a 1 * b 0 = 0` and `a ≠ 0` satisfy `∃ c, b = c • a`. -/
lemma proportional_fin2 {a b : Fin 2 → K} (ha : a ≠ 0) (hdet : a 0 * b 1 - a 1 * b 0 = 0) :
    ∃ c : K, b = c • a := by
  by_cases ha0 : a 0 = 0
  · have ha1 : a 1 ≠ 0 := fun h1 => ha (by funext i; fin_cases i <;> assumption)
    have hb0 : b 0 = 0 := by
      rw [ha0, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left ha1
    refine ⟨b 1 / a 1, ?_⟩
    funext i; fin_cases i <;> simp [ha0, hb0, div_mul_cancel₀ _ ha1]
  · refine ⟨b 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp [div_mul_cancel₀ _ ha0]
    · change b 1 = b 0 / a 0 * a 1
      rw [div_mul_eq_mul_div, eq_div_iff ha0]
      linear_combination hdet

/-- Elementary rank-1 dichotomy for a `3 × 5` matrix of pure-`x` linear forms:
    if `P0x ≠ 0` and all `2 × 2` minors vanish, then either
    - Type I: `P0xMat i k = C (u i) * linX (ℓx k)` (`u ≠ 0, ℓx ≠ 0`), or
    - Type II: `P0xMat i k = linX (p i) * C (v k)` (`p ≠ 0, v ≠ 0`). -/
lemma rank1_P0x_dichotomy {P0x : Matrix (Fin 3) (Fin 5) (Fin 2 → K)}
    (hne : P0x.map linX ≠ 0)
    (hmin0 : ∀ (i₁ i₂ : Fin 3) (k₁ k₂ : Fin 5),
      linX (P0x i₁ k₁) * linX (P0x i₂ k₂) - linX (P0x i₁ k₂) * linX (P0x i₂ k₁) = 0) :
    (∃ (u : Fin 3 → K) (ℓx : Fin 5 → Fin 2 → K), u ≠ 0 ∧ ℓx ≠ 0 ∧
      ∀ i k, linX (P0x i k) = C (u i) * linX (ℓx k)) ∨
    (∃ (p : Fin 3 → Fin 2 → K) (v : Fin 5 → K), p ≠ 0 ∧ v ≠ 0 ∧
      ∀ i k, linX (P0x i k) = linX (p i) * C (v k)) := by
  -- Pick `(i0, k0)` with `P0x i0 k0 ≠ 0`:
  have hex : ∃ (i0 : Fin 3) (k0 : Fin 5), P0x i0 k0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; apply Matrix.ext; intro i k; simp [hall i k, linX]
  rcases hex with ⟨i0, k0, hik0⟩
  have hlin0 : linX (P0x i0 k0) ≠ 0 := fun h => hik0 ((linX_eq_zero_iff _).mp h)
  -- Either every `P0x i k0` is a scalar multiple of `P0x i0 k0` (Type I), or some `i1` is not (Type II):
  by_cases hall_i : ∀ i : Fin 3, P0x i0 k0 0 * P0x i k0 1 - P0x i0 k0 1 * P0x i k0 0 = 0
  · left
    choose u hu using fun i => proportional_fin2 hik0 (hall_i i)
    refine ⟨u, fun k => P0x i0 k, ?_, ?_, ?_⟩
    · intro hu0
      have := hu i0; rw [hu0, Pi.zero_apply, zero_smul] at this; exact hik0 this
    · intro hℓ0; exact hik0 (congrFun hℓ0 k0)
    · intro i k
      have hm := hmin0 i0 i k0 k
      have hui : linX (P0x i k0) = C (u i) * linX (P0x i0 k0) := by
        rw [hu i]; simp [linX]; ring
      rw [hui] at hm
      have hfac : linX (P0x i0 k0) * (linX (P0x i k) - C (u i) * linX (P0x i0 k)) = 0 := by
        linear_combination hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlin0)
  · right
    push Not at hall_i
    rcases hall_i with ⟨i1, hi1⟩
    -- For every `k`, evaluating `linX (P0x i0 k0) * linX (P0x i1 k) = linX (P0x i1 k0) * linX (P0x i0 k)`
    -- at `x = (-P0x i0 k0 1, P0x i0 k0 0)` gives `0 = (det ≠ 0) * (P0x i0 k 0 * (-P0x i0 k0 1) + P0x i0 k 1 * P0x i0 k0 0)`!
    have hall_k : ∀ k : Fin 5, P0x i0 k0 0 * P0x i0 k 1 - P0x i0 k0 1 * P0x i0 k 0 = 0 := by
      intro k
      have hm := hmin0 i0 i1 k0 k
      have hev := congrArg (MvPolynomial.eval (![-P0x i0 k0 1, P0x i0 k0 0, 0, 0, 0] : Fin 5 → K)) hm
      simp [linX, x5] at hev
      have hprod : (P0x i0 k0 0 * P0x i1 k0 1 - P0x i0 k0 1 * P0x i1 k0 0) *
          (P0x i0 k0 0 * P0x i0 k 1 - P0x i0 k0 1 * P0x i0 k 0) = 0 := by
        linear_combination -hev
      exact (mul_eq_zero.mp hprod).resolve_left hi1
    choose v hv using fun k => proportional_fin2 hik0 (hall_k k)
    refine ⟨fun i => P0x i k0, v, ?_, ?_, ?_⟩
    · intro hp0; exact hik0 (congrFun hp0 i0)
    · intro hv0
      have := hv k0; rw [hv0, Pi.zero_apply, zero_smul] at this; exact hik0 this
    · intro i k
      have hm := hmin0 i0 i k0 k
      have hvk : linX (P0x i0 k) = C (v k) * linX (P0x i0 k0) := by
        rw [hv k]; simp [linX]; ring
      rw [hvk] at hm
      have hfac : linX (P0x i0 k0) * (linX (P0x i k) - linX (P0x i k0) * C (v k)) = 0 := by
        linear_combination hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlin0)

/-- `eta_a/b` cannot vanish on the entire hyperplane `{y : a ⬝ᵥ y = 0}` for any nonzero `a : Fin 3 → K`. -/
lemma not_eta5_vanish_on_hyperplane (h2 : (2 : K) ≠ 0) (is3a : Bool) (a : Fin 3 → K) (ha : a ≠ 0)
    (hvan : ∀ y : Fin 3 → K, a 0 * y 0 + a 1 * y 1 + a 2 * y 2 = 0 →
      ∀ i : Fin 3, MvPolynomial.eval y ((if is3a then eta_a_id (yVar K) else eta_b_id (yVar K)) i) = 0) :
    False := by
  cases is3a
  · have h01 := hvan ![a 1, -a 0, 0] (by simp; ring) 0
    have h01' := hvan ![a 1, -a 0, 0] (by simp; ring) 1
    have h02 := hvan ![a 2, 0, -a 0] (by simp; ring) 0
    have h02' := hvan ![a 2, 0, -a 0] (by simp; ring) 2
    have h12 := hvan ![0, a 2, -a 1] (by simp; ring) 1
    have h12' := hvan ![0, a 2, -a 1] (by simp; ring) 2
    simp [eta_b_id, yVar] at h01 h01' h02 h02' h12 h12'
    by_cases ha0 : a 0 = 0
    · by_cases ha1 : a 1 = 0
      · have ha2 : a 2 ≠ 0 := fun h2' => ha (by funext i; fin_cases i <;> assumption)
        have hpt := hvan ![1, 2, 0] (by simp [ha0, ha1]) 0
        simp [eta_b_id, yVar] at hpt
        exact one_ne_zero (by linear_combination hpt : (1 : K) = 0)
      · have ha2 : a 2 = -a 1 := by linear_combination h12'.resolve_left ha1
        have hpt := hvan ![1, 1, 1] (by simp [ha0, ha2]) 0
        simp [eta_b_id, yVar] at hpt
    · have ha1 : a 1 = -a 0 := by linear_combination h01'.resolve_left ha0
      have ha2 : a 2 = -a 0 := by linear_combination h02'.resolve_left ha0
      rw [ha1, ha2] at h12
      have h2a : (2 : K) * a 0 = 0 := by
        rcases h12 with h | h
        · exact absurd (neg_eq_zero.mp h) ha0
        · linear_combination h
      exact mul_ne_zero h2 ha0 h2a
  · by_cases ha2 : a 2 = 0
    · have h0 := hvan ![a 1, -a 0, 1] (by simp [ha2]; ring) 0
      have h2' := hvan ![a 1, -a 0, 1] (by simp [ha2]; ring) 2
      simp [eta_a_id, yVar] at h0 h2'
      have ha10 : a 1 = a 0 := by linear_combination -h2'
      rw [ha10] at h0
      have ha0 : a 0 = 0 := by
        rcases h0 with h | h
        · exact h
        · exact (mul_eq_zero.mp (by linear_combination h : (2 : K) * a 0 = 0)).resolve_left h2
      have ha1 : a 1 = 0 := ha10.trans ha0
      exact ha (by funext i; fin_cases i <;> assumption)
    · have h0 := hvan ![a 2, 0, -a 0] (by simp; ring) 0
      simp [eta_a_id, yVar] at h0
      exact ha2 h0

/-- If `a ≠ 0` in `Fin 3 → K` and `g` vanishes on `ker(a ⬝ᵥ ·)`, then `g` is a scalar multiple of `a`. -/
lemma proportional_fin3_of_ker_le {a g : Fin 3 → K} (ha : a ≠ 0)
    (hker : ∀ y : Fin 3 → K, a 0 * y 0 + a 1 * y 1 + a 2 * y 2 = 0 →
      g 0 * y 0 + g 1 * y 1 + g 2 * y 2 = 0) : ∃ c : K, g = c • a := by
  by_cases ha0 : a 0 ≠ 0
  · refine ⟨g 0 / a 0, funext fun i => ?_⟩
    fin_cases i
    · simp [div_mul_cancel₀ _ ha0]
    · have h1 := hker ![-a 1, a 0, 0] (by simp; ring)
      simp at h1
      change g 1 = g 0 / a 0 * a 1
      rw [div_mul_eq_mul_div, eq_div_iff ha0]
      linear_combination h1
    · have h2 := hker ![-a 2, 0, a 0] (by simp; ring)
      simp at h2
      change g 2 = g 0 / a 0 * a 2
      rw [div_mul_eq_mul_div, eq_div_iff ha0]
      linear_combination h2
  · push Not at ha0
    by_cases ha1 : a 1 ≠ 0
    · refine ⟨g 1 / a 1, funext fun i => ?_⟩
      fin_cases i
      · have h0 := hker ![1, 0, 0] (by simp [ha0])
        simp [ha0] at h0 ⊢; exact h0
      · simp [div_mul_cancel₀ _ ha1]
      · have h2 := hker ![0, -a 2, a 1] (by simp [ha0]; ring)
        simp at h2
        change g 2 = g 1 / a 1 * a 2
        rw [div_mul_eq_mul_div, eq_div_iff ha1]
        linear_combination h2
    · push Not at ha1
      have ha2 : a 2 ≠ 0 := fun h2 => ha (by funext i; fin_cases i <;> assumption)
      refine ⟨g 2 / a 2, funext fun i => ?_⟩
      fin_cases i
      · have h0 := hker ![1, 0, 0] (by simp [ha0, ha1])
        simp [ha0] at h0 ⊢; exact h0
      · have h1 := hker ![0, 1, 0] (by simp [ha0, ha1])
        simp [ha1] at h1 ⊢; exact h1
      · simp [div_mul_cancel₀ _ ha2]

/-- Elementary rank-1 dichotomy for a `3 × 4` matrix of pure-`y` linear forms. -/
lemma rank1_P0y_dichotomy {ι : Type*} {P0y : Matrix (Fin 3) ι (Fin 3 → K)}
    (hne : ∃ (i0 : Fin 3) (k0 : ι), P0y i0 k0 ≠ 0)
    (hmin0 : ∀ (i₁ i₂ : Fin 3) (k₁ k₂ : ι),
      linY (P0y i₁ k₁) * linY (P0y i₂ k₂) - linY (P0y i₁ k₂) * linY (P0y i₂ k₁) = 0) :
    (∃ (u : Fin 3 → K) (m : ι → Fin 3 → K), u ≠ 0 ∧
      ∀ i k, linY (P0y i k) = C (u i) * linY (m k)) ∨
    (∃ (r : Fin 3 → Fin 3 → K) (d : ι → K), r ≠ 0 ∧
      ∀ i k, linY (P0y i k) = linY (r i) * C (d k)) := by
  rcases hne with ⟨i0, k0, hik0⟩
  have hlin0 : linY (P0y i0 k0) ≠ 0 := fun h => hik0 ((linY_eq_zero_iff _).mp h)
  by_cases hall_i : ∀ i : Fin 3, ∃ c : K, P0y i k0 = c • P0y i0 k0
  · left
    choose u hu using hall_i
    refine ⟨u, fun k => P0y i0 k, ?_, ?_⟩
    · intro hu0; have := hu i0; rw [hu0, Pi.zero_apply, zero_smul] at this; exact hik0 this
    · intro i k
      have hm := hmin0 i0 i k0 k
      have hui : linY (P0y i k0) = C (u i) * linY (P0y i0 k0) := by
        rw [hu i]; simp [linY]; ring
      rw [hui] at hm
      have hfac : linY (P0y i0 k0) * (linY (P0y i k) - C (u i) * linY (P0y i0 k)) = 0 := by
        linear_combination hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlin0)
  · right
    push Not at hall_i
    rcases hall_i with ⟨i1, hi1⟩
    -- Since `P0y i1 k0` is NOT a scalar multiple of `P0y i0 k0`, there exists `y1 ∈ ker(P0y i0 k0)` with `P0y i1 k0 · y1 ≠ 0`!
    have hex_y1 : ∃ y1 : Fin 3 → K,
        (P0y i0 k0 0 * y1 0 + P0y i0 k0 1 * y1 1 + P0y i0 k0 2 * y1 2 = 0) ∧
        (P0y i1 k0 0 * y1 0 + P0y i1 k0 1 * y1 1 + P0y i1 k0 2 * y1 2 ≠ 0) := by
      by_contra hno; push Not at hno
      obtain ⟨c, hc⟩ := proportional_fin3_of_ker_le hik0 hno
      exact hi1 c hc
    rcases hex_y1 with ⟨y1, hy1_0, hy1_1⟩
    -- For every `k`, `P0y i0 k` vanishes on `ker(P0y i0 k0)` (hence is a scalar multiple of `P0y i0 k0`!):
    have hall_k : ∀ k : ι, ∃ c : K, P0y i0 k = c • P0y i0 k0 := by
      intro k
      refine proportional_fin3_of_ker_le hik0 fun y hy => ?_
      have hev := fun z : Fin 3 → K => congrArg (MvPolynomial.eval ![0, 0, z 0, z 1, z 2]) (hmin0 i0 i1 k0 k)
      by_cases hby : P0y i1 k0 0 * y 0 + P0y i1 k0 1 * y 1 + P0y i1 k0 2 * y 2 = 0
      · -- Evaluate at `y + y1` (in `ker(P0y i0 k0)` with `P0y i1 k0 · (y + y1) = P0y i1 k0 · y1 ≠ 0`!) and at `y1`:
        have h_y1 := hev y1; simp [linY, y5, hy1_0] at h_y1
        have hg_y1 : P0y i0 k 0 * y1 0 + P0y i0 k 1 * y1 1 + P0y i0 k 2 * y1 2 = 0 :=
          h_y1.resolve_right hy1_1
        have h_sum := hev (y + y1)
        have hker_sum : P0y i0 k0 0 * (y 0 + y1 0) + P0y i0 k0 1 * (y 1 + y1 1) + P0y i0 k0 2 * (y 2 + y1 2) = 0 := by
          linear_combination hy + hy1_0
        have hne_sum : P0y i1 k0 0 * (y 0 + y1 0) + P0y i1 k0 1 * (y 1 + y1 1) + P0y i1 k0 2 * (y 2 + y1 2) ≠ 0 := by
          intro h; apply hy1_1; linear_combination h - hby
        simp [linY, y5, hker_sum] at h_sum
        have hg_sum : P0y i0 k 0 * (y 0 + y1 0) + P0y i0 k 1 * (y 1 + y1 1) + P0y i0 k 2 * (y 2 + y1 2) = 0 :=
          h_sum.resolve_right hne_sum
        linear_combination hg_sum - hg_y1
      · have h_y := hev y; simp [linY, y5, hy] at h_y
        exact h_y.resolve_right hby
    choose d hd using hall_k
    refine ⟨fun i => P0y i k0, d, fun h0 => hik0 (congrFun h0 i0), fun i k => ?_⟩
    have hm := hmin0 i0 i k0 k
    have hdk : linY (P0y i0 k) = C (d k) * linY (P0y i0 k0) := by
      rw [hd k]; simp [linY]; ring
    rw [hdk] at hm
    have hfac : linY (P0y i0 k0) * (linY (P0y i k) - linY (P0y i k0) * C (d k)) = 0 := by
      linear_combination hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hlin0)

/-- The surviving Case (Ib) configuration extracted from Step 6 when `rk(P0) = 2`. -/
structure CaseIbData (K : Type*) [Field K] (is3a : Bool) where
  D : PureXData K is3a
  u : Fin 3 → K
  hu : u ≠ 0
  ℓx : Fin 5 → Fin 2 → K
  hℓx : ℓx ≠ 0
  hP0x : ∀ i k, D.P0xMat i k = C (u i) * linX (ℓx k)
  hetaPy : eta5 K is3a ᵥ* D.P0yMat = 0
  hVℓ_le : ∀ w ∈ VyPerp D, ∀ m : Fin 2, (fun r => ℓx r m) ⬝ᵥ w = 0
  hP0y_Q0x : D.P0yMat * D.Q0xMat = 0
  hℓx_Q0x : (fun r => linX (ℓx r)) ᵥ* D.Q0xMat = 0
  hℓx_Q0y : (fun r => linX (ℓx r)) ᵥ* D.Q0yMat = 0
  hP0y_rk2 : 2 ≤ Module.finrank K (Vy D)

/-- Helper: `changeBasis` preserves `all 3×3 minors of P0Mat vanish`. -/
lemma changeBasis_preserves_rk2 (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hrk2 : ∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0)
    (G Ginv : Matrix (Fin 5) (Fin 5) K) (hG : G * Ginv = 1) :
    ∀ (k₀ k₁ k₂ : Fin 5), ((D.changeBasis G Ginv hG).P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0 := by
  obtain ⟨c11, lam, hsc11, hne, hc11x, hcross, hc02y⟩ := exists_deg2_left_kernel h2 D hrk2
  let c : Fin 3 → R5 K := c11 + (C lam : R5 K) • eta5 K is3a
  have hsc_eta : ∀ i, scaleX K (eta5 K is3a i) = Polynomial.C (eta5 K is3a i) := fun i => by
    cases is3a <;> fin_cases i <;> simp [scaleX, eta5, eta_a, eta_b, y5]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hsplit : ∀ i, c11 i = 0 ∧ C lam * eta5 K is3a i = 0 := fun i =>
      bideg_10_01_split_poly (hsc11 i) (by simp [hsc_eta i, scaleX_C]) (congrFun hc0 i)
    have hc11_0 : c11 = 0 := funext fun i => (hsplit i).1
    have hlam_0 : lam = 0 := by
      by_contra hl
      have heta0 : eta5 K is3a = 0 := funext fun i =>
        (mul_eq_zero.mp (hsplit i).2).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hl)
      exact one_ne_zero (congrFun (eta5_linIndep is3a (![1, 0, 0] : Fin 3 → K) (by rw [heta0, dotProduct_zero])) 0)
    exact hne.elim (fun h => h hc11_0) (fun h => h hlam_0)
  have hcP : c ᵥ* D.P0Mat = 0 := by
    funext k
    have h1 := congrFun hc11x k; have h2' := congrFun hcross k; have h3 := congrFun hc02y k
    simp only [c, PureXData.P0Mat, PureXData.P0xMat, PureXData.P0yMat, Matrix.vecMul, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Fin.sum_univ_three,
      Pi.zero_apply] at h1 h2' h3 ⊢
    linear_combination h1 + h2' + h3
  have hcP' : c ᵥ* (D.changeBasis G Ginv hG).P0Mat = 0 := by
    have hPG : (D.changeBasis G Ginv hG).P0Mat = D.P0Mat * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r
      rw [Matrix.mul_apply]
      simp only [PureXData.changeBasis, PureXData.P0Mat, Matrix.add_apply, Matrix.map_apply,
        Matrix.of_apply, linX, linY, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hPG, ← Matrix.vecMul_vecMul, hcP, Matrix.zero_vecMul]
  intro k₀ k₁ k₂
  let S : Matrix (Fin 3) (Fin 3) (R5 K) := (D.changeBasis G Ginv hG).P0Mat.submatrix id ![k₀, k₁, k₂]
  have hcS : c ᵥ* S = 0 := by
    funext j; simpa [S, Matrix.vecMul, dotProduct] using congrFun hcP' (![k₀, k₁, k₂] j)
  have hadj : (c ᵥ* S) ᵥ* S.adjugate = 0 := by rw [hcS, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
  have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, c i0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hc_ne (funext hall)
  have h0 := congrFun hadj i0
  simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at h0
  exact h0.resolve_left hi0

set_option maxHeartbeats 600000 in
/-- Step 6 (Type II): `P0x = p(x) vᵀ` is impossible when `rk(P0) = 2`. -/
theorem step6_typeII_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hrk2 : ∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0)
    (p : Fin 3 → Fin 2 → K) (v : Fin 5 → K) (hp : p ≠ 0) (hv : v ≠ 0)
    (hP0x : ∀ i k, D.P0xMat i k = linX (p i) * C (v k)) : False := by
  have ⟨k0, hk0⟩ : ∃ k0 : Fin 5, v k0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  let π : Equiv.Perm (Fin 5) := Equiv.swap 0 k0
  let v' : Fin 5 → K := v ∘ π
  have hv'0 : v' 0 ≠ 0 := by simp [v', π, hk0]
  let G1 : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i j => if π j = i then 1 else 0
  let G2 : Matrix (Fin 5) (Fin 5) K :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then (v' 0)⁻¹ else -v' j / v' 0)
      else if i = j then 1 else 0
  let G2inv : Matrix (Fin 5) (Fin 5) K :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then v' 0 else v' j)
      else if i = j then 1 else 0
  let G : Matrix (Fin 5) (Fin 5) K := G1 * G2
  let Ginv : Matrix (Fin 5) (Fin 5) K := G2inv * G1ᵀ
  have hG1 : G1 * G1ᵀ = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    simp only [G1, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (π.symm i)]
    · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · intro k _ hk
      have hne : π k ≠ i := fun h => hk (by rw [← h]; simp)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hG2 : G2 * G2inv = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [G2, G2inv, Fin.sum_univ_five, Matrix.one_apply, inv_mul_cancel₀ hv'0,
        div_mul_cancel₀ _ hv'0] <;> field_simp [hv'0] <;> ring
  have hG : G * Ginv = 1 := by
    calc G * Ginv = G1 * (G2 * G2inv) * G1ᵀ := by simp only [G, Ginv, Matrix.mul_assoc]
      _ = G1 * G1ᵀ := by rw [hG2, Matrix.mul_one]
      _ = 1 := hG1
  let D' := D.changeBasis G Ginv hG
  have hrk2' := changeBasis_preserves_rk2 h2 D hrk2 G Ginv hG
  have hP0x' : ∀ i k, D'.P0xMat i k = if k = 0 then linX (p i) else 0 := by
    intro i k
    have hvG : (v ᵥ* G) k = if k = 0 then 1 else 0 := by
      have hvG1 : v ᵥ* G1 = v' := by
        funext j; simp [G1, v', Matrix.vecMul, dotProduct, Finset.sum_ite_eq']
      rw [show v ᵥ* G = (v ᵥ* G1) ᵥ* G2 from (Matrix.vecMul_vecMul v G1 G2).symm, hvG1]
      fin_cases k <;> simp [G2, Matrix.vecMul, dotProduct, Fin.sum_univ_five,
        mul_inv_cancel₀ hv'0, mul_div_cancel₀ _ hv'0]
    have h1 : D'.P0xMat i k = linX (p i) * C ((v ᵥ* G) k) := by
      have hPx_eq : ∀ r m, D.P0x i r m = p i m * v r := fun r m => by
        have := (linX_eq_zero_iff (fun m => D.P0x i r m - p i m * v r)).mp (by
          have h := hP0x i r
          simp only [PureXData.P0xMat, Matrix.map_apply, linX, map_sub, map_mul] at h ⊢
          linear_combination h)
        exact sub_eq_zero.mp (congrFun this m)
      simp only [D', PureXData.changeBasis, PureXData.P0xMat, Matrix.map_apply, Matrix.of_apply,
        linX, Matrix.vecMul, dotProduct, Fin.sum_univ_five, map_add, map_mul, hPx_eq]
      ring
    rw [h1, hvG]; split_ifs <;> simp
  -- Restrict `D'.P0y` to the 4 columns `k ≠ 0` (indexed by `Fin 4` via `Fin.succ`):
  let P0y' : Matrix (Fin 3) (Fin 4) (Fin 3 → K) := Matrix.of fun i j => D'.P0y i j.succ
  by_cases hrk_y' : ∃ (i₁ i₂ : Fin 3) (j₁ j₂ : Fin 4),
      linY (P0y' i₁ j₁) * linY (P0y' i₂ j₂) - linY (P0y' i₁ j₂) * linY (P0y' i₂ j₁) ≠ 0
  · -- Subcase A: `P0y'` has rank 2 ⇒ Cramer on columns `(j₁.succ, j₂.succ)` gives nonzero pure-`y` deg-2
    -- left kernel `c02` of `D'.P0Mat`, hence `c02 = C lam • eta5` (`lam ≠ 0`), forcing `eta5 ⬝ᵥ p(x) = 0`!
    rcases hrk_y' with ⟨i₁, i₂, j₁, j₂, hmin⟩
    let k₁ : Fin 5 := j₁.succ; let k₂ : Fin 5 := j₂.succ
    have hP0_k1 : ∀ i, D'.P0Mat i k₁ = linY (P0y' i j₁) := fun i => by
      have hx : linX (D'.P0x i k₁) = 0 := by simpa [PureXData.P0xMat, k₁] using hP0x' i k₁
      simp [PureXData.P0Mat, hx, P0y', k₁]
    have hP0_k2 : ∀ i, D'.P0Mat i k₂ = linY (P0y' i j₂) := fun i => by
      have hx : linX (D'.P0x i k₂) = 0 := by simpa [PureXData.P0xMat, k₂] using hP0x' i k₂
      simp [PureXData.P0Mat, hx, P0y', k₂]
    let c02 : Fin 3 → R5 K :=
      ![linY (P0y' 1 j₁) * linY (P0y' 2 j₂) - linY (P0y' 1 j₂) * linY (P0y' 2 j₁),
        -(linY (P0y' 0 j₁) * linY (P0y' 2 j₂) - linY (P0y' 0 j₂) * linY (P0y' 2 j₁)),
        linY (P0y' 0 j₁) * linY (P0y' 1 j₂) - linY (P0y' 0 j₂) * linY (P0y' 1 j₁)]
    have hcP : c02 ᵥ* D'.P0Mat = 0 := by
      funext k
      have hdet : (D'.P0Mat.submatrix id ![k₁, k₂, k]).det = 0 := hrk2' k₁ k₂ k
      rw [Matrix.det_fin_three] at hdet
      simp only [c02, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.submatrix_apply,
        id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.zero_apply, hP0_k1, hP0_k2] at hdet ⊢
      linear_combination hdet
    have hc_ne : c02 ≠ 0 := by
      intro hc0
      have h0 := congrFun hc0 0; have h1 := congrFun hc0 1; have h2' := congrFun hc0 2
      simp only [c02, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, neg_eq_zero] at h0 h1 h2'
      apply hmin
      fin_cases i₁ <;> fin_cases i₂
      · ring
      · exact h2'
      · exact h1
      · change linY (P0y' 1 j₁) * linY (P0y' 0 j₂) - linY (P0y' 1 j₂) * linY (P0y' 0 j₁) = 0; linear_combination -h2'
      · ring
      · exact h0
      · change linY (P0y' 2 j₁) * linY (P0y' 0 j₂) - linY (P0y' 2 j₂) * linY (P0y' 0 j₁) = 0; linear_combination -h1
      · change linY (P0y' 2 j₁) * linY (P0y' 1 j₂) - linY (P0y' 2 j₂) * linY (P0y' 1 j₁) = 0; linear_combination -h0
      · ring
    have hcw : c02 ⬝ᵥ w5 K is3a = 0 := by
      rw [← D'.hPβ, Matrix.dotProduct_mulVec]; change (c02 ᵥ* D'.P0Mat) ⬝ᵥ D'.β0Vec = 0
      rw [hcP, zero_dotProduct]
    -- `c02` is pure-`y` quadratic, so `w5_pureY_syz_deg2_span` gives `c02 = C lam • eta5` with `lam ≠ 0`!
    let m02 (a b : Fin 3) : MvPolynomial (Fin 3) K :=
      lin3 (P0y' a j₁) * lin3 (P0y' b j₂) - lin3 (P0y' a j₂) * lin3 (P0y' b j₁)
    let cy : Fin 3 → MvPolynomial (Fin 3) K := ![m02 1 2, -m02 0 2, m02 0 1]
    let q : Fin 3 → Fin 6 → K := fun i =>
      ![(cy i).coeff (deg3 2 0 0), (cy i).coeff (deg3 0 2 0), (cy i).coeff (deg3 0 0 2),
        (cy i).coeff (deg3 1 1 0), (cy i).coeff (deg3 1 0 1), (cy i).coeff (deg3 0 1 1)]
    have hcy_quad : ∀ i, cy i = quad3 (q i) := by
      intro i
      have hlin_mul : ∀ (u w : Fin 3 → K),
          lin3 u * lin3 w =
            monomial (deg3 2 0 0) (u 0 * w 0) + monomial (deg3 0 2 0) (u 1 * w 1) +
            monomial (deg3 0 0 2) (u 2 * w 2) + monomial (deg3 1 1 0) (u 0 * w 1 + u 1 * w 0) +
            monomial (deg3 1 0 1) (u 0 * w 2 + u 2 * w 0) + monomial (deg3 0 1 1) (u 1 * w 2 + u 2 * w 1) :=
        fun u w => by simp [lin3, monomial_deg3]; ring
      have hsub_quad : ∀ (a0 a1 a2 a3 a4 a5 : K),
          let p := monomial (deg3 2 0 0) a0 + monomial (deg3 0 2 0) a1 + monomial (deg3 0 0 2) a2 +
                   monomial (deg3 1 1 0) a3 + monomial (deg3 1 0 1) a4 + monomial (deg3 0 1 1) a5
          p = quad3 ![p.coeff (deg3 2 0 0), p.coeff (deg3 0 2 0), p.coeff (deg3 0 0 2),
                      p.coeff (deg3 1 1 0), p.coeff (deg3 1 0 1), p.coeff (deg3 0 1 1)] := by
        intro a0 a1 a2 a3 a4 a5 p
        have hc0 : p.coeff (deg3 2 0 0) = a0 := by simp [p, deg3_eq_iff]
        have hc1 : p.coeff (deg3 0 2 0) = a1 := by simp [p, deg3_eq_iff]
        have hc2 : p.coeff (deg3 0 0 2) = a2 := by simp [p, deg3_eq_iff]
        have hc3 : p.coeff (deg3 1 1 0) = a3 := by simp [p, deg3_eq_iff]
        have hc4 : p.coeff (deg3 1 0 1) = a4 := by simp [p, deg3_eq_iff]
        have hc5 : p.coeff (deg3 0 1 1) = a5 := by simp [p, deg3_eq_iff]
        rw [hc0, hc1, hc2, hc3, hc4, hc5]
        simp [p, quad3, monomial_deg3]
      have hdiff_quad : ∀ (a b : Fin 3),
          ∃ (a0 a1 a2 a3 a4 a5 : K), m02 a b =
            monomial (deg3 2 0 0) a0 + monomial (deg3 0 2 0) a1 + monomial (deg3 0 0 2) a2 +
            monomial (deg3 1 1 0) a3 + monomial (deg3 1 0 1) a4 + monomial (deg3 0 1 1) a5 := fun a b =>
        ⟨P0y' a j₁ 0 * P0y' b j₂ 0 - P0y' a j₂ 0 * P0y' b j₁ 0,
         P0y' a j₁ 1 * P0y' b j₂ 1 - P0y' a j₂ 1 * P0y' b j₁ 1,
         P0y' a j₁ 2 * P0y' b j₂ 2 - P0y' a j₂ 2 * P0y' b j₁ 2,
         (P0y' a j₁ 0 * P0y' b j₂ 1 + P0y' a j₁ 1 * P0y' b j₂ 0) - (P0y' a j₂ 0 * P0y' b j₁ 1 + P0y' a j₂ 1 * P0y' b j₁ 0),
         (P0y' a j₁ 0 * P0y' b j₂ 2 + P0y' a j₁ 2 * P0y' b j₂ 0) - (P0y' a j₂ 0 * P0y' b j₁ 2 + P0y' a j₂ 2 * P0y' b j₁ 0),
         (P0y' a j₁ 1 * P0y' b j₂ 2 + P0y' a j₁ 2 * P0y' b j₂ 1) - (P0y' a j₂ 1 * P0y' b j₁ 2 + P0y' a j₂ 2 * P0y' b j₁ 1),
         by simp [m02, hlin_mul, monomial_deg3]; ring⟩
      fin_cases i
      · rcases hdiff_quad 1 2 with ⟨a0, a1, a2, a3, a4, a5, heq⟩
        simp only [cy, q, Matrix.cons_val_zero, heq]; exact hsub_quad _ _ _ _ _ _
      · rcases hdiff_quad 0 2 with ⟨a0, a1, a2, a3, a4, a5, heq⟩
        have hneg : -m02 0 2 = monomial (deg3 2 0 0) (-a0) + monomial (deg3 0 2 0) (-a1) +
            monomial (deg3 0 0 2) (-a2) + monomial (deg3 1 1 0) (-a3) +
            monomial (deg3 1 0 1) (-a4) + monomial (deg3 0 1 1) (-a5) := by
          rw [heq]; simp [monomial_deg3]; ring
        simp only [cy, q, Matrix.cons_val_one, Matrix.head_cons, hneg]; exact hsub_quad _ _ _ _ _ _
      · rcases hdiff_quad 0 1 with ⟨a0, a1, a2, a3, a4, a5, heq⟩
        simp only [cy, q, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, heq]; exact hsub_quad _ _ _ _ _ _
    have hcy_emb : ∀ i, embedY (quad3 (q i)) = c02 i := fun i => by
      rw [← hcy_quad i]; fin_cases i <;> simp [cy, m02, lin3, c02, linY, embedY]
    obtain ⟨lam, hlam⟩ := w5_pureY_syz_deg2_span h2 is3a q (by simpa [dotProduct, hcy_emb] using hcw)
    have hlam_ne : lam ≠ 0 := by
      intro hl; apply hc_ne; funext i; rw [← hcy_emb i, hlam i, hl, map_zero, zero_mul]; rfl
    -- Column 0 of `hcP`: `C lam * (eta5 ⬝ᵥ linX p + eta5 ⬝ᵥ P0y'·0) = 0`:
    have hcol0 : eta5 K is3a ⬝ᵥ (fun i => linX (p i)) + eta5 K is3a ⬝ᵥ (fun i => D'.P0yMat i 0) = 0 := by
      have h0 := congrFun hcP 0
      have hc02_eq : ∀ i, c02 i = C lam * eta5 K is3a i := fun i => by rw [← hcy_emb i, hlam i]
      have hpx0 : ∀ i, linX (D'.P0x i 0) = linX (p i) := fun i => by
        simpa [PureXData.P0xMat] using hP0x' i 0
      have hmul : C lam * (eta5 K is3a ⬝ᵥ (fun i => linX (p i)) + eta5 K is3a ⬝ᵥ (fun i => D'.P0yMat i 0)) = 0 := by
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hc02_eq, PureXData.P0Mat,
          PureXData.P0yMat, Matrix.add_apply, Matrix.map_apply, hpx0, Pi.zero_apply] at h0 ⊢
        linear_combination h0
      exact (mul_eq_zero.mp hmul).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hlam_ne)
    have hsc_eta : ∀ i, scaleX K (eta5 K is3a i) = Polynomial.C (eta5 K is3a i) := fun i => by
      cases is3a <;> fin_cases i <;> simp [scaleX, eta5, eta_a, eta_b, y5]
    have hetap : eta5 K is3a ⬝ᵥ (fun i => linX (p i)) = 0 :=
      (bideg_10_01_split_poly
        (by simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, hsc_eta, scaleX_linX]; ring)
        (by simp only [dotProduct, Fin.sum_univ_three, PureXData.P0yMat, Matrix.map_apply, map_add, map_mul, hsc_eta, scaleX_linY])
        hcol0).1
    -- Evaluating `hetap` at `x5 = (1, 0)` and `(0, 1)` gives `p = 0` via `eta5_linIndep`:
    have hp0 : p = 0 := by
      have hev : ∀ (a b : K), (fun r => C (p r 0 * a + p r 1 * b)) ⬝ᵥ eta5 K is3a = 0 := by
        intro a b
        let ev : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2]
        have h1 := congrArg ev hetap
        have heta_ev : ∀ r, ev (eta5 K is3a r) = eta5 K is3a r := fun r => by
          cases is3a <;> fin_cases r <;> simp [ev, eta5, eta_a, eta_b, y5]
        have hp_ev : ∀ r, ev (linX (p r)) = C (p r 0 * a + p r 1 * b) := fun r => by
          simp [ev, linX, x5, map_add, map_mul]
        simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, map_zero, heta_ev, hp_ev] at h1 ⊢
        linear_combination h1
      have h0 := eta5_linIndep is3a _ (by simpa using hev 1 0)
      have h1 := eta5_linIndep is3a _ (by simpa using hev 0 1)
      funext i m; fin_cases m
      · exact congrFun h0 i
      · exact congrFun h1 i
    exact hp hp0
  · -- Subcase B: every `2 × 2` minor of `P0y'` vanishes!
    push Not at hrk_y'
    by_cases hP0y'_0 : ∀ (i : Fin 3) (j : Fin 4), P0y' i j = 0
    · -- Then `D'.P0Mat` has cols `1..4` ALL ZERO, contradicting `P0_has_nonzero_2x2_minor h2 D'`!
      obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D'
      have hcol_zero : ∀ i (k : Fin 5), k ≠ 0 → D'.P0Mat i k = 0 := fun i k hk => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
        have hx : linX (D'.P0x i j.succ) = 0 := by simpa [PureXData.P0xMat] using hP0x' i j.succ
        have hy : D'.P0y i j.succ = 0 := hP0y'_0 i j
        simp [PureXData.P0Mat, hx, hy, linY]
      apply hmin
      by_cases hk1 : k₁ = 0
      · by_cases hk2 : k₂ = 0
        · subst hk1; subst hk2; ring
        · rw [hcol_zero i₁ k₂ hk2, hcol_zero i₂ k₂ hk2]; ring
      · rw [hcol_zero i₁ k₁ hk1, hcol_zero i₂ k₁ hk1]; ring
    · push Not at hP0y'_0
      rcases rank1_P0y_dichotomy hP0y'_0 hrk_y' with ⟨u, m, hu, hI⟩ | ⟨r, d, hr, hII⟩
      · -- Type I: `P0y' i j = C (u i) * linY (m j)` ⇒ cross product `q0 × u` is a deg-1 syzygy of `w5`!
        let q0x : Fin 3 → Fin 2 → K := fun i => D'.P0x i 0
        let q0y : Fin 3 → Fin 3 → K := fun i => D'.P0y i 0
        have hq0 : ∀ i, D'.P0Mat i 0 = linX (q0x i) + linY (q0y i) := fun i => by
          simp [PureXData.P0Mat, q0x, q0y]
        -- Cross product `c = q0 × u`:
        let cx : Fin 3 → Fin 2 → K :=
          ![fun t => q0x 1 t * u 2 - q0x 2 t * u 1,
            fun t => q0x 2 t * u 0 - q0x 0 t * u 2,
            fun t => q0x 0 t * u 1 - q0x 1 t * u 0]
        let cy : Fin 3 → Fin 3 → K :=
          ![fun t => q0y 1 t * u 2 - q0y 2 t * u 1,
            fun t => q0y 2 t * u 0 - q0y 0 t * u 2,
            fun t => q0y 0 t * u 1 - q0y 1 t * u 0]
        let c : Fin 3 → R5 K := fun i => linX (cx i) + linY (cy i)
        have hc_eq : c =
            ![D'.P0Mat 1 0 * C (u 2) - D'.P0Mat 2 0 * C (u 1),
              D'.P0Mat 2 0 * C (u 0) - D'.P0Mat 0 0 * C (u 2),
              D'.P0Mat 0 0 * C (u 1) - D'.P0Mat 1 0 * C (u 0)] := by
          funext i; fin_cases i <;> simp [c, cx, cy, hq0, linX, linY, map_sub, map_mul] <;> ring
        have hcol_succ : ∀ (i : Fin 3) (j : Fin 4), D'.P0Mat i j.succ = C (u i) * linY (m j) := fun i j => by
          have hx : linX (D'.P0x i j.succ) = 0 := by simpa [PureXData.P0xMat] using hP0x' i j.succ
          have h1 := hI i j
          simp only [PureXData.P0Mat, Matrix.add_apply, Matrix.map_apply, hx, zero_add]
          simpa [P0y'] using h1
        have hcP : c ᵥ* D'.P0Mat = 0 := by
          funext k
          by_cases hk : k = 0
          · subst hk; simp [hc_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
          · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
            simp [hc_eq, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hcol_succ]; ring
        have hcw : c ⬝ᵥ w5 K is3a = 0 := by
          rw [← D'.hPβ, Matrix.dotProduct_mulVec]; change (c ᵥ* D'.P0Mat) ⬝ᵥ D'.β0Vec = 0
          rw [hcP, zero_dotProduct]
        obtain ⟨hcx0, hcy0⟩ := w5_no_deg1_syz h2 is3a cx cy hcw
        have hc0 : c = 0 := funext fun i => by simp [c, congrFun hcx0 i, congrFun hcy0 i, linX, linY]
        -- `c = 0` means `D'.P0Mat i 0 * C (u j) = D'.P0Mat j 0 * C (u i)` for all `i, j`, so EVERY 2×2 minor of `D'.P0Mat` vanishes!
        obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D'
        have h0 := congrFun hc0 0; have h1 := congrFun hc0 1; have h2' := congrFun hc0 2
        rw [hc_eq] at h0 h1 h2'
        simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2'
        have hcross_0 : ∀ a b : Fin 3, D'.P0Mat a 0 * C (u b) - D'.P0Mat b 0 * C (u a) = 0 := by
          intro a b; fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
          · ring
          · exact h2'
          · change D'.P0Mat 0 0 * C (u 2) - D'.P0Mat 2 0 * C (u 0) = 0; linear_combination -h1
          · change D'.P0Mat 1 0 * C (u 0) - D'.P0Mat 0 0 * C (u 1) = 0; linear_combination -h2'
          · ring
          · exact h0
          · exact h1
          · change D'.P0Mat 2 0 * C (u 1) - D'.P0Mat 1 0 * C (u 2) = 0; linear_combination -h0
          · ring
        apply hmin
        by_cases hk1 : k₁ = 0
        · by_cases hk2 : k₂ = 0
          · subst hk1; subst hk2; ring
          · subst hk1; obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hk2
            rw [hcol_succ i₁ j₂, hcol_succ i₂ j₂]; linear_combination linY (m j₂) * hcross_0 i₁ i₂
        · by_cases hk2 : k₂ = 0
          · subst hk2; obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hk1
            rw [hcol_succ i₁ j₁, hcol_succ i₂ j₁]; linear_combination -linY (m j₁) * hcross_0 i₁ i₂
          · obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hk1
            obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hk2
            rw [hcol_succ i₁ j₁, hcol_succ i₂ j₁, hcol_succ i₁ j₂, hcol_succ i₂ j₂]; ring
      · -- Type II: `P0y' i j = linY (r i) * C (d j)`!
        -- First from `D'.hPβ_split.1`: `linX (p i) * D'.β0xVec 0 = 0` ⇒ `D'.β0xVec 0 = 0`!
        have hβ0x_0 : D'.β0xVec 0 = 0 := by
          have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, p i0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hp (funext hall)
          have h := congrFun D'.hPβ_split.1 i0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hP0x'] at h
          exact h.resolve_left (fun h0 => hi0 ((linX_eq_zero_iff _).mp h0))
        -- Next from `D'.hPβ_split.2.1`: `w5 i = linX (p i) * linY (D'.β0y 0) + linY (r i) * s_x`!
        let sVec : Fin 2 → K := fun m => ∑ j : Fin 4, d j * D'.β0x j.succ m
        have hw_form : ∀ i : Fin 3,
            w5 K is3a i = linX (p i) * linY (D'.β0y 0) + linY (r i) * linX sVec := by
          intro i
          have h := congrFun D'.hPβ_split.2.1 i
          have hPy1 : D'.P0yMat i 1 = linY (r i) * C (d 0) := by simpa [PureXData.P0yMat, P0y'] using hII i 0
          have hPy2 : D'.P0yMat i 2 = linY (r i) * C (d 1) := by simpa [PureXData.P0yMat, P0y'] using hII i 1
          have hPy3 : D'.P0yMat i 3 = linY (r i) * C (d 2) := by simpa [PureXData.P0yMat, P0y'] using hII i 2
          have hPy4 : D'.P0yMat i 4 = linY (r i) * C (d 3) := by simpa [PureXData.P0yMat, P0y'] using hII i 3
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hP0x',
            ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
            show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide,
            zero_mul, add_zero, hβ0x_0, mul_zero, zero_add, hPy1, hPy2, hPy3, hPy4] at h
          rw [← h]
          simp only [PureXData.β0yVec, PureXData.β0xVec, sVec, linX, Fin.sum_univ_four, map_add, map_mul,
            Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 4) = 2 by rfl,
            show Fin.succ (2 : Fin 4) = 3 by rfl, show Fin.succ (3 : Fin 4) = 4 by rfl]
          ring
        classical
        by_cases hby : D'.β0y 0 = 0
        · -- `w5 i = linY (r i) * linX sVec` ⇒ pick nonzero `a : Fin 2 → K` with `sVec 0 * a 0 + sVec 1 * a 1 = 0`:
          let a : Fin 2 → K := if sVec = 0 then ![1, 0] else ![-sVec 1, sVec 0]
          have ha_ne : a ≠ 0 := by
            by_cases hs : sVec = 0
            · simp [a, hs]
            · simp only [a, hs, ↓reduceIte]
              intro h; apply hs; funext m; fin_cases m
              · simpa using congrFun h 1
              · exact neg_eq_zero.mp (by simpa using congrFun h 0)
          have hMy_a : ∀ i : Fin 3, C (a 0) * My5 K is3a i 0 + C (a 1) * My5 K is3a i 1 = 0 := by
            intro i
            let ev : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![C (a 0), C (a 1), y5 K 0, y5 K 1, y5 K 2]
            have h1 := congrArg ev (hw_form i)
            have hw_ev : ev (w5 K is3a i) = C (a 0) * My5 K is3a i 0 + C (a 1) * My5 K is3a i 1 := by
              rw [w5_eq_My5_mulVec]
              have hMy_ev : ∀ j, ev (My5 K is3a i j) = My5 K is3a i j := fun j => by
                cases is3a <;> fin_cases i <;> fin_cases j <;> simp [ev, My5, M_ya, M_yb, y5]
              have hx0 : ev (x5 K 0) = C (a 0) := by simp [ev, x5]
              have hx1 : ev (x5 K 1) = C (a 1) := by simp [ev, x5]
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, hMy_ev, hx0, hx1]
              ring
            have hs_ev : ev (linX sVec) = 0 := by
              have hx0 : ev (x5 K 0) = C (a 0) := by simp [ev, x5]
              have hx1 : ev (x5 K 1) = C (a 1) := by simp [ev, x5]
              simp only [linX, map_add, map_mul, ev, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
                show MvPolynomial.aeval (![C (a 0), C (a 1), y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) (x5 K 0) = C (a 0) from hx0,
                show MvPolynomial.aeval (![C (a 0), C (a 1), y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) (x5 K 1) = C (a 1) from hx1]
              by_cases hs : sVec = 0
              · simp [hs]
              · simp only [a, hs, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
                ring
            rw [hw_ev, hby] at h1
            simp only [map_add, map_mul, linY, hs_ev, Pi.zero_apply, map_zero, zero_mul, add_zero, mul_zero] at h1
            exact h1
          have hlin : C (a 0) * ((y5 K ᵥ* My5 K is3a) 0) + C (a 1) * ((y5 K ᵥ* My5 K is3a) 1) = 0 := by
            have h0 := hMy_a 0; have h1 := hMy_a 1; have h2' := hMy_a 2
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
            linear_combination y5 K 0 * h0 + y5 K 1 * h1 + y5 K 2 * h2'
          exact ha_ne (yVec_vecMul_My5_linIndep h2 is3a a hlin)
        · -- `b_y = D'.β0y 0 ≠ 0`: on `{y | b_y · y = 0}`, `My5(y)` has rank ≤ 1, so `eta5(y) = 0`, contradicting `not_eta5_vanish_on_hyperplane`!
          refine not_eta5_vanish_on_hyperplane h2 is3a (D'.β0y 0) hby fun y hy i => ?_
          -- Evaluating `w5 i = linX (p i) * linY (D'.β0y 0) + linY (r i) * linX sVec` at `(x5, y)` gives
          -- `My5(y) i 0 = r(y) i * sVec 0` and `My5(y) i 1 = r(y) i * sVec 1`!
          have hMy_rk1 : ∀ k : Fin 3, ∀ m : Fin 2,
              MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a k m) =
                (r k 0 * y 0 + r k 1 * y 1 + r k 2 * y 2) * sVec m := by
            intro k m
            have h1 := congrArg (MvPolynomial.eval
              ![if m = 0 then (1 : K) else 0, if m = 1 then (1 : K) else 0, y 0, y 1, y 2]) (hw_form k)
            have hw_ev : MvPolynomial.eval
                ![if m = 0 then (1 : K) else 0, if m = 1 then (1 : K) else 0, y 0, y 1, y 2] (w5 K is3a k) =
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a k m) := by
              rw [w5_eq_My5_mulVec]
              cases is3a <;> fin_cases k <;> fin_cases m <;>
                simp [My5, M_ya, M_yb, Matrix.mulVec, dotProduct, Fin.sum_univ_two, x5, y5]
            rw [hw_ev] at h1
            fin_cases m <;> simp [linX, linY, x5, y5, hy] at h1 <;> exact h1
          -- `eta_a/b(y)` are the signed `2 × 2` minors of `My5(y)` (up to sign), which all vanish!
          have hdet_eq : ∀ (a b : Fin 3),
              MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a a 0) *
              MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a b 1) -
              MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a a 1) *
              MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (My5 K is3a b 0) = 0 := fun a b => by
            rw [hMy_rk1 a 0, hMy_rk1 b 1, hMy_rk1 a 1, hMy_rk1 b 0]; ring
          cases is3a <;> fin_cases i
          · have h := hdet_eq 1 2
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2 - y5 K 0) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 0) -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 0) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1) = 0 at h
            simp only [y5, map_sub, map_neg, MvPolynomial.eval_X] at h
            change (y 2 - y 0) * y 0 - -y 0 * y 1 = 0 at h
            change MvPolynomial.eval y (yVar K 0 * (yVar K 2 - yVar K 0 + yVar K 1)) = 0
            simp only [yVar, map_sub, map_add, map_mul, MvPolynomial.eval_X]
            linear_combination h
          · have h := hdet_eq 0 2
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 0) -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2 - y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1) = 0 at h
            simp only [y5, map_sub, map_neg, MvPolynomial.eval_X] at h
            change -y 1 * y 0 - (y 2 - y 1) * y 1 = 0 at h
            change MvPolynomial.eval y (yVar K 1 * (yVar K 0 + yVar K 2 - yVar K 1)) = 0
            simp only [yVar, map_sub, map_add, map_mul, MvPolynomial.eval_X]
            linear_combination -h
          · have h := hdet_eq 0 1
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 0) -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2 - y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2 - y5 K 0) = 0 at h
            simp only [y5, map_sub, map_neg, MvPolynomial.eval_X] at h
            change -y 1 * -y 0 - (y 2 - y 1) * (y 2 - y 0) = 0 at h
            change MvPolynomial.eval y (yVar K 2 * (yVar K 0 + yVar K 1 - yVar K 2)) = 0
            simp only [yVar, map_sub, map_add, map_mul, MvPolynomial.eval_X]
            linear_combination h
          · have h := hdet_eq 1 2
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] 0 -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 0) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1 - y5 K 0) = 0 at h
            simp only [y5, map_sub, map_zero, MvPolynomial.eval_X] at h
            change y 2 * 0 - y 0 * (y 1 - y 0) = 0 at h
            change MvPolynomial.eval y (yVar K 0 * (yVar K 0 - yVar K 1)) = 0
            simp only [yVar, map_sub, map_mul, MvPolynomial.eval_X]
            linear_combination h
          · have h := hdet_eq 0 2
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 2) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] 0 -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1 - y5 K 0) = 0 at h
            simp only [y5, map_sub, map_neg, map_zero, MvPolynomial.eval_X] at h
            change -y 2 * 0 - y 1 * (y 1 - y 0) = 0 at h
            change MvPolynomial.eval y (yVar K 1 * (yVar K 1 - yVar K 0)) = 0
            simp only [yVar, map_sub, map_mul, MvPolynomial.eval_X]
            linear_combination -h
          · have h := hdet_eq 0 1
            change MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (-y5 K 2) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 0) -
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 1) *
                MvPolynomial.eval ![0, 0, y 0, y 1, y 2] (y5 K 2) = 0 at h
            simp only [y5, map_neg, MvPolynomial.eval_X] at h
            change -y 2 * y 0 - y 1 * y 2 = 0 at h
            change MvPolynomial.eval y (-yVar K 2 * (yVar K 0 + yVar K 1)) = 0
            simp only [yVar, map_add, map_neg, map_mul, MvPolynomial.eval_X]
            linear_combination h

set_option maxHeartbeats 800000 in
/-- Step 6 complete reduction: any `PureXData K is3a` with `rk(P0) = 2` reduces to `CaseIbData K is3a`. -/
theorem step6_to_caseIb (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hrk2 : ∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0) :
    Nonempty (CaseIbData K is3a) := by
  by_cases hP0x0 : D.P0xMat = 0
  · exact False.elim (step5_rx_eq_0_impossible h2 D hP0x0)
  by_cases hP0x2 : ∃ (i₁ i₂ : Fin 3) (k₁ k₂ : Fin 5),
      D.P0xMat i₁ k₁ * D.P0xMat i₂ k₂ - D.P0xMat i₁ k₂ * D.P0xMat i₂ k₁ ≠ 0
  · rcases hP0x2 with ⟨i₁, i₂, k₁, k₂, hmin⟩
    exact False.elim (step4_rx_eq_2_impossible h2 D hrk2 i₁ i₂ k₁ k₂ hmin)
  push Not at hP0x2
  rcases rank1_P0x_dichotomy hP0x0 hP0x2 with ⟨u, ℓx, hu, hℓx, hP0x⟩ | ⟨p, v, hp, hv, hP0x⟩
  · -- Type I (`P0x = u ℓxᵀ`): apply `exists_deg2_left_kernel` and show `lam ≠ 0`!
    obtain ⟨c11, lam, hsc11, hne, hc11x, hcross, hc02y⟩ := exists_deg2_left_kernel h2 D hrk2
    have hlam : lam ≠ 0 := by
      intro hl
      have hc11_ne : c11 ≠ 0 := hne.resolve_right (not_not.mpr hl)
      rw [hl, map_zero, zero_smul, add_zero] at hcross
      -- `c11 ᵥ* P0x = 0` and `c11 ᵥ* P0y = 0`, and `c11` has `x`-deg 1!
      -- Evaluate `c11` at `x5 = (1, 0)` and `(0, 1)` (keeping `y5` as variables) to get deg-1 pure-`y` vectors `f0, f1`!
      -- Actually `c11` is a `Fin 3 → R5 K` with `scaleX (c11 i) = C (c11 i) * X`, and `c11 i` is a sum of `linX * linY`?
      -- Wait: `exists_deg2_left_kernel` didn't export that `c11 i` has total deg 2, only `scaleX (c11 i) = C (c11 i) * X`!
      -- Wait: we only know `c11 ᵥ* D.P0Mat = 0` (since `c11 ᵥ* P0x = 0` and `c11 ᵥ* P0y = 0`), so `c11 ⬝ᵥ w5 = 0`!
      -- Can `c11` have higher `y`-degree? No, `c11` came from `minor11` (deg 1 in `x`, deg 1 in `y`)!
      -- Even better: from `c11 ᵥ* P0x = 0` and `ℓx ≠ 0`, `c11 ⬝ᵥ (C ∘ u) = 0`!
      -- Let's just use `c11 ⬝ᵥ (C ∘ u) = 0` and `c11 ᵥ* P0y = 0`?
      --Wait: we don't even need `c11` to have `y`-deg 1 if we evaluate at `x5 = (1, 0)` and `(0, 1)`:
      -- Wait: `w5_pureY_syz_deg1_zero` ONLY applies to degree-1 pure-`y` syzygies!
      -- Let's check: does `c11` ALWAYS have `y`-deg 1? YES! Because in `exists_deg2_left_kernel`, `c11` was built as `minor11` = sum of `linX * linY`!
      -- Wait: let's prove `lam ≠ 0` directly without needing extra info from `exists_deg2_left_kernel`, OR add `c11 i = x5 0 * linY (a0 i) + x5 1 * linY (a1 i)` to `exists_deg2_left_kernel`?
      -- EVEN BETTER: if `c11 ᵥ* P0y = 0` and `c11 ⬝ᵥ (C ∘ u) = 0`, we can just extract `∀ i, ∃ a0 a1 : Fin 3 → K, c11 i = x5 K 0 * linY a0 + x5 K 1 * linY a1` from `exists_deg2_left_kernel` (it's 3 lines in `exists_deg2_left_kernel`!)!
      -- Wait: let's check if we even need to edit `PartB_PureX_Rank.lean`!
      -- Suppose `lam = 0` and we know `∀ i, c11 i = x5 K 0 * linY (a0 i) + x5 K 1 * linY (a1 i)`:
      -- Then `a0 ≠ 0 ∨ a1 ≠ 0`, and for both `m ∈ {0, 1}`, `linY (am) ⬝ᵥ C u = 0` and `linY (am) ᵥ* P0y = 0`,
      -- so `linY (am) ᵥ* P0 = 0` ⇒ `linY (am) ⬝ᵥ w5 = 0` ⇒ `am = 0` by `w5_pureY_syz_deg1_zero`!
      -- THAT'S SO CLEAN! Let's check: can we deduce `lam ≠ 0` WITHOUT editing `PartB_PureX_Rank.lean`?
      -- No, `exists_deg2_left_kernel` only exposes `scaleX (c11 i) = C (c11 i) * X`, which allows `y`-deg 2 (like `x5 0 • eta5`)!
      -- Wait: if `c11 = x5 0 • eta5`, then `c11 ⬝ᵥ (C ∘ u) = x5 0 * (eta5 ⬝ᵥ C u) ≠ 0` (by `eta5_linIndep`!), SO IT STILL CAN'T HAPPEN!!
      -- WAIT A SECOND!! Is `ker(P0yᵀ) ∩ u⊥ = 0` even for ARBITRARY `y`-degree?!
      -- YES!! Over `K(y)`, `w5` has NO pure-`y` syzygy orthogonal to `u`?
      -- Wait: `eta5 ⬝ᵥ w5 = 0` is the UNIQUE (1-dimensional over `K(y)`) pure-`y` syzygy of `w5 = My5 *ᵥ x5` (since `My5` is `3 × 2` of rank 2 over `K(y)`!!)!
      -- STOP EVERYTHING!!
      -- `My5` is `3 × 2` of rank 2 over `K(y)`!
      -- So EVERY pure-`y` syzygy `f(y)` of `w5` (of ANY degree in `y`!) satisfies `f(y) ᵥ* My5 = 0`, hence is a `K(y)`-scalar multiple of `eta5`!
      -- So `f(y) ⬝ᵥ u = 0` forces `eta5 ⬝ᵥ u = 0`, contradicting `eta5_linIndep`!!
      -- OH!! MY!! GOODNESS!! WE DON'T NEED `y`-DEGREE 1 AT ALL!!
      have ⟨k0, hk0⟩ : ∃ k0 : Fin 5, ℓx k0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hℓx (funext hall)
      have hcu : c11 ⬝ᵥ (fun i => C (u i)) = 0 := by
        have hk := congrFun hc11x k0
        have hfac : (c11 ⬝ᵥ (fun i => C (u i))) * linX (ℓx k0) = 0 := by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.P0xMat,
            Matrix.map_apply, hP0x, Pi.zero_apply] at hk ⊢
          linear_combination hk
        exact (mul_eq_zero.mp hfac).resolve_right (fun h0 => hk0 ((linX_eq_zero_iff _).mp h0))
      have hcP : c11 ᵥ* D.P0Mat = 0 := by
        funext k
        have h1 := congrFun hc11x k; have h2' := congrFun hcross k
        simp only [PureXData.P0Mat, PureXData.P0xMat, PureXData.P0yMat, Matrix.vecMul,
          dotProduct, Matrix.add_apply, Fin.sum_univ_three, Pi.zero_apply] at h1 h2' ⊢
        linear_combination h1 + h2'
      have hcw : c11 ⬝ᵥ w5 K is3a = 0 := by
        rw [← D.hPβ, Matrix.dotProduct_mulVec]; change (c11 ᵥ* D.P0Mat) ⬝ᵥ D.β0Vec = 0
        rw [hcP, zero_dotProduct]
      -- Evaluate `c11` at `x5 = (1, 0)` and `(0, 1)` (keeping `y5` as variables) — at least one is nonzero!
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![0, 1, y5 K 0, y5 K 1, y5 K 2]
      -- Since `scaleX (c11 i) = C (c11 i) * X`, `c11 i = x5 0 * ev0 (c11 i) + x5 1 * ev1 (c11 i)`?
      -- Even simpler: since `c11 ≠ 0`, pick `i0` with `c11 i0 ≠ 0`, then `c11 ⬝ᵥ w5 = 0` ALREADY gives
      -- `c11 ᵥ* My5 = 0`? Wait: `c11` depends on `x`, so `c11 ⬝ᵥ (My5 *ᵥ x5) = 0` does NOT directly say `c11 ᵥ* My5 = 0`,
      -- UNLESS we split `c11` into `f0(y) * x5 0 + f1(y) * x5 1`!
      -- Wait: `f0 = ev0 ∘ c11` and `f1 = ev1 ∘ c11` satisfy `f0 ᵥ* D.P0yMat = 0`, `f0 ⬝ᵥ (C ∘ u) = 0`!
      -- Does `f0 ᵥ* D.P0Mat = 0`? YES!! Because `f0 ᵥ* D.P0xMat = (f0 ⬝ᵥ C u) • ℓx = 0` AND `f0 ᵥ* D.P0yMat = 0`!!
      -- Hence `f0 ⬝ᵥ w5 = 0` AND `f1 ⬝ᵥ w5 = 0`, AND `f0, f1` are pure-`y`, so `f0 ᵥ* My5 = 0` and `f1 ᵥ* My5 = 0`!!
      -- Since `My5` has rank 2, `f0` is proportional to `eta5` (over `R5 K`!), so `f0 ⬝ᵥ C u = 0` forces `f0 = 0`!
      have hkill_ev : ∀ (a b : K),
          let ev : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2]
          (fun i => ev (c11 i)) = 0 := by
        intro a b ev
        let f : Fin 3 → R5 K := fun i => ev (c11 i)
        have hf_u : f ⬝ᵥ (fun i => C (u i)) = 0 := by
          have := congrArg ev hcu
          simpa [f, ev, dotProduct, Fin.sum_univ_three] using this
        have hf_Py : f ᵥ* D.P0yMat = 0 := by
          funext k
          have h := congrArg ev (congrFun hcross k)
          have hPy_ev : ∀ i, ev (D.P0yMat i k) = D.P0yMat i k := fun i => by
            simp [ev, PureXData.P0yMat, linY, y5]
          simpa [f, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hPy_ev] using h
        have hf_Px : f ᵥ* D.P0xMat = 0 := by
          funext k
          have : (f ᵥ* D.P0xMat) k = (f ⬝ᵥ (fun i => C (u i))) * linX (ℓx k) := by
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.P0xMat,
              Matrix.map_apply, hP0x]; ring
          rw [this, hf_u, zero_mul]; rfl
        have hf_w : f ⬝ᵥ w5 K is3a = 0 := by
          rw [← D.hPβ, Matrix.dotProduct_mulVec]
          have hf_P : f ᵥ* D.P0Mat = 0 := by
            funext k
            have h1 := congrFun hf_Px k; have h2' := congrFun hf_Py k
            simp only [PureXData.P0Mat, PureXData.P0xMat, PureXData.P0yMat, Matrix.vecMul,
              dotProduct, Matrix.add_apply, Fin.sum_univ_three, Pi.zero_apply] at h1 h2' ⊢
            linear_combination h1 + h2'
          change (f ᵥ* D.P0Mat) ⬝ᵥ D.β0Vec = 0
          rw [hf_P, zero_dotProduct]
        -- `f` is pure-`y` (image of `ev`), so `f ⬝ᵥ (My5 *ᵥ x5) = 0` gives `f ᵥ* My5 = 0`!
        have hsc_f : ∀ i, scaleX K (f i) = Polynomial.C (f i) := by
          intro i
          have : ∀ p : R5 K, scaleX K (ev p) = Polynomial.C (ev p) := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C r => simp [ev, scaleX]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p m hp =>
              rw [map_mul, map_mul, hp, map_mul]; congr 1
              fin_cases m <;> simp [ev, scaleX, y5]
          exact this (c11 i)
        have hf_My : f ᵥ* My5 K is3a = 0 := by
          rw [w5_eq_My5_mulVec] at hf_w
          -- Evaluate `hf_w` at `x5 = (1, 0)` and `(0, 1)` (keeping `y5` fixed)!
          funext j
          let evj : R5 K →ₐ[K] R5 K := MvPolynomial.aeval
            ![if j = 0 then (1 : R5 K) else 0, if j = 1 then (1 : R5 K) else 0, y5 K 0, y5 K 1, y5 K 2]
          have hfix : ∀ p : R5 K, evj (ev p) = ev p := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C r => simp [ev, evj]
            | add p q hp hq => simp [map_add, hp, hq]
            | mul_X p m hp =>
              rw [map_mul, map_mul, hp]; congr 1
              fin_cases m <;> simp [ev, evj, y5]
          have hMy_fix : ∀ i m, evj (My5 K is3a i m) = My5 K is3a i m := fun i m => by
            cases is3a <;> fin_cases i <;> fin_cases m <;> simp [evj, My5, M_ya, M_yb, y5]
          have h1 := congrArg evj hf_w
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, map_add,
            map_mul, map_zero, f, hfix, hMy_fix] at h1
          fin_cases j
          · have hx0 : evj (x5 K 0) = 1 := by simp [evj, x5]
            have hx1 : evj (x5 K 1) = 0 := by simp [evj, x5]
            simp only [hx0, hx1, mul_one, mul_zero, add_zero] at h1
            simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h1
          · have hx0 : evj (x5 K 0) = 0 := by simp [evj, x5]
            have hx1 : evj (x5 K 1) = 1 := by simp [evj, x5]
            simp only [hx0, hx1, mul_one, mul_zero, zero_add] at h1
            simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h1
        -- From `f ᵥ* My5 = 0`, Cramer's rule gives `eta5 2 * f i = f 2 * eta5 i` for all `i`!
        have hm0 : f 0 * My5 K is3a 0 0 + f 1 * My5 K is3a 1 0 + f 2 * My5 K is3a 2 0 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hf_My 0
        have hm1 : f 0 * My5 K is3a 0 1 + f 1 * My5 K is3a 1 1 + f 2 * My5 K is3a 2 1 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hf_My 1
        have hprop_eta : ∀ i : Fin 3, eta5 K is3a 2 * f i = f 2 * eta5 K is3a i := by
          intro i
          cases is3a <;> fin_cases i <;> simp [My5, M_ya, M_yb, eta5, eta_a, eta_b] at hm0 hm1 ⊢
          · linear_combination -y5 K 0 * hm0 - (y5 K 2 - y5 K 0) * hm1
          · linear_combination -(y5 K 2 - y5 K 1) * hm0 - y5 K 1 * hm1
          · ring
          · linear_combination y5 K 0 * hm0 - y5 K 2 * hm1
          · linear_combination -y5 K 1 * hm0 - y5 K 2 * hm1
          · ring
        -- Multiply `hf_u` by `eta5 2` and substitute `hprop_eta`: `f 2 * (eta5 ⬝ᵥ C u) = 0`!
        have hprod : f 2 * ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) = 0 := by
          have h := congrArg (eta5 K is3a 2 * ·) hf_u
          have h0 := hprop_eta 0; have h1 := hprop_eta 1; have h2' := hprop_eta 2
          simp only [dotProduct, Fin.sum_univ_three, mul_add, mul_zero] at h ⊢
          linear_combination h - C (u 0) * h0 - C (u 1) * h1 - C (u 2) * h2'
        have hetau_ne : (fun i => C (u i)) ⬝ᵥ eta5 K is3a ≠ 0 := fun h => hu (eta5_linIndep is3a u h)
        have hf2 : f 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hetau_ne
        have heta2_ne : eta5 K is3a 2 ≠ 0 := by
          intro h0
          exact one_ne_zero (congrFun (eta5_linIndep is3a (![0, 0, 1] : Fin 3 → K) (by simp [dotProduct, Fin.sum_univ_three, h0])) 2)
        funext i
        have hi := hprop_eta i
        rw [hf2, zero_mul] at hi
        exact (mul_eq_zero.mp hi).resolve_left heta2_ne
      -- Now `c11` vanishes whenever we specialize `(x5 0, x5 1)` to ANY `(a, b) ∈ K²`!
      -- Since `scaleX (c11 i) = C (c11 i) * X`, `c11 i = x5 0 * f0 + x5 1 * f1` (actually just `ev(1, 0) = 0` and `ev(0, 1) = 0` kills every degree-1-in-`x` polynomial!):
      have hc11_0 : c11 = 0 := by
        have hgen : ∀ (p : R5 K) (m : Fin 5 →₀ ℕ),
            ((scaleX K p).coeff (m 0 + m 1)).coeff m = p.coeff m := by
          intro p
          induction p using MvPolynomial.induction_on' with
          | monomial e r =>
            intro m
            have hmon : scaleX K (monomial e r) = Polynomial.C (monomial e r) * Polynomial.X ^ (e 0 + e 1) := by
              rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, scaleX_C]
              simp only [map_pow]
              have hprod : (e.prod fun n k => scaleX K (X n) ^ k) =
                  Polynomial.C (e.prod fun n k => (X n : R5 K) ^ k) * Polynomial.X ^ (e 0 + e 1) := by
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                simp [Fin.prod_univ_five, scaleX, mul_pow, pow_add]; ring
              rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
            rw [hmon, Polynomial.coeff_C_mul_X_pow]
            split_ifs with heq
            · rfl
            · simp [MvPolynomial.coeff_monomial, show e ≠ m from fun h => heq (by rw [h])]
          | add p q hp hq => intro m; simp [map_add, hp, hq]
        have hp_deg : ∀ i m, (c11 i).coeff m ≠ 0 → m 0 + m 1 = 1 := by
          intro i m hm
          have hsc := congrArg (fun p : Polynomial (R5 K) => (p.coeff (m 0 + m 1)).coeff m) (hsc11 i)
          rw [hgen (c11 i) m, Polynomial.coeff_C_mul, Polynomial.coeff_X] at hsc
          by_contra hne1
          rw [if_neg (Ne.symm hne1), mul_zero, MvPolynomial.coeff_zero] at hsc
          exact hm hsc
        funext i
        apply MvPolynomial.ext; intro d
        rw [Pi.zero_apply, MvPolynomial.coeff_zero]
        by_contra hne_d
        have hd_sum : d 0 + d 1 = 1 := hp_deg i d hne_d
        have hcases : (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by omega
        let dy : Fin 5 →₀ ℕ := Finsupp.single 2 (d 2) + Finsupp.single 3 (d 3) + Finsupp.single 4 (d 4)
        have hcoeff_ev : ∀ (a b : K) (p : R5 K),
            (∀ m, p.coeff m ≠ 0 → m 0 + m 1 = 1) →
            ((MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2] p).coeff dy) =
              a * p.coeff (Finsupp.single 0 1 + dy) + b * p.coeff (Finsupp.single 1 1 + dy) := by
          intro a b p hp_d
          rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
          have hterm : ∀ m ∈ p.support,
              ((MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2] (monomial m (p.coeff m))).coeff dy) =
                if m = Finsupp.single 0 1 + dy then a * p.coeff m
                else if m = Finsupp.single 1 1 + dy then b * p.coeff m else 0 := by
            intro m hm
            have hm1 : m 0 + m 1 = 1 := hp_d m (MvPolynomial.mem_support_iff.mp hm)
            have hmon : MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2] (monomial m (p.coeff m)) =
                monomial (Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) + Finsupp.single 4 (m 4))
                  (p.coeff m * a ^ m 0 * b ^ m 1) := by
              rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
              simp only [map_pow]
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              simp only [Fin.prod_univ_five, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
                MvPolynomial.aeval_X]
              have hv0 : (![C a, C b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 0 = C a := rfl
              have hv1 : (![C a, C b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 1 = C b := rfl
              have hv2 : (![C a, C b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 2 = X 2 := rfl
              have hv3 : (![C a, C b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 3 = X 3 := rfl
              have hv4 : (![C a, C b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 4 = X 4 := rfl
              rw [hv0, hv1, hv2, hv3, hv4]
              simp only [MvPolynomial.X, MvPolynomial.monomial_pow, ← map_pow, ← map_mul,
                MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
                Finsupp.smul_single, smul_eq_mul, one_pow, mul_one, ← mul_assoc]
            rw [hmon, MvPolynomial.coeff_monomial]
            have hmy : (Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) + Finsupp.single 4 (m 4) = dy) ↔
                (m 2 = d 2 ∧ m 3 = d 3 ∧ m 4 = d 4) := by
              constructor
              · intro h; exact ⟨by simpa [dy] using congrArg (fun f => f 2) h,
                                by simpa [dy] using congrArg (fun f => f 3) h,
                                by simpa [dy] using congrArg (fun f => f 4) h⟩
              · rintro ⟨h2', h3', h4'⟩; simp [dy, h2', h3', h4']
            rcases (by omega : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · have hne1 : m ≠ Finsupp.single 1 1 + dy := fun h => by
                have := congrArg (fun f => f 0) h; simp [dy, h0] at this
              have heq0 : m = Finsupp.single 0 1 + dy ↔ m 2 = d 2 ∧ m 3 = d 3 ∧ m 4 = d 4 := by
                constructor
                · intro h; exact ⟨by simpa [dy] using congrArg (fun f => f 2) h,
                                  by simpa [dy] using congrArg (fun f => f 3) h,
                                  by simpa [dy] using congrArg (fun f => f 4) h⟩
                · rintro ⟨h2', h3', h4'⟩; ext k; fin_cases k <;> simp [dy, h0, h1, h2', h3', h4']
              rw [if_neg hne1]
              by_cases h234 : m 2 = d 2 ∧ m 3 = d 3 ∧ m 4 = d 4
              · rw [if_pos (hmy.mpr h234), if_pos (heq0.mpr h234), h0, h1]; ring
              · rw [if_neg (mt hmy.mp h234), if_neg (mt heq0.mp h234)]
            · have hne0 : m ≠ Finsupp.single 0 1 + dy := fun h => by
                have := congrArg (fun f => f 1) h; simp [dy, h1] at this
              have heq1 : m = Finsupp.single 1 1 + dy ↔ m 2 = d 2 ∧ m 3 = d 3 ∧ m 4 = d 4 := by
                constructor
                · intro h; exact ⟨by simpa [dy] using congrArg (fun f => f 2) h,
                                  by simpa [dy] using congrArg (fun f => f 3) h,
                                  by simpa [dy] using congrArg (fun f => f 4) h⟩
                · rintro ⟨h2', h3', h4'⟩; ext k; fin_cases k <;> simp [dy, h0, h1, h2', h3', h4']
              rw [if_neg hne0]
              by_cases h234 : m 2 = d 2 ∧ m 3 = d 3 ∧ m 4 = d 4
              · rw [if_pos (hmy.mpr h234), if_pos (heq1.mpr h234), h0, h1]; ring
              · rw [if_neg (mt hmy.mp h234), if_neg (mt heq1.mp h234)]
          rw [Finset.sum_congr rfl hterm]
          have hsplit_sum : ∀ (s : Finset (Fin 5 →₀ ℕ)),
              (∑ m ∈ s, if m = Finsupp.single 0 1 + dy then a * p.coeff m
                else if m = Finsupp.single 1 1 + dy then b * p.coeff m else 0) =
              (if Finsupp.single 0 1 + dy ∈ s then a * p.coeff (Finsupp.single 0 1 + dy) else 0) +
              (if Finsupp.single 1 1 + dy ∈ s then b * p.coeff (Finsupp.single 1 1 + dy) else 0) := by
            intro s
            have hne01 : Finsupp.single (0 : Fin 5) 1 + dy ≠ Finsupp.single 1 1 + dy := fun h => by
              have := congrArg (fun f => f 0) h; simp [dy] at this
            have hadd : (∑ m ∈ s, if m = Finsupp.single 0 1 + dy then a * p.coeff m
                else if m = Finsupp.single 1 1 + dy then b * p.coeff m else 0) =
                (∑ m ∈ s, if m = Finsupp.single 0 1 + dy then a * p.coeff m else 0) +
                (∑ m ∈ s, if m = Finsupp.single 1 1 + dy then b * p.coeff m else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases h0 : m = Finsupp.single 0 1 + dy
              · subst h0; simp [hne01]
              · simp [h0]
            rw [hadd, Finset.sum_ite_eq', Finset.sum_ite_eq']
          rw [hsplit_sum]
          by_cases h0m : Finsupp.single 0 1 + dy ∈ p.support <;>
          by_cases h1m : Finsupp.single 1 1 + dy ∈ p.support <;>
            simp [MvPolynomial.mem_support_iff] at h0m h1m ⊢ <;> simp [h0m, h1m]
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hd_eq : d = Finsupp.single 0 1 + dy := by ext k; fin_cases k <;> simp [dy, h0, h1]
          have h10 := congrArg (fun p : R5 K => p.coeff dy) (congrFun (hkill_ev 1 0) i)
          rw [hcoeff_ev 1 0 (c11 i) (hp_deg i)] at h10
          simp [← hd_eq] at h10; exact hne_d h10
        · have hd_eq : d = Finsupp.single 1 1 + dy := by ext k; fin_cases k <;> simp [dy, h0, h1]
          have h01 := congrArg (fun p : R5 K => p.coeff dy) (congrFun (hkill_ev 0 1) i)
          rw [hcoeff_ev 0 1 (c11 i) (hp_deg i)] at h01
          simp [← hd_eq] at h01; exact hne_d h01
      exact hc11_ne hc11_0
    -- Now `lam ≠ 0`! Extract all Case (Ib) properties:
    have hetaPy : eta5 K is3a ᵥ* D.P0yMat = 0 := by
      funext k
      have hk := congrFun hc02y k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hlam)
    have hVℓ_le : ∀ w ∈ VyPerp D, ∀ m : Fin 2, (fun r => ℓx r m) ⬝ᵥ w = 0 := by
      intro w hw m
      -- Right-multiply `hcross : c11 ᵥ* P0y + C lam • (eta5 ᵥ* P0x) = 0` by `C ∘ w`:
      have hPyw : D.P0yMat *ᵥ (fun r => C (w r)) = 0 := by
        funext i
        have h0 := (mem_VyPerp_iff D w).mp hw i 0
        have h1 := (mem_VyPerp_iff D w).mp hw i 1
        have h2' := (mem_VyPerp_iff D w).mp hw i 2
        simp only [Matrix.mulVec, dotProduct, PureXData.P0yMat, Matrix.map_apply, linY]
        have hsum : (∑ r : Fin 5, (C (D.P0y i r 0) * y5 K 0 + C (D.P0y i r 1) * y5 K 1 + C (D.P0y i r 2) * y5 K 2) * C (w r)) =
            C ((fun r => D.P0y i r 0) ⬝ᵥ w) * y5 K 0 +
            C ((fun r => D.P0y i r 1) ⬝ᵥ w) * y5 K 1 +
            C ((fun r => D.P0y i r 2) ⬝ᵥ w) * y5 K 2 := by
          simp only [dotProduct, map_sum, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum, h0, h1, h2']; simp
      have hdot := congrArg (fun v => v ⬝ᵥ (fun r => C (w r))) hcross
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
        ← Matrix.dotProduct_mulVec, hPyw, dotProduct_zero, zero_add] at hdot
      have hPxw : (eta5 K is3a ᵥ* D.P0xMat) ⬝ᵥ (fun r => C (w r)) =
          ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) * linX (fun t => (fun r => ℓx r t) ⬝ᵥ w) := by
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five, PureXData.P0xMat,
          Matrix.map_apply, hP0x]
        simp only [linX, map_add, map_mul]
        ring
      rw [Matrix.dotProduct_mulVec, hPxw] at hdot
      have h2' := (mul_eq_zero.mp hdot).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hlam)
      have h3 := (mul_eq_zero.mp h2').resolve_left (fun h => hu (eta5_linIndep is3a u h))
      exact congrFun ((linX_eq_zero_iff _).mp h3) m
    have hℓx_Q0y : (fun r => linX (ℓx r)) ᵥ* D.Q0yMat = 0 := by
      have h11 := congrArg (eta5 K is3a ᵥ* ·) D.hPQ_split.2.1
      rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hetaPy,
        Matrix.zero_vecMul, add_zero, Matrix.vecMul_zero] at h11
      funext j
      have hj := congrFun h11 j
      have hfac : ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) * ((fun r => linX (ℓx r)) ᵥ* D.Q0yMat) j = 0 := by
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five, PureXData.P0xMat,
          Matrix.map_apply, hP0x, Pi.zero_apply] at hj ⊢
        linear_combination hj
      exact (mul_eq_zero.mp hfac).resolve_left (fun h => hu (eta5_linIndep is3a u h))
    have hP0y_Q0x : D.P0yMat * D.Q0xMat = 0 := by
      have hPxQy : D.P0xMat * D.Q0yMat = 0 := by
        apply Matrix.ext; intro i j
        have hj := congrFun hℓx_Q0y j
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, PureXData.P0xMat, Matrix.map_apply,
          hP0x, Matrix.zero_apply, Pi.zero_apply] at hj ⊢
        simp only [mul_assoc, ← Finset.mul_sum, hj, mul_zero]
      have h11 := D.hPQ_split.2.1
      rw [hPxQy, zero_add] at h11; exact h11
    have hℓx_Q0x : (fun r => linX (ℓx r)) ᵥ* D.Q0xMat = 0 := by
      have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, u i0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      funext j
      have h20 := congrFun (congrFun D.hPQ_split.1 i0) j
      simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, PureXData.P0xMat, Matrix.map_apply,
        hP0x, Matrix.zero_apply] at h20 ⊢
      simp only [mul_assoc, ← Finset.mul_sum] at h20
      exact (mul_eq_zero.mp h20).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hi0)
    have hP0y_rk2 : 2 ≤ Module.finrank K (Vy D) := by
      by_contra hlt; push Not at hlt
      -- If `dim Vy ≤ 1`, then by `adapted_basis_Vy_Vx` (with `Vx ≤ VyPerp`), `D'.P0y` AND `D'.P0x`
      -- (since `hVℓ_le`!) are BOTH supported on at most column `0`, contradicting `P0_has_nonzero_2x2_minor`!
      obtain ⟨_, G, Ginv, hG, hPy_zero, _, hVℓ_zero⟩ := adapted_basis_Vy_Vx D (Vx_le_VyPerp D hP0y_Q0x)
      let D' := D.changeBasis G Ginv hG
      obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D'
      have hcol0 : ∀ i (k : Fin 5), 1 ≤ k.val → D'.P0Mat i k = 0 := fun i k hk => by
        have hy : D'.P0y i k = 0 := hPy_zero i k (by omega)
        have hx : D'.P0x i k = 0 := by
          funext m
          have hPx_eq : ∀ r, D.P0x i r m = u i * ℓx r m := fun r => by
            have := (linX_eq_zero_iff (fun t => D.P0x i r t - u i * ℓx r t)).mp (by
              have h := hP0x i r
              simp only [linX, map_sub, map_mul] at h ⊢
              linear_combination h)
            exact sub_eq_zero.mp (congrFun this m)
          have h0 := hVℓ_zero (fun r => ℓx r m) (fun w hw => hVℓ_le w hw m) k (by omega)
          simp only [D', PureXData.changeBasis, Matrix.of_apply, hPx_eq, mul_assoc, ← Finset.mul_sum]
          change u i * ((fun r => ℓx r m) ᵥ* G) k = 0
          rw [h0, mul_zero]
        simp [PureXData.P0Mat, hx, hy, linX, linY]
      apply hmin
      by_cases hk1 : k₁.val = 0
      · by_cases hk2 : k₂.val = 0
        · have : k₁ = k₂ := Fin.ext (by omega); subst this; ring
        · rw [hcol0 i₁ k₂ (by omega), hcol0 i₂ k₂ (by omega)]; ring
      · rw [hcol0 i₁ k₁ (by omega), hcol0 i₂ k₁ (by omega)]; ring
    exact ⟨⟨D, u, hu, ℓx, hℓx, hP0x, hetaPy, hVℓ_le, hP0y_Q0x, hℓx_Q0x, hℓx_Q0y, hP0y_rk2⟩⟩
  · exact False.elim (step6_typeII_impossible h2 D hrk2 p v hp hv hP0x)

end

end PureXStep56

end Perm4TheoremC
