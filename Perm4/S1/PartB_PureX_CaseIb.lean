import Mathlib
import Perm4.S1.PartB_PureX_Step56
import Perm4.S1.PartA_Case1_V4
import Perm4.S1.PartA_Case2_Mixed

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PureXCaseIb

noncomputable section

variable {K : Type*} [Field K]

/-! ### Common Helpers for Case (Ib) in Adapted Basis -/

/-- If `D'` is in adapted basis `(dy, dx)` with `D'.P0xMat i k = C (u i) * linX (ℓx' k)` and
    `Vx D'` has dimension `dx` supported on rows `5 - dx .. 4`, then every column `r` of `D'.Ps`
    with `5 - dx ≤ r.val` is a scalar multiple of `u`. -/
lemma Ps_cols_in_span_u {is3a : Bool} (D' : PureXData K is3a)
    (u : Fin 3 → K) (ℓx' : Fin 5 → Fin 2 → K)
    (hP0x : ∀ i k, D'.P0xMat i k = C (u i) * linX (ℓx' k))
    (dx : ℕ) (hdx_le : dx ≤ 5)
    (hdx_eq : Module.finrank K (Vx D') = dx)
    (hQx_lo : ∀ (r : Fin 5) l, r.val < 5 - dx → D'.Q0x r l = 0) :
    ∀ (r : Fin 5), 5 - dx ≤ r.val → ∃ a : K, ∀ i : Fin 3, D'.Ps i r = u i * a := by
  -- First show `Vx D' = span { Pi.single r 1 | 5 - dx ≤ r.val }`:
  let S : Submodule K (Fin 5 → K) :=
    Submodule.span K (Set.range fun j : Fin dx => (Pi.single ⟨5 - dx + j.val, by omega⟩ (1 : K) : Fin 5 → K))
  have hVx_le_S : Vx D' ≤ S := by
    rw [Vx, Submodule.span_le]
    rintro _ ⟨⟨l, m⟩, rfl⟩
    have hsum : (fun r : Fin 5 => D'.Q0x r l m) =
        ∑ j : Fin dx, D'.Q0x ⟨5 - dx + j.val, by omega⟩ l m •
          (Pi.single ⟨5 - dx + j.val, by omega⟩ (1 : K) : Fin 5 → K) := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hr : r.val < 5 - dx
      · rw [hQx_lo r l hr, Pi.zero_apply]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : r ≠ ⟨5 - dx + j.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      · have hr' : 5 - dx ≤ r.val := by omega
        rw [Finset.sum_eq_single (⟨r.val - (5 - dx), by omega⟩ : Fin dx)]
        · have heq : (⟨5 - dx + (r.val - (5 - dx)), by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
          simp [heq]
        · intro j _ hj
          have hne : r ≠ ⟨5 - dx + j.val, by omega⟩ := fun h => by
            apply hj; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    change (fun r : Fin 5 => D'.Q0x r l m) ∈ S
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hS_dim : Module.finrank K S ≤ dx := by
    calc Module.finrank K S ≤ Fintype.card (Fin dx) := finrank_range_le_card _
      _ = dx := Fintype.card_fin dx
  have hVx_eq_S : Vx D' = S :=
    Submodule.eq_of_le_of_finrank_le hVx_le_S (by omega)
  -- For every generator `v = fun k => D'.Q0x k l m` of `Vx D'`, `D'.Ps *ᵥ v ∈ K • u`:
  have hPs_gen : ∀ (l : Fin 3) (m : Fin 2),
      ∃ a : K, ∀ i : Fin 3, (D'.Ps *ᵥ fun k => D'.Q0x k l m) i = u i * a := by
    intro l m
    refine ⟨-(∑ k : Fin 5, ℓx' k m * D'.Qs k l), fun i => ?_⟩
    have h := congrFun (congrFun D'.hLs_split.1 i) l
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h
    -- Evaluate `h` at `x5 m = 1, other x5 = 0`:
    let pt : Fin 5 → K := fun k => if k.val = m.val then 1 else 0
    have hev := congrArg (MvPolynomial.eval pt) h
    have hlinX_pt : ∀ b : Fin 2 → K, MvPolynomial.eval pt (linX b) = b m := fun b => by
      fin_cases m <;> simp [pt, linX, x5]
    simp only [hP0x, PureXData.Q0xMat, Matrix.map_apply, Matrix.zero_apply, map_add, map_sum,
      map_mul, map_zero, MvPolynomial.eval_C, hlinX_pt] at hev
    simp only [Matrix.mulVec, dotProduct]
    have hfac : u i * (∑ k : Fin 5, ℓx' k m * D'.Qs k l) + (∑ k : Fin 5, D'.Ps i k * D'.Q0x k l m) = 0 := by
      rw [Finset.mul_sum]; simpa [mul_assoc] using hev
    linear_combination hfac
  -- By `Submodule.span_induction`, `∀ v ∈ Vx D', ∃ a : K, ∀ i, (D'.Ps *ᵥ v) i = u i * a`:
  have hPs_mem : ∀ v ∈ Vx D', ∃ a : K, ∀ i : Fin 3, (D'.Ps *ᵥ v) i = u i * a := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨⟨l, m⟩, rfl⟩; exact hPs_gen l m
    | zero => exact ⟨0, fun i => by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨ax, hax⟩; rcases hy with ⟨ay, hay⟩
      exact ⟨ax + ay, fun i => by
        rw [Matrix.mulVec_add, Pi.add_apply, hax i, hay i]; ring⟩
    | smul c x _ hx =>
      rcases hx with ⟨ax, hax⟩
      exact ⟨c * ax, fun i => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hax i]; ring⟩
  intro r hr
  have he_mem : (Pi.single r (1 : K) : Fin 5 → K) ∈ Vx D' := by
    rw [hVx_eq_S]
    have heq : (⟨5 - dx + (r.val - (5 - dx)), by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    rw [← heq]
    exact Submodule.subset_span ⟨⟨r.val - (5 - dx), by omega⟩, rfl⟩
  rcases hPs_mem _ he_mem with ⟨a, ha⟩
  exact ⟨a, fun i => by simpa [Matrix.mulVec_single] using ha i⟩

/-- In adapted basis with `D'.P0y` supported on cols `0, 1` and `eta5 ᵥ* D'.P0yMat = 0` and
    `dim (Vy D') = 2`, the `3 × 2` block `Pt` of `D'.P0yMat` has a nonzero `2 × 2` minor. -/
lemma Pt_2col_has_nonzero_minor {is3a : Bool} (D' : PureXData K is3a)
    (hPy_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0y i r = 0)
    (hetaPy : eta5 K is3a ᵥ* D'.P0yMat = 0)
    (hdy : Module.finrank K (Vy D') = 2) :
    ∃ i₁ i₂ : Fin 3,
      D'.P0yMat i₁ 0 * D'.P0yMat i₂ 1 - D'.P0yMat i₁ 1 * D'.P0yMat i₂ 0 ≠ 0 := by
  by_contra hall; push Not at hall
  let Pt : Matrix (Fin 3) (Fin 2) (Fin 3 → K) := Matrix.of fun i j => D'.P0y i ⟨j.val, by omega⟩
  have hne : ∃ (i0 : Fin 3) (j0 : Fin 2), Pt i0 j0 ≠ 0 := by
    by_contra h0; push Not at h0
    have hVy0 : Vy D' = ⊥ := by
      rw [Vy, Submodule.span_eq_bot]
      rintro _ ⟨⟨i, m⟩, rfl⟩
      funext r
      by_cases hr : r.val < 2
      · have := h0 i ⟨r.val, hr⟩
        exact congrFun this m
      · exact congrFun (hPy_hi i r (by omega)) m
    rw [hVy0, finrank_bot] at hdy; omega
  have hmin0 : ∀ (i₁ i₂ : Fin 3) (j₁ j₂ : Fin 2),
      linY (Pt i₁ j₁) * linY (Pt i₂ j₂) - linY (Pt i₁ j₂) * linY (Pt i₂ j₁) = 0 := by
    intro i₁ i₂ j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · ring
    · exact hall i₁ i₂
    · change D'.P0yMat i₁ 1 * D'.P0yMat i₂ 0 - D'.P0yMat i₁ 0 * D'.P0yMat i₂ 1 = 0
      linear_combination -hall i₁ i₂
    · ring
  rcases rank1_P0y_dichotomy hne hmin0 with ⟨u', m, hu', hI⟩ | ⟨r, d, _, hII⟩
  · -- `Pt i j = C (u' i) * linY (m j)`: then `eta5 ᵥ* D'.P0yMat = 0` forces `eta5 ⬝ᵥ C u' = 0`!
    rcases hne with ⟨i0, j0, hj0⟩
    have hm_ne : linY (m j0) ≠ 0 := by
      intro hm0
      have := hI i0 j0; rw [hm0, mul_zero] at this
      exact hj0 ((linY_eq_zero_iff _).mp this)
    have h0 := congrFun hetaPy ⟨j0.val, by omega⟩
    have hfac : ((fun i => C (u' i)) ⬝ᵥ eta5 K is3a) * linY (m j0) = 0 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.P0yMat, Matrix.map_apply,
        Pi.zero_apply] at h0 ⊢
      have h0' := hI 0 j0; have h1' := hI 1 j0; have h2' := hI 2 j0
      simp only [Pt, Matrix.of_apply] at h0' h1' h2'
      rw [h0', h1', h2'] at h0
      linear_combination h0
    exact hu' (eta5_linIndep is3a u' ((mul_eq_zero.mp hfac).resolve_right hm_ne))
  · -- `Pt i j = linY (r i) * C (d j)`: then every row `(D'.P0y i · m)` is a scalar multiple of `![d 0, d 1, 0, 0, 0]`,
    -- so `dim (Vy D') ≤ 1`, contradicting `hdy = 2`!
    let v0 : Fin 5 → K := fun k => if hk : k.val < 2 then d ⟨k.val, hk⟩ else 0
    have hle : Vy D' ≤ Submodule.span K {v0} := by
      rw [Vy, Submodule.span_le]
      rintro _ ⟨⟨i, m⟩, rfl⟩
      change (fun k : Fin 5 => D'.P0y i k m) ∈ Submodule.span K {v0}
      rw [Submodule.mem_span_singleton]
      refine ⟨r i m, ?_⟩
      funext k
      by_cases hk : k.val < 2
      · have h1 := hII i ⟨k.val, hk⟩
        have hcoeff := (linY_eq_zero_iff (fun t => D'.P0y i k t - r i t * d ⟨k.val, hk⟩)).mp (by
          simp only [Pt, Matrix.of_apply, linY, map_sub, map_mul] at h1 ⊢
          linear_combination h1)
        have hkm : D'.P0y i k m = r i m * d ⟨k.val, hk⟩ := sub_eq_zero.mp (congrFun hcoeff m)
        change r i m * v0 k = D'.P0y i k m
        rw [hkm]; dsimp only [v0]; rw [dif_pos hk]
      · have h0 := congrFun (hPy_hi i k (by omega)) m
        change r i m * v0 k = D'.P0y i k m
        rw [h0]; dsimp only [v0]; rw [dif_neg hk]; simp
    have hdim_le : Module.finrank K (Vy D') ≤ 1 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({v0} : Set (Fin 5 → K))).trans (by simp))
    omega

/-- Helper: `changeBasis` preserves `finrank (Vy D)` and `finrank (Vx D)`. -/
lemma finrank_Vy_changeBasis {is3a : Bool} (D : PureXData K is3a)
    (G Ginv : Matrix (Fin 5) (Fin 5) K) (hG : G * Ginv = 1) :
    Module.finrank K (Vy (D.changeBasis G Ginv hG)) = Module.finrank K (Vy D) := by
  have hG' : Ginv * G = 1 := mul_eq_one_comm.mp hG
  let e : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun v => v ᵥ* G
      invFun := fun v => v ᵥ* Ginv
      map_add' := fun v w => by simp [Matrix.add_vecMul]
      map_smul' := fun c v => by simp [Matrix.smul_vecMul]
      left_inv := fun v => by simp [Matrix.vecMul_vecMul, hG]
      right_inv := fun v => by simp [Matrix.vecMul_vecMul, hG'] }
  have hmap : (Vy D).map e.toLinearMap = Vy (D.changeBasis G Ginv hG) := by
    rw [Vy, Vy, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Prod.exists, e,
      LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PureXData.changeBasis]
    constructor
    · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨a, b, funext fun r => by simp [Matrix.vecMul, dotProduct]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨fun r => D.P0y a r b, ⟨a, b, rfl⟩, funext fun r => by simp [Matrix.vecMul, dotProduct]⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

lemma finrank_Vx_changeBasis {is3a : Bool} (D : PureXData K is3a)
    (G Ginv : Matrix (Fin 5) (Fin 5) K) (hG : G * Ginv = 1) :
    Module.finrank K (Vx (D.changeBasis G Ginv hG)) = Module.finrank K (Vx D) := by
  have hG' : Ginv * G = 1 := mul_eq_one_comm.mp hG
  let e : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
    { toFun := fun v => Ginv *ᵥ v
      invFun := fun v => G *ᵥ v
      map_add' := fun v w => Matrix.mulVec_add Ginv v w
      map_smul' := fun c v => Matrix.mulVec_smul Ginv c v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, hG]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, hG'] }
  have hmap : (Vx D).map e.toLinearMap = Vx (D.changeBasis G Ginv hG) := by
    rw [Vx, Vx, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Prod.exists, e,
      LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PureXData.changeBasis]
    constructor
    · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨a, b, funext fun r => by simp [Matrix.mulVec, dotProduct]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨fun r => D.Q0x r a b, ⟨a, b, rfl⟩, funext fun r => by simp [Matrix.mulVec, dotProduct]⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-! ### Part C Step 3: Elimination of `(dim V_y, dim V_x) = (2, 3)` -/

set_option maxHeartbeats 400000 in
theorem caseIb_23_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D' : PureXData K is3a)
    (u : Fin 3 → K) (hu : u ≠ 0) (ℓx' : Fin 5 → Fin 2 → K)
    (hP0x : ∀ i k, D'.P0xMat i k = C (u i) * linX (ℓx' k))
    (hetaPy : eta5 K is3a ᵥ* D'.P0yMat = 0)
    (hdy : Module.finrank K (Vy D') = 2)
    (hdx : Module.finrank K (Vx D') = 3)
    (hPy_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0y i r = 0)
    (hQx_lo : ∀ (r : Fin 5) l, r.val < 2 → D'.Q0x r l = 0) : False := by
  have hP0y_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0yMat i r = 0 := fun i r hr => by
    simp [PureXData.P0yMat, hPy_hi i r hr, linY]
  obtain ⟨i₁, i₂, hPt_ne⟩ := Pt_2col_has_nonzero_minor D' hPy_hi hetaPy hdy
  -- `P0yMat * Q0yMat = 0` ⇒ `Q0yMat 0 j = Q0yMat 1 j = 0`:
  let Pt : Matrix (Fin 3) (Fin 2) (R5 K) := Matrix.of fun i j => D'.P0yMat i ⟨j.val, by omega⟩
  have hQ0y_lo : ∀ (r : Fin 5) j, r.val < 2 → D'.Q0yMat r j = 0 := by
    intro r j hr
    have hmul : Pt *ᵥ ![D'.Q0yMat 0 j, D'.Q0yMat 1 j] = 0 := by
      funext i
      have h := congrFun (congrFun D'.hPQ_split.2.2 i) j
      simp [Pt, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
        hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at h ⊢
      exact h
    have hv0 := mulVec_eq_zero_of_2x2_minor_ne_zero (by exact hPt_ne : Pt i₁ 0 * Pt i₂ 1 - Pt i₁ 1 * Pt i₂ 0 ≠ 0) hmul
    fin_cases r <;> simp at hr
    · exact congrFun hv0 0
    · exact congrFun hv0 1
  -- Columns `2, 3, 4` of `D'.Ps` are `a_r • u`:
  have hPs_span := Ps_cols_in_span_u D' u ℓx' hP0x 3 (by omega) hdx hQx_lo
  obtain ⟨a2, ha2⟩ := hPs_span 2 (by omega)
  obtain ⟨a3, ha3⟩ := hPs_span 3 (by omega)
  obtain ⟨a4, ha4⟩ := hPs_span 4 (by omega)
  -- Left-multiply `D'.hLs_split.2` by `eta5` and take entry `0` (where `eH5 K is3a 0 = 1`):
  have hLs := congrArg (fun M => (eta5 K is3a ᵥ* M) 0) D'.hLs_split.2
  rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hetaPy, Matrix.zero_vecMul, zero_add] at hLs
  rw [eta5_vecMul_Mx4] at hLs
  -- LHS is `((C ∘ u) ⬝ᵥ eta5) * linY (a2 • Q0y 2 0 + a3 • Q0y 3 0 + a4 • Q0y 4 0)`,
  -- RHS is `C (±2) * (y5 0 * y5 1 * y5 2)`!
  let qVec : Fin 3 → K := fun m => a2 * D'.Q0y 2 0 m + a3 * D'.Q0y 3 0 m + a4 * D'.Q0y 4 0 m
  have hlhs : (eta5 K is3a ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) 0 =
      ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) * linY qVec := by
    simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
      hQ0y_lo 0 0 (by omega), hQ0y_lo 1 0 (by omega), mul_zero, zero_add]
    simp only [PureXData.Q0yMat, Matrix.map_apply, ha2, ha3, ha4, qVec, linY, map_add, map_mul]
    ring
  rw [hlhs] at hLs
  have hc_ne : (if is3a then (-2 : K) else 2) ≠ 0 := by cases is3a <;> simp [h2]
  have hrhs : (((if is3a then (-2 : R5 K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2)) •
      fun i => C (eH5 K is3a i)) 0 = C (if is3a then (-2 : K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2) := by
    cases is3a <;> simp [eH5, map_neg, map_ofNat]
  rw [hrhs] at hLs
  exact eta5_dot_C_mul_linY_ne_y012 is3a u hu qVec _ hc_ne hLs

/-! ### Part D Step 1: Elimination of `(dim V_y, dim V_x) = (3, 2)` in Case 3a -/

theorem caseIb_32_3a_impossible (h2 : (2 : K) ≠ 0) (D' : PureXData K true)
    (hetaPy : eta5 K true ᵥ* D'.P0yMat = 0)
    (hdy : Module.finrank K (Vy D') = 3) : False := by
  -- By `eta_a_linear_syzygy_span`, every column `r` of `D'.P0yMat` is a `K`-linear combination of the 2 columns of `M_ya (y5 K)`!
  have hcol_span : ∀ r : Fin 5, ∃ c0 c1 : K, ∀ i : Fin 3,
      D'.P0yMat i r = C c0 * M_ya (y5 K) i 0 + C c1 * M_ya (y5 K) i 1 := by
    intro r
    have hr := congrFun hetaPy r
    have hsyz : dotProduct (eta_a_id (yVar K)) (fun i => lin3 (D'.P0y i r)) = 0 := by
      apply embedY_injective
      have hr0 : (eta5 K true ᵥ* D'.P0yMat) r = 0 := hr
      rw [map_zero, ← hr0]
      simp [embedY, dotProduct, eta_a_id, eta5, eta_a, yVar, lin3, PureXData.P0yMat, linY,
        Matrix.vecMul, Fin.sum_univ_three]
    obtain ⟨c0, c1, hc⟩ := eta_a_linear_syzygy_span h2 (fun i => D'.P0y i r) hsyz
    refine ⟨c0, c1, fun i => ?_⟩
    have hi := congrArg embedY (hc i)
    fin_cases i <;>
      simpa [embedY, lin3, linY, PureXData.P0yMat, M_ya_id, M_ya, yVar] using hi
  choose c0 c1 hc using hcol_span
  -- Every generator `fun r => D'.P0y i r m` of `Vy D'` lies in `span {c0, c1}` (dimension ≤ 2)!
  have hle : Vy D' ≤ Submodule.span K (Set.range ![c0, c1]) := by
    rw [Vy, Submodule.span_le]
    rintro _ ⟨⟨i, m⟩, rfl⟩
    let pt : Fin 5 → K := fun k => if k.val = m.val + 2 then 1 else 0
    have hrow : (fun r => D'.P0y i r m) =
        MvPolynomial.eval pt (M_ya (y5 K) i 0) • c0 + MvPolynomial.eval pt (M_ya (y5 K) i 1) • c1 := by
      funext r
      have hev := congrArg (MvPolynomial.eval pt) (hc r i)
      have hlinY_pt : MvPolynomial.eval pt (D'.P0yMat i r) = D'.P0y i r m := by
        fin_cases m <;> simp [pt, PureXData.P0yMat, linY, y5]
      rw [hlinY_pt] at hev
      simpa [mul_comm] using hev
    change (fun r => D'.P0y i r m) ∈ Submodule.span K (Set.range ![c0, c1])
    rw [hrow]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hdim_le : Module.finrank K (Vy D') ≤ 2 := by
    calc Module.finrank K (Vy D') ≤ Module.finrank K (Submodule.span K (Set.range ![c0, c1])) :=
          Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin 2) := finrank_range_le_card ![c0, c1]
      _ = 2 := Fintype.card_fin 2
  omega

/-! ### Part C Step 4: Elimination of `(dim V_y, dim V_x) = (3, 2)` in Cases 3b/3c -/

/-- Helper: in Cases 3b/3c, a polynomial `f` of `x`-degree ≤ 1 in `K[x₀, x₁]` cannot satisfy
    `f * (L_j^2) = x₀ * x₁ * (x₀ + x₁) * c` for `c ≠ 0` and `L_j ∈ {x₀, x₁, x₀ + x₁}`. -/
lemma not_deg1_mul_sq_eq_x0x1sum (h2 : (2 : K) ≠ 0) (a b c : K) (hc : c ≠ 0) (j : Fin 3)
    (heq : (C a * X (0 : Fin 2) + C b * X 1) *
      (![X (0 : Fin 2) ^ 2, X 1 ^ 2, (X 0 + X 1) ^ 2] j) =
      C c * (X 0 * X 1 * (X 0 + X 1))) : False := by
  fin_cases j
  · have h10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) heq
    have h11 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) heq
    have h1m := congrArg (MvPolynomial.eval (![1, -1] : Fin 2 → K)) heq
    simp at h10 h11 h1m
    have h2c : (2 : K) * c = 0 := by linear_combination -(h11 + h1m - 2 * h10)
    exact mul_ne_zero h2 hc h2c
  · have h01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) heq
    have h11 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) heq
    have hm1 := congrArg (MvPolynomial.eval (![-1, 1] : Fin 2 → K)) heq
    simp at h01 h11 hm1
    have h2c : (2 : K) * c = 0 := by linear_combination -(h11 + hm1 - 2 * h01)
    exact mul_ne_zero h2 hc h2c
  · have h10 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) heq
    have h01 := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) heq
    have h11 := congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → K)) heq
    simp at h10 h01 h11
    have h2c : (2 : K) * c = 0 := by linear_combination -h11 + 4 * h10 + 4 * h01
    exact mul_ne_zero h2 hc h2c

private lemma minor_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 3) (Fin 3) R) (v w : Fin 3 → R)
    (hv : A *ᵥ v = 0) (hw : A *ᵥ w = 0)
    (i₁ i₂ j₁ j₂ : Fin 3)
    (hmin : A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ ≠ 0) :
    ∀ a₁ a₂ : Fin 3, v a₁ * w a₂ - v a₂ * w a₁ = 0 := by
  have hj12 : j₁ ≠ j₂ := by rintro rfl; exact hmin (by ring)
  -- Pick the third index `j₃` in `Fin 3 \ {j₁, j₂}`:
  have ⟨j₃, hj31, hj32, hsum3⟩ : ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧
      ∀ f : Fin 3 → R, ∑ j : Fin 3, f j = f j₁ + f j₂ + f j₃ := by
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hj12
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; rfl⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact absurd rfl hj12
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; dsimp; ring⟩
    · exact absurd rfl hj12
  let d : R := A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁
  let u_vec : Fin 3 → R := fun a =>
    if a = j₁ then A i₁ j₂ * A i₂ j₃ - A i₁ j₃ * A i₂ j₂
    else if a = j₂ then A i₁ j₃ * A i₂ j₁ - A i₁ j₁ * A i₂ j₃
    else d
  have hprop : ∀ (z : Fin 3 → R), A *ᵥ z = 0 → ∀ a : Fin 3, d * z a = z j₃ * u_vec a := by
    intro z hz a
    have h1 : A i₁ j₁ * z j₁ + A i₁ j₂ * z j₂ + A i₁ j₃ * z j₃ = 0 := by
      have := congrFun hz i₁; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [hsum3] at this; exact this
    have h2 : A i₂ j₁ * z j₁ + A i₂ j₂ * z j₂ + A i₂ j₃ * z j₃ = 0 := by
      have := congrFun hz i₂; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [hsum3] at this; exact this
    by_cases ha1 : a = j₁
    · subst ha1; simp only [u_vec, ↓reduceIte, d]; linear_combination A i₂ j₂ * h1 - A i₁ j₂ * h2
    · by_cases ha2 : a = j₂
      · subst ha2; simp only [u_vec, ha1, ↓reduceIte, d]; linear_combination -A i₂ j₁ * h1 + A i₁ j₁ * h2
      · have ha3 : a = j₃ := by
          fin_cases a <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> simp_all
        subst ha3; simp only [u_vec, ha1, ha2, ↓reduceIte]; ring
  intro a₁ a₂
  have hmul : d * d * (v a₁ * w a₂ - v a₂ * w a₁) = 0 := by
    calc d * d * (v a₁ * w a₂ - v a₂ * w a₁)
        = (d * v a₁) * (d * w a₂) - (d * v a₂) * (d * w a₁) := by ring
      _ = (v j₃ * u_vec a₁) * (w j₃ * u_vec a₂) - (v j₃ * u_vec a₂) * (w j₃ * u_vec a₁) := by
            rw [hprop v hv a₁, hprop w hw a₂, hprop v hv a₂, hprop w hw a₁]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hmin hmin)

private lemma minors_zero_of_matrix_mul_zero {R : Type*} [CommRing R] [IsDomain R]
    (M Q : Matrix (Fin 3) (Fin 3) R) (hMQ : M * Q = 0)
    (hM : ∃ i₁ i₂ j₁ j₂ : Fin 3, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ ≠ 0) :
    ∀ a₁ a₂ b₁ b₂ : Fin 3, Q a₁ b₁ * Q a₂ b₂ - Q a₁ b₂ * Q a₂ b₁ = 0 := by
  rcases hM with ⟨i₁, i₂, j₁, j₂, hmin⟩
  intro a₁ a₂ b₁ b₂
  have hv : M *ᵥ (fun r => Q r b₁) = 0 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMQ i) b₁
  have hw : M *ᵥ (fun r => Q r b₂) = 0 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hMQ i) b₂
  have h := minor_eq_zero_of_mul_eq_zero M (fun r => Q r b₁) (fun r => Q r b₂) hv hw i₁ i₂ j₁ j₂ hmin a₁ a₂; linear_combination h

set_option maxHeartbeats 800000 in
theorem caseIb_32_3bc_impossible (h2 : (2 : K) ≠ 0) (D' : PureXData K false)
    (u : Fin 3 → K) (hu : u ≠ 0) (ℓx' : Fin 5 → Fin 2 → K)
    (hP0x : ∀ i k, D'.P0xMat i k = C (u i) * linX (ℓx' k))
    (hℓx_hi : ∀ (r : Fin 5), 3 ≤ r.val → ℓx' r = 0)
    (hetaPy : eta5 K false ᵥ* D'.P0yMat = 0)
    (hdy : Module.finrank K (Vy D') = 3)
    (hdx : Module.finrank K (Vx D') = 2)
    (hPy_hi : ∀ i (r : Fin 5), 3 ≤ r.val → D'.P0y i r = 0)
    (hQx_lo : ∀ (r : Fin 5) l, r.val < 3 → D'.Q0x r l = 0) : False := by
  have hP0y_hi : ∀ i (r : Fin 5), 3 ≤ r.val → D'.P0yMat i r = 0 := fun i r hr => by
    simp [PureXData.P0yMat, hPy_hi i r hr, linY]
  have hQ0x_lo : ∀ (r : Fin 5) l, r.val < 3 → D'.Q0xMat r l = 0 := fun r l hr => by
    simp [PureXData.Q0xMat, hQx_lo r l hr, linX]
  -- Columns `3, 4` of `D'.Ps` are `a_r • u`:
  have hPs_span := Ps_cols_in_span_u D' u ℓx' hP0x 2 (by omega) hdx hQx_lo
  obtain ⟨a3, ha3⟩ := hPs_span 3 (by omega)
  obtain ⟨a4, ha4⟩ := hPs_span 4 (by omega)
  -- `Pt := cols 0,1,2 of D'.P0yMat` and `Q0y1 := rows 0,1,2 of D'.Q0yMat`:
  let Pt : Matrix (Fin 3) (Fin 3) (R5 K) := Matrix.of fun i j => D'.P0yMat i ⟨j.val, by omega⟩
  let Q0y1 : Matrix (Fin 3) (Fin 3) (Fin 3 → K) := Matrix.of fun i j => D'.Q0y ⟨i.val, by omega⟩ j
  have hPtQ1 : Pt * Q0y1.map linY = 0 := by
    apply Matrix.ext; intro i j
    have h := congrFun (congrFun D'.hPQ_split.2.2 i) j
    simp [Pt, Q0y1, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
      hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at h ⊢
    exact h
  -- If `Q0y1 = 0`, immediate contradiction with `eta5 ᵥ* D'.hLs_split.2` just like `(2, 3)`!
  by_cases hQ1_0 : ∀ (i j : Fin 3), Q0y1 i j = 0
  · have hLs := congrArg (fun M => (eta5 K false ᵥ* M) 0) D'.hLs_split.2
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hetaPy, Matrix.zero_vecMul, zero_add, eta5_vecMul_Mx4] at hLs
    let qVec : Fin 3 → K := fun m => a3 * D'.Q0y 3 0 m + a4 * D'.Q0y 4 0 m
    have hq0 : D'.Q0yMat 0 0 = 0 := by simp [PureXData.Q0yMat, show D'.Q0y 0 0 = 0 from hQ1_0 0 0, linY]
    have hq1 : D'.Q0yMat 1 0 = 0 := by simp [PureXData.Q0yMat, show D'.Q0y 1 0 = 0 from hQ1_0 1 0, linY]
    have hq2 : D'.Q0yMat 2 0 = 0 := by simp [PureXData.Q0yMat, show D'.Q0y 2 0 = 0 from hQ1_0 2 0, linY]
    have hlhs : (eta5 K false ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) 0 =
        ((fun i => C (u i)) ⬝ᵥ eta5 K false) * linY qVec := by
      simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five,
        hq0, hq1, hq2, mul_zero, zero_add]
      simp only [PureXData.Q0yMat, Matrix.map_apply, ha3, ha4, qVec, linY, map_add, map_mul]
      ring
    rw [hlhs] at hLs
    have hrhs : (((if false then (-2 : R5 K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2)) •
        fun i => C (eH5 K false i)) 0 = C (2 : K) * (y5 K 0 * y5 K 1 * y5 K 2) := by
      simp [eH5, map_ofNat]
    rw [hrhs] at hLs
    exact eta5_dot_C_mul_linY_ne_y012 false u hu qVec 2 h2 hLs
  · -- `Q0y1 ≠ 0`: first show `Pt` has a nonzero `2 × 2` minor (since `dy = 3` and `eta5 ᵥ* Pt = 0`),
    -- hence every `2 × 2` minor of `Q0y1` vanishes!
    have hPt_rk2 : ∃ (i₁ i₂ j₁ j₂ : Fin 3), Pt i₁ j₁ * Pt i₂ j₂ - Pt i₁ j₂ * Pt i₂ j₁ ≠ 0 := by
      by_contra hall; push Not at hall
      let Pt0 : Matrix (Fin 3) (Fin 3) (Fin 3 → K) := Matrix.of fun i j => D'.P0y i ⟨j.val, by omega⟩
      have hne : ∃ i0 j0, Pt0 i0 j0 ≠ 0 := by
        by_contra h0; push Not at h0
        have hVy0 : Vy D' = ⊥ := by
          rw [Vy, Submodule.span_eq_bot]
          rintro _ ⟨⟨i, m⟩, rfl⟩; funext r
          by_cases hr : r.val < 3
          · exact congrFun (h0 i ⟨r.val, hr⟩) m
          · exact congrFun (hPy_hi i r (by omega)) m
        rw [hVy0, finrank_bot] at hdy; omega
      rcases rank1_P0y_dichotomy hne hall with ⟨u', m, hu', hI⟩ | ⟨r, d, _, hII⟩
      · rcases hne with ⟨i0, j0, hj0⟩
        have hm_ne : linY (m j0) ≠ 0 := fun hm0 => hj0 ((linY_eq_zero_iff _).mp (by rw [hI i0 j0, hm0, mul_zero]))
        have h0 := congrFun hetaPy ⟨j0.val, by omega⟩
        have hfac : ((fun i => C (u' i)) ⬝ᵥ eta5 K false) * linY (m j0) = 0 := by
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.P0yMat, Matrix.map_apply,
            Pi.zero_apply] at h0 ⊢
          have h0' := hI 0 j0; have h1' := hI 1 j0; have h2' := hI 2 j0
          simp only [Pt0, Matrix.of_apply] at h0' h1' h2'
          rw [h0', h1', h2'] at h0; linear_combination h0
        exact hu' (eta5_linIndep false u' ((mul_eq_zero.mp hfac).resolve_right hm_ne))
      · let v0 : Fin 5 → K := fun k => if hk : k.val < 3 then d ⟨k.val, hk⟩ else 0
        have hle : Vy D' ≤ Submodule.span K {v0} := by
          rw [Vy, Submodule.span_le]; rintro _ ⟨⟨i, m⟩, rfl⟩
          change (fun k : Fin 5 => D'.P0y i k m) ∈ Submodule.span K {v0}
          rw [Submodule.mem_span_singleton]
          refine ⟨r i m, funext fun k => ?_⟩
          by_cases hk : k.val < 3
          · have h1 := hII i ⟨k.val, hk⟩
            have hcoeff := (linY_eq_zero_iff (fun t => D'.P0y i k t - r i t * d ⟨k.val, hk⟩)).mp (by
              simp only [Pt0, Matrix.of_apply, linY, map_sub, map_mul] at h1 ⊢; linear_combination h1)
            have hkm := sub_eq_zero.mp (congrFun hcoeff m)
            change r i m * v0 k = D'.P0y i k m
            rw [hkm]; dsimp only [v0]; rw [dif_pos hk]
          · have h0 := congrFun (hPy_hi i k (by omega)) m
            change r i m * v0 k = D'.P0y i k m
            rw [h0]; dsimp only [v0]; rw [dif_neg hk]; simp
        have hdim_le : Module.finrank K (Vy D') ≤ 1 :=
          (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({v0} : Set (Fin 5 → K))).trans (by simp))
        omega
    -- Every `2 × 2` minor of `Q0y1` vanishes:
    have hQ1_rk1 : ∀ (a₁ a₂ b₁ b₂ : Fin 3),
        linY (Q0y1 a₁ b₁) * linY (Q0y1 a₂ b₂) - linY (Q0y1 a₁ b₂) * linY (Q0y1 a₂ b₁) = 0 :=
      minors_zero_of_matrix_mul_zero Pt (Q0y1.map linY) hPtQ1 hPt_rk2
    push Not at hQ1_0
    rcases rank1_P0y_dichotomy hQ1_0 hQ1_rk1 with ⟨k_const, c_lin, hk_ne, hI⟩ | ⟨k_lin, c_const, hk_ne, hII⟩
    · -- `Q0y1 i j = C (k_const i) * linY (c_lin j)`: then `![k_const 0, k_const 1, k_const 2, 0, 0] ∈ VyPerp D'`!
      -- But `VyPerp D'` has dimension `5 - 3 = 2` and ALREADY contains `e_3, e_4` (since `hPy_hi`), contradiction!
      rcases hQ1_0 with ⟨i0, j0, hj0⟩
      have hc_ne : linY (c_lin j0) ≠ 0 := fun h0 => hj0 ((linY_eq_zero_iff _).mp (by rw [hI i0 j0, h0, mul_zero]))
      have hv_perp : (![k_const 0, k_const 1, k_const 2, 0, 0] : Fin 5 → K) ∈ VyPerp D' := by
        rw [mem_VyPerp_iff]; intro i m
        have h := congrFun (congrFun hPtQ1 i) j0
        have hfac : (∑ r : Fin 3, D'.P0yMat i ⟨r.val, by omega⟩ * C (k_const r)) * linY (c_lin j0) = 0 := by
          simp only [Pt, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply,
            Fin.sum_univ_three, hI] at h ⊢
          linear_combination h
        have hsum0 := (mul_eq_zero.mp hfac).resolve_right hc_ne
        let pt : Fin 5 → K := fun s => if s.val = m.val + 2 then 1 else 0
        have hev := congrArg (MvPolynomial.eval pt) hsum0
        have hlinY_pt : ∀ r : Fin 5, MvPolynomial.eval pt (D'.P0yMat i r) = D'.P0y i r m := fun r => by
          fin_cases m <;> simp [pt, PureXData.P0yMat, linY, y5]
        simp only [Fin.sum_univ_three, map_add, map_mul, map_zero, MvPolynomial.eval_C, hlinY_pt] at hev
        simpa [dotProduct, Fin.sum_univ_five] using hev
      -- `VyPerp D'` contains the 3 linearly independent vectors `![k_const 0, k_const 1, k_const 2, 0, 0]`, `e_3`, `e_4`!
      have he3 : (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) ∈ VyPerp D' := by
        rw [mem_VyPerp_iff]; intro i m
        simp [dotProduct, Pi.single_apply, congrFun (hPy_hi i 3 (by omega)) m]
      have he4 : (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) ∈ VyPerp D' := by
        rw [mem_VyPerp_iff]; intro i m
        simp [dotProduct, Pi.single_apply, congrFun (hPy_hi i 4 (by omega)) m]
      let f3 : Fin 3 → VyPerp D' := ![⟨![k_const 0, k_const 1, k_const 2, 0, 0], hv_perp⟩,
        ⟨Pi.single 3 1, he3⟩, ⟨Pi.single 4 1, he4⟩]
      have hli : LinearIndependent K f3 := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hval := congrArg Subtype.val hg
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Fin.sum_univ_three, f3] at hval
        have hv3 : (![k_const 0, k_const 1, k_const 2, 0, 0] : Fin 5 → K) 3 = 0 := rfl
        have hv4 : (![k_const 0, k_const 1, k_const 2, 0, 0] : Fin 5 → K) 4 = 0 := rfl
        have hg1 : g 1 = 0 := by
          have h := congrFun hval 3
          change g 0 * (![k_const 0, k_const 1, k_const 2, 0, 0] : Fin 5 → K) 3 +
            g 1 * (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 3 +
            g 2 * (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 3 = 0 at h
          rw [hv3, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h
          linear_combination h
        have hg2 : g 2 = 0 := by
          have h := congrFun hval 4
          change g 0 * (![k_const 0, k_const 1, k_const 2, 0, 0] : Fin 5 → K) 4 +
            g 1 * (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 4 +
            g 2 * (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 4 = 0 at h
          rw [hv4, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)] at h
          linear_combination h
        have hg0 : g 0 = 0 := by
          have ⟨r0, hr0⟩ : ∃ r0 : Fin 3, k_const r0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hk_ne (funext hall)
          have h0 := congrFun hval ⟨r0.val, by omega⟩
          fin_cases r0 <;> simp [hg1, hg2] at h0 <;> exact h0.resolve_right hr0
        intro i; fin_cases i <;> assumption
      have hle3 : 3 ≤ Module.finrank K (VyPerp D') := by
        simpa using hli.fintype_card_le_finrank
      have hsum5 := finrank_Vy_add_finrank_VyPerp D'
      omega
    · -- `Q0y1 i j = linY (k_lin i) * C (c_const j)`:
      -- First show `c_const` must be proportional to `![1, 1, 1]` (otherwise `eta5 ᵥ* D'.hLs_split.2` contradicts `eta5_dot_C_mul_linY_ne_y012`):
      have hc_prop : c_const 0 = c_const 1 ∧ c_const 0 = c_const 2 := by
        have hdot_kill : ∀ v0 : Fin 3 → K, c_const ⬝ᵥ v0 = 0 → (eH5 K false) ⬝ᵥ v0 = 0 := by
          intro v0 hv0
          by_contra hev0
          have hLs := congrArg (fun M => (eta5 K false ᵥ* M) ⬝ᵥ (fun j => C (v0 j))) D'.hLs_split.2
          rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hetaPy, Matrix.zero_vecMul, zero_add, eta5_vecMul_Mx4] at hLs
          have hrhs : (((if false then (-2 : R5 K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2)) •
              fun i => C (eH5 K false i)) ⬝ᵥ (fun j => C (v0 j)) =
              C (2 * (eH5 K false ⬝ᵥ v0)) * (y5 K 0 * y5 K 1 * y5 K 2) := by
            simp [dotProduct, Fin.sum_univ_three, eH5, map_add, map_mul, map_ofNat]; ring
          rw [hrhs] at hLs
          -- On the LHS, the `Q0y1` part is multiplied by `C (c_const ⬝ᵥ v0) = 0`, leaving `((C ∘ u) ⬝ᵥ eta5) * linY (...)`!
          let qVec : Fin 3 → K := fun m =>
            ∑ j : Fin 3, (a3 * D'.Q0y 3 j m + a4 * D'.Q0y 4 j m) * v0 j
          have hlhs : (eta5 K false ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) =
              ((fun i => C (u i)) ⬝ᵥ eta5 K false) * linY qVec := by
            have hQ1_kill : ∀ (r : Fin 5), r.val < 3 → (∑ j : Fin 3, D'.Q0yMat r j * C (v0 j)) = 0 := fun r hr => by
              have hQ1_eq : ∀ j : Fin 3, D'.Q0yMat r j = linY (k_lin ⟨r.val, hr⟩) * C (c_const j) := fun j => by
                simpa [PureXData.Q0yMat, Q0y1] using hII ⟨r.val, hr⟩ j
              simp only [hQ1_eq, mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]
              change linY (k_lin ⟨r.val, hr⟩) * C (c_const ⬝ᵥ v0) = 0
              rw [hv0, map_zero, mul_zero]
            have h1 : (eta5 K false ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) =
                ∑ r : Fin 5, (eta5 K false ᵥ* D'.Ps.map (C : K → R5 K)) r * (∑ j : Fin 3, D'.Q0yMat r j * C (v0 j)) := by
              simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five]
              ring
            rw [h1, Fin.sum_univ_five, hQ1_kill 0 (by omega), hQ1_kill 1 (by omega), hQ1_kill 2 (by omega)]
            simp only [mul_zero, zero_add, Matrix.vecMul, dotProduct, Matrix.map_apply,
              Fin.sum_univ_three, ha3, ha4, PureXData.Q0yMat, qVec, linY, map_add, map_mul]
            ring
          rw [hlhs] at hLs
          exact eta5_dot_C_mul_linY_ne_y012 false u hu qVec _ (mul_ne_zero h2 hev0) hLs
        -- Apply `hdot_kill` to `![c_const 1, -c_const 0, 0]` and `![c_const 2, 0, -c_const 0]` and `![0, c_const 2, -c_const 1]`:
        have h01 := hdot_kill ![c_const 1, -c_const 0, 0] (by simp [dotProduct, Fin.sum_univ_three]; ring)
        have h02 := hdot_kill ![c_const 2, 0, -c_const 0] (by simp [dotProduct, Fin.sum_univ_three]; ring)
        simp [dotProduct, Fin.sum_univ_three, eH5] at h01 h02
        exact ⟨by linear_combination -h01, by linear_combination -h02⟩
      have hc0_ne : c_const 0 ≠ 0 := by
        intro hc0; rcases hQ1_0 with ⟨i0, j0, hj0⟩
        apply hj0; rw [← linY_eq_zero_iff]; rw [hII i0 j0]
        fin_cases j0 <;> simp [← hc_prop.1, ← hc_prop.2, hc0]
      -- Now form `Cmat := ![u, col 3 of Py4, col 4 of Py4]ᵀ` (actually columns are `u, Py4·3, Py4·4`):
      let Cmat : Matrix (Fin 3) (Fin 3) K :=
        Matrix.of fun i j => if j = 0 then u i else if j = 1 then D'.Py4 i 3 else D'.Py4 i 4
      let Mfact : Matrix (Fin 3) (Fin 3) (R5 K) :=
        Matrix.of fun r j =>
          if r = 0 then ((fun k => linX (ℓx' k)) ᵥ* D'.Qy4.map (C : K → R5 K)) j
          else if r = 1 then D'.Q0xMat 3 j
          else D'.Q0xMat 4 j
      have hCM : Cmat.map (C : K → R5 K) * Mfact = My4_5 K false := by
        rw [← D'.hLy4_split.1]; apply Matrix.ext; intro i j
        simp only [Cmat, Mfact, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five, hP0x,
          hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega),
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_add]
        ring
      have hCdet : Cmat.det ≠ 0 := by
        intro h0
        have hdet := congrArg Matrix.det hCM
        have hmap : (Cmat.map (C : K → R5 K)).det = C Cmat.det :=
          (RingHom.map_det (MvPolynomial.C : K →+* R5 K) Cmat).symm
        rw [Matrix.det_mul, hmap, h0, map_zero, zero_mul] at hdet
        exact det_My4_5_ne_zero h2 false hdet.symm
      let Cinv : Matrix (Fin 3) (Fin 3) K := Cmat⁻¹
      have hCinvC : Cinv * Cmat = 1 := Matrix.nonsing_inv_mul Cmat (isUnit_iff_ne_zero.mpr hCdet)
      have hMfact_eq : Mfact = Cinv.map (C : K → R5 K) * My4_5 K false := by
        have hinv : Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hCinvC i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        calc Mfact = 1 * Mfact := (Matrix.one_mul _).symm
          _ = (Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K)) * Mfact := by rw [hinv]
          _ = Cinv.map (C : K → R5 K) * My4_5 K false := by rw [Matrix.mul_assoc, hCM]
      -- From `D'.hαQ_split.1`: `![0, α0x 3, α0x 4] ᵥ* (Cinv.map C * My4_5) = 0` ⇒ `α0xVec 3 = 0` and `α0xVec 4 = 0`!
      have hα0x_34 : D'.α0xVec 3 = 0 ∧ D'.α0xVec 4 = 0 := by
        have h0 : (![0, D'.α0xVec 3, D'.α0xVec 4] : Fin 3 → R5 K) ᵥ* Mfact = 0 := by
          funext j
          have h := congrFun D'.hαQ_split.1 j
          simp [Mfact, Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
            hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega)] at h ⊢
          exact h
        rw [hMfact_eq, ← Matrix.vecMul_vecMul] at h0
        have hadj := congrArg (· ᵥ* (My4_5 K false).adjugate) h0
        rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
        have hvec0 : (![0, D'.α0xVec 3, D'.α0xVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K) = 0 := by
          funext j; have hj := congrFun hadj j
          simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at hj
          exact hj.resolve_right (det_My4_5_ne_zero h2 false)
        have hCmul := congrArg (· ᵥ* Cmat.map (C : K → R5 K)) hvec0
        have hinv2 : Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hCinvC i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hinv2, Matrix.vecMul_one] at hCmul
        exact ⟨congrFun hCmul 1, congrFun hCmul 2⟩
      -- Now `D'.hαQ_split.2.1`: `f_xy • ![1, 1, 1] + (![0, α0y 3, α0y 4] ᵥ* Cinv.map C) ᵥ* My4_5 = y5 ᵥ* My4_5`,
      -- where `f_xy = C (c_const 0) * ∑ r : Fin 3, D'.α0xVec r * linY (k_lin r)`!
      let f_xy : R5 K := C (c_const 0) * (D'.α0xVec 0 * linY (k_lin 0) + D'.α0xVec 1 * linY (k_lin 1) + D'.α0xVec 2 * linY (k_lin 2))
      let v_y : Fin 3 → R5 K := y5 K - (![0, D'.α0yVec 3, D'.α0yVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K)
      have h11 : (fun j : Fin 3 => f_xy) = v_y ᵥ* My4_5 K false := by
        funext j
        have h := congrFun D'.hαQ_split.2.1 j
        have hyM : (y5 K ᵥ* My4_5 K false) j = w5 K false j := by
          simpa [My4_5, w5, M_y4, M_y4_id, w_vec, w_id] using congrFun (y_vecMul_M_y4_id (xFull K false) (y5 K)) j
        have hQ1_j : ∀ (r : Fin 5), ∀ hr : r.val < 3, D'.Q0yMat r j = linY (k_lin ⟨r.val, hr⟩) * C (c_const 0) := fun r hr => by
          have := hII ⟨r.val, hr⟩ j
          have hcj : c_const j = c_const 0 := by fin_cases j <;> simp [← hc_prop.1, ← hc_prop.2]
          simpa [PureXData.Q0yMat, Q0y1, hcj] using this
        have hM_j : ((![0, D'.α0yVec 3, D'.α0yVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K) ᵥ* My4_5 K false) j =
            D'.α0yVec 3 * D'.Q0xMat 3 j + D'.α0yVec 4 * D'.Q0xMat 4 j := by
          rw [Matrix.vecMul_vecMul, ← hMfact_eq]
          simp [Mfact, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        rw [Matrix.sub_vecMul, Pi.sub_apply, hyM, hM_j, ← h]
        simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_five, hα0x_34.1, hα0x_34.2,
          hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega),
          hQ1_j 0 (by omega), hQ1_j 1 (by omega), hQ1_j 2 (by omega),
          zero_mul, mul_zero, add_zero, zero_add, f_xy]
        have h0' : (⟨(0 : Fin 5).val, by omega⟩ : Fin 3) = 0 := rfl
        have h1' : (⟨(1 : Fin 5).val, by omega⟩ : Fin 3) = 1 := rfl
        have h2' : (⟨(2 : Fin 5).val, by omega⟩ : Fin 3) = 2 := rfl
        rw [h0', h1', h2']
        ring
      -- `v_y ⬝ᵥ (C ∘ u) = y5 ⬝ᵥ (C ∘ u) ≠ 0` (since `Cinv *ᵥ u = ![1, 0, 0]`!):
      have hvy_ne : v_y ≠ 0 := by
        intro hv0
        have hdot : v_y ⬝ᵥ (fun i => C (u i)) = y5 K ⬝ᵥ (fun i => C (u i)) := by
          simp only [v_y, sub_dotProduct, ← Matrix.dotProduct_mulVec]
          have hCu : Cinv.map (C : K → R5 K) *ᵥ (fun i => C (u i)) = ![1, 0, 0] := by
            funext r
            have hcol0 : (Cinv * Cmat) r 0 = (1 : Matrix (Fin 3) (Fin 3) K) r 0 := congrFun (congrFun hCinvC r) 0
            rw [Matrix.mul_apply] at hcol0
            have hcol0' : (∑ k : Fin 3, Cinv r k * u k) = if r = 0 then 1 else 0 := by
              simpa [Cmat, Matrix.one_apply] using hcol0
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum, hcol0']
            fin_cases r <;> simp
          rw [hCu]; simp [dotProduct, Fin.sum_univ_three]
        rw [hv0, zero_dotProduct] at hdot
        exact hu ((linY_eq_zero_iff u).mp (by simpa [dotProduct, linY, Fin.sum_univ_three, mul_comm] using hdot.symm))
      -- Multiply `h11` on the right by `adj_id (xFull K false)`!
      have hadj := congrArg (· ᵥ* adj_id (xFull K false)) h11
      rw [Matrix.vecMul_vecMul] at hadj
      have hMadj : My4_5 K false * adj_id (xFull K false) =
          (-2 * x5 K 0 * x5 K 1 * (x5 K 0 + x5 K 1)) • (1 : Matrix (Fin 3) (Fin 3) (R5 K)) := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [My4_5, M_y4, M_y4_id, adj_id, xFull, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      rw [hMadj] at hadj
      -- Pick `j0` with `v_y j0 ≠ 0`, and specialize `y5` to a point `y* ∈ K³` where `v_y j0` is a nonzero constant `c_y`!
      have ⟨j0, hj0⟩ : ∃ j0 : Fin 3, v_y j0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hvy_ne (funext hall)
      have hvy_lin : ∃ b : Fin 3 → K, v_y j0 = linY b := by
        refine ⟨fun m => (if j0 = m then 1 else 0) -
          (D'.α0y 3 m * Cinv 1 j0 + D'.α0y 4 m * Cinv 2 j0), ?_⟩
        fin_cases j0 <;>
          (simp [v_y, Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.α0yVec, linY]; ring)
      have ⟨ypt, hypt⟩ : ∃ ypt : Fin 3 → K, MvPolynomial.eval ![0, 0, ypt 0, ypt 1, ypt 2] (v_y j0) ≠ 0 := by
        by_contra hall; push Not at hall
        rcases hvy_lin with ⟨b, hb⟩
        apply hj0; rw [hb, linY_eq_zero_iff]; funext m
        have := hall (Pi.single m 1)
        rw [hb] at this
        fin_cases m <;> simpa [linY, y5] using this
      -- Apply `ev_y : R5 K →ₐ[K] MvPolynomial (Fin 2) K` sending `x5 ↦ X`, `y5 ↦ C ypt` to `(hadj) j0`!
      let ev_y : R5 K →ₐ[K] MvPolynomial (Fin 2) K :=
        MvPolynomial.aeval ![X 0, X 1, C (ypt 0), C (ypt 1), C (ypt 2)]
      have hev_j0 := congrArg ev_y (congrFun hadj j0)
      have hev_vy : ev_y (v_y j0) = C (MvPolynomial.eval ![0, 0, ypt 0, ypt 1, ypt 2] (v_y j0)) := by
        rcases hvy_lin with ⟨b, hb⟩
        rw [hb]; simp [ev_y, linY, y5, map_add, map_mul]
      -- `ev_y f_xy` is linear in `X 0, X 1`: `C a * X 0 + C b * X 1`!
      let a_coeff : K := c_const 0 * (∑ r : Fin 3, D'.α0x ⟨r.val, by omega⟩ 0 * (k_lin r 0 * ypt 0 + k_lin r 1 * ypt 1 + k_lin r 2 * ypt 2))
      let b_coeff : K := c_const 0 * (∑ r : Fin 3, D'.α0x ⟨r.val, by omega⟩ 1 * (k_lin r 0 * ypt 0 + k_lin r 1 * ypt 1 + k_lin r 2 * ypt 2))
      have hev_fxy : ev_y f_xy = C a_coeff * X 0 + C b_coeff * X 1 := by
        simp [ev_y, f_xy, PureXData.α0xVec, linX, linY, x5, y5, a_coeff, b_coeff, Fin.sum_univ_three,
          map_add, map_mul]; ring
      -- Simplify `hev_j0` and cancel `-2 ≠ 0`!
      have hfinal : C (-2 : K) * ((C a_coeff * X 0 + C b_coeff * X 1) *
          (![X (0 : Fin 2) ^ 2, X 1 ^ 2, (X 0 + X 1) ^ 2] j0) -
          C (MvPolynomial.eval ![0, 0, ypt 0, ypt 1, ypt 2] (v_y j0)) * (X 0 * X 1 * (X 0 + X 1))) = 0 := by
        have h1 : ev_y (((fun _ : Fin 3 => f_xy) ᵥ* adj_id (xFull K false)) j0) =
            C (-2 : K) * ((C a_coeff * X 0 + C b_coeff * X 1) *
              (![X (0 : Fin 2) ^ 2, X 1 ^ 2, (X 0 + X 1) ^ 2] j0)) := by
          fin_cases j0 <;>
            (simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, adj_id, xFull, x5,
              Matrix.of_apply, map_add, map_mul, map_neg, map_sub, hev_fxy];
             simp [ev_y, map_neg, map_ofNat]; ring)
        have h2' : ev_y ((v_y ᵥ* ((-2 * x5 K 0 * x5 K 1 * (x5 K 0 + x5 K 1)) • (1 : Matrix (Fin 3) (Fin 3) (R5 K)))) j0) =
            C (-2 : K) * (C (MvPolynomial.eval ![0, 0, ypt 0, ypt 1, ypt 2] (v_y j0)) * (X 0 * X 1 * (X 0 + X 1))) := by
          simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            map_mul, map_add, map_neg, hev_vy]
          simp [ev_y, x5, map_neg, map_ofNat]; ring
        rw [h1, h2'] at hev_j0
        linear_combination hev_j0
      have hneg2 : (C (-2 : K) : MvPolynomial (Fin 2) K) ≠ 0 := by
        simpa using (MvPolynomial.C_injective (Fin 2) K).ne (neg_ne_zero.mpr h2)
      exact not_deg1_mul_sq_eq_x0x1sum h2 a_coeff b_coeff _ hypt j0
        (sub_eq_zero.mp ((mul_eq_zero.mp hfinal).resolve_left hneg2))

/-! ### Parts D & E: Elimination of `(dim V_y, dim V_x) = (2, 2)` -/

/-- Helper: if a nonzero linear form `linX a` divides `det(My4_5 K is3a)`, then `a` is proportional
    to one of the linear factors of `det(My4_5 K is3a)`. -/
lemma linX_dvd_det_My4_cases (h2 : (2 : K) ≠ 0) (is3a : Bool) (a : Fin 2 → K) (ha : a ≠ 0)
    (hdvd : linX a ∣ (My4_5 K is3a).det) :
    (is3a = false ∧ (a 1 = 0 ∨ a 0 = 0 ∨ a 0 = a 1)) ∨
    (is3a = true ∧ (a 1 = 0 ∨ a 0 = 0)) := by
  rcases hdvd with ⟨q, hq⟩
  rw [det_My4_5] at hq
  -- Evaluate `hq` at `(-a 1, a 0, 0, 0, 0)` where `linX a` vanishes!
  have hev := congrArg (MvPolynomial.eval (![-a 1, a 0, 0, 0, 0] : Fin 5 → K)) hq
  have hlin0 : MvPolynomial.eval (![-a 1, a 0, 0, 0, 0] : Fin 5 → K) (linX a) = 0 := by
    simp [linX, x5]; ring
  rw [map_mul, hlin0, zero_mul] at hev
  cases is3a
  · left; refine ⟨rfl, ?_⟩
    simp [x5] at hev
    rcases hev with ((h20 | h1) | h0) | hdiff
    · exact absurd h20 h2
    · left; exact h1
    · right; left; exact h0
    · right; right; linear_combination hdiff
  · right; refine ⟨rfl, ?_⟩
    simp [x5] at hev
    rcases hev with (h20 | h1) | h0
    · exact absurd h20 h2
    · left; exact h1
    · right; exact h0

private lemma aeval_xy_fix_y (a b : R5 K) (p : Fin 3 → K) :
    MvPolynomial.aeval ![a, b, y5 K 0, y5 K 1, y5 K 2] (linY p) = linY p := by
  have h2 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 2 = y5 K 0 := rfl
  have h3 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 3 = y5 K 1 := rfl
  have h4 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 4 = y5 K 2 := rfl
  simp [linY, y5, h2, h3, h4]

private lemma aeval_xy_fix_y5 (a b : R5 K) (j : Fin 3) :
    MvPolynomial.aeval ![a, b, y5 K 0, y5 K 1, y5 K 2] (y5 K j) = y5 K j := by
  have h2 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 2 = y5 K 0 := rfl
  have h3 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 3 = y5 K 1 := rfl
  have h4 : (![a, b, y5 K 0, y5 K 1, y5 K 2] : Fin 5 → R5 K) 4 = y5 K 2 := rfl
  fin_cases j <;> simp [y5, h2, h3, h4]

set_option maxHeartbeats 4000000 in
theorem caseIb_22_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D' : PureXData K is3a)
    (u : Fin 3 → K) (hu : u ≠ 0) (ℓx' : Fin 5 → Fin 2 → K)
    (hP0x : ∀ i k, D'.P0xMat i k = C (u i) * linX (ℓx' k))
    (hℓx_hi : ∀ (r : Fin 5), 2 ≤ r.val → ℓx' r = 0)
    (hetaPy : eta5 K is3a ᵥ* D'.P0yMat = 0)
    (hdy : Module.finrank K (Vy D') = 2)
    (hdx : Module.finrank K (Vx D') = 2)
    (hPy_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0y i r = 0)
    (hQx_lo : ∀ (r : Fin 5) l, r.val < 3 → D'.Q0x r l = 0) : False := by
  have hP0y_hi : ∀ i (r : Fin 5), 2 ≤ r.val → D'.P0yMat i r = 0 := fun i r hr => by
    simp [PureXData.P0yMat, hPy_hi i r hr, linY]
  have hQ0x_lo : ∀ (r : Fin 5) l, r.val < 3 → D'.Q0xMat r l = 0 := fun r l hr => by
    simp [PureXData.Q0xMat, hQx_lo r l hr, linX]
  obtain ⟨i₁, i₂, hPt_ne⟩ := Pt_2col_has_nonzero_minor D' hPy_hi hetaPy hdy
  let Pt : Matrix (Fin 3) (Fin 2) (R5 K) := Matrix.of fun i j => D'.P0yMat i ⟨j.val, by omega⟩
  -- `Q0yMat 0 j = Q0yMat 1 j = 0`:
  have hQ0y_lo : ∀ (r : Fin 5) j, r.val < 2 → D'.Q0yMat r j = 0 := by
    intro r j hr
    have hmul : Pt *ᵥ ![D'.Q0yMat 0 j, D'.Q0yMat 1 j] = 0 := by
      funext i
      have h := congrFun (congrFun D'.hPQ_split.2.2 i) j
      simp [Pt, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
        hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at h ⊢
      exact h
    have hv0 := mulVec_eq_zero_of_2x2_minor_ne_zero (by exact hPt_ne : Pt i₁ 0 * Pt i₂ 1 - Pt i₁ 1 * Pt i₂ 0 ≠ 0) hmul
    fin_cases r <;> simp at hr
    · exact congrFun hv0 0
    · exact congrFun hv0 1
  -- Columns `3, 4` of `D'.Ps` are `a_r • u`:
  have hPs_span := Ps_cols_in_span_u D' u ℓx' hP0x 2 (by omega) hdx hQx_lo
  obtain ⟨a3, ha3⟩ := hPs_span 3 (by omega)
  obtain ⟨a4, ha4⟩ := hPs_span 4 (by omega)
  -- `Cmat := (u | Py4·3 | Py4·4) ∈ GL₃(K)`:
  let Cmat : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => if j = 0 then u i else if j = 1 then D'.Py4 i 3 else D'.Py4 i 4
  let Mfact : Matrix (Fin 3) (Fin 3) (R5 K) :=
    Matrix.of fun r j =>
      if r = 0 then ((fun k => linX (ℓx' k)) ᵥ* D'.Qy4.map (C : K → R5 K)) j
      else if r = 1 then D'.Q0xMat 3 j
      else D'.Q0xMat 4 j
  have hCM : Cmat.map (C : K → R5 K) * Mfact = My4_5 K is3a := by
    rw [← D'.hLy4_split.1]; apply Matrix.ext; intro i j
    simp only [Cmat, Mfact, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five, hP0x,
      hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega),
      ↓reduceIte, Fin.reduceEq, mul_zero, zero_add]
    ring
  have hCdet : Cmat.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hCM
    have hmap : (Cmat.map (C : K → R5 K)).det = C Cmat.det :=
      (RingHom.map_det (MvPolynomial.C : K →+* R5 K) Cmat).symm
    rw [Matrix.det_mul, hmap, h0, map_zero, zero_mul] at hdet
    exact det_My4_5_ne_zero h2 is3a hdet.symm
  let Cinv : Matrix (Fin 3) (Fin 3) K := Cmat⁻¹
  have hCinvC : Cinv * Cmat = 1 := Matrix.nonsing_inv_mul Cmat (isUnit_iff_ne_zero.mpr hCdet)
  have hCinvC_R : Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K) = 1 := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
    have h1 := congrFun (congrFun hCinvC i) j; rw [Matrix.mul_apply] at h1; rw [h1]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hMfact_eq : Mfact = Cinv.map (C : K → R5 K) * My4_5 K is3a := by
    calc Mfact = 1 * Mfact := (Matrix.one_mul _).symm
      _ = (Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K)) * Mfact := by rw [hCinvC_R]
      _ = Cinv.map (C : K → R5 K) * My4_5 K is3a := by rw [Matrix.mul_assoc, hCM]
  -- `α0xVec 3 = α0xVec 4 = 0`:
  have hα0x_34 : D'.α0xVec 3 = 0 ∧ D'.α0xVec 4 = 0 := by
    have h0 : (![0, D'.α0xVec 3, D'.α0xVec 4] : Fin 3 → R5 K) ᵥ* Mfact = 0 := by
      funext j
      have h := congrFun D'.hαQ_split.1 j
      simp [Mfact, Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
        hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega)] at h ⊢
      exact h
    rw [hMfact_eq, ← Matrix.vecMul_vecMul] at h0
    have hadj := congrArg (· ᵥ* (My4_5 K is3a).adjugate) h0
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
    have hvec0 : (![0, D'.α0xVec 3, D'.α0xVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K) = 0 := by
      funext j; have hj := congrFun hadj j
      simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at hj
      exact hj.resolve_right (det_My4_5_ne_zero h2 is3a)
    have hCmul := congrArg (· ᵥ* Cmat.map (C : K → R5 K)) hvec0
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hCinvC_R, Matrix.vecMul_one] at hCmul
    exact ⟨congrFun hCmul 1, congrFun hCmul 2⟩
  -- `(1, 1)`-part of `α0 ᵥ* Q0 = w5`: `D'.α0xVec 2 • q2 = v_y ᵥ* My4_5`!
  let q2 : Fin 3 → R5 K := fun j => D'.Q0yMat 2 j
  let v_y : Fin 3 → R5 K := y5 K - (![0, D'.α0yVec 3, D'.α0yVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K)
  have h11 : D'.α0xVec 2 • q2 = v_y ᵥ* My4_5 K is3a := by
    funext j
    have h := congrFun D'.hαQ_split.2.1 j
    have hyM : (y5 K ᵥ* My4_5 K is3a) j = w5 K is3a j := by
      simpa [My4_5, w5, M_y4, M_y4_id, w_vec, w_id] using congrFun (y_vecMul_M_y4_id (xFull K is3a) (y5 K)) j
    have hM_j : ((![0, D'.α0yVec 3, D'.α0yVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K) ᵥ* My4_5 K is3a) j =
        D'.α0yVec 3 * D'.Q0xMat 3 j + D'.α0yVec 4 * D'.Q0xMat 4 j := by
      rw [Matrix.vecMul_vecMul, ← hMfact_eq]
      simp [Mfact, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    rw [Matrix.sub_vecMul, Pi.sub_apply, hyM, hM_j, ← h]
    simp [q2, Matrix.vecMul, dotProduct, Fin.sum_univ_five, hQ0y_lo 0 j (by omega),
      hQ0y_lo 1 j (by omega), hα0x_34.1, hα0x_34.2, hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega),
      hQ0x_lo 2 j (by omega)]
  -- `v_y ⬝ᵥ (C ∘ u) = y5 ⬝ᵥ (C ∘ u) ≠ 0`, so `v_y ≠ 0`, hence `D'.α0x 2 ≠ 0`!
  have hvy_dot_u : v_y ⬝ᵥ (fun i => C (u i)) = y5 K ⬝ᵥ (fun i => C (u i)) := by
    simp only [v_y, sub_dotProduct, ← Matrix.dotProduct_mulVec]
    have hCu : Cinv.map (C : K → R5 K) *ᵥ (fun i => C (u i)) = ![1, 0, 0] := by
      funext r
      have hcol0 : (Cinv * Cmat) r 0 = (1 : Matrix (Fin 3) (Fin 3) K) r 0 := congrFun (congrFun hCinvC r) 0
      rw [Matrix.mul_apply] at hcol0
      have hcol0' : (∑ k : Fin 3, Cinv r k * u k) = if r = 0 then 1 else 0 := by
        simpa [Cmat, Matrix.one_apply] using hcol0
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum, hcol0']
      fin_cases r <;> simp
    rw [hCu]; simp [dotProduct, Fin.sum_univ_three]
  have hvy_ne : v_y ≠ 0 := fun hv0 => by
    rw [hv0, zero_dotProduct] at hvy_dot_u
    exact hu ((linY_eq_zero_iff u).mp (by simpa [dotProduct, linY, Fin.sum_univ_three, mul_comm] using hvy_dot_u.symm))
  have hα2_ne : D'.α0x 2 ≠ 0 := by
    intro h0
    have h11' : v_y ᵥ* My4_5 K is3a = 0 := by rw [← h11]; simp [PureXData.α0xVec, h0, linX]
    have hadj := congrArg (· ᵥ* (My4_5 K is3a).adjugate) h11'
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
    apply hvy_ne; funext j; have hj := congrFun hadj j
    simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply] at hj
    exact hj.resolve_right (det_My4_5_ne_zero h2 is3a)
  -- Helper: if `v0 : Fin 3 → K` satisfies `q2 ⬝ᵥ (C ∘ v0) = 0` and `eH5 ⬝ᵥ v0 ≠ 0`, then `False`!
  have hkill_v0 : ∀ v0 : Fin 3 → K, q2 ⬝ᵥ (fun j => C (v0 j)) = 0 → eH5 K is3a ⬝ᵥ v0 ≠ 0 → False := by
    intro v0 hqv0 hev0
    have hLs := congrArg (fun M => (eta5 K is3a ᵥ* M) ⬝ᵥ (fun j => C (v0 j))) D'.hLs_split.2
    rw [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hetaPy, Matrix.zero_vecMul, zero_add, eta5_vecMul_Mx4] at hLs
    have hrhs : (((if is3a then (-2 : R5 K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2)) •
        fun i => C (eH5 K is3a i)) ⬝ᵥ (fun j => C (v0 j)) =
        C ((if is3a then (-2 : K) else 2) * (eH5 K is3a ⬝ᵥ v0)) * (y5 K 0 * y5 K 1 * y5 K 2) := by
      cases is3a <;> simp [dotProduct, Fin.sum_univ_three, eH5, map_add, map_mul, map_neg, map_ofNat] <;> ring
    rw [hrhs] at hLs
    let qVec : Fin 3 → K := fun m => ∑ j : Fin 3, (a3 * D'.Q0y 3 j m + a4 * D'.Q0y 4 j m) * v0 j
    have hlhs : (eta5 K is3a ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) =
        ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) * linY qVec := by
      have h1 : (eta5 K is3a ᵥ* (D'.Ps.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) =
          ∑ r : Fin 5, (eta5 K is3a ᵥ* D'.Ps.map (C : K → R5 K)) r * (∑ j : Fin 3, D'.Q0yMat r j * C (v0 j)) := by
        simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_five]; ring
      rw [h1, Fin.sum_univ_five]
      have hq0 : (∑ j : Fin 3, D'.Q0yMat 0 j * C (v0 j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hQ0y_lo 0 j (by omega), zero_mul]
      have hq1 : (∑ j : Fin 3, D'.Q0yMat 1 j * C (v0 j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hQ0y_lo 1 j (by omega), zero_mul]
      have hq2' : (∑ j : Fin 3, D'.Q0yMat 2 j * C (v0 j)) = 0 := hqv0
      rw [hq0, hq1, hq2']
      simp only [mul_zero, zero_add, Matrix.vecMul, dotProduct, Matrix.map_apply,
        Fin.sum_univ_three, ha3, ha4, PureXData.Q0yMat, qVec, linY, map_add, map_mul]
      ring
    rw [hlhs] at hLs
    have hc_ne : (if is3a then (-2 : K) else 2) * (eH5 K is3a ⬝ᵥ v0) ≠ 0 :=
      mul_ne_zero (by cases is3a <;> simp [h2]) hev0
    exact eta5_dot_C_mul_linY_ne_y012 is3a u hu qVec _ hc_ne hLs
  -- `linX (D'.α0x 2)` divides `det(My4_5 K is3a)`!
  have hdvd : linX (D'.α0x 2) ∣ (My4_5 K is3a).det := by
    have hadj := congrArg (· ᵥ* (My4_5 K is3a).adjugate) h11
    rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hadj
    have ⟨j0, hj0⟩ : ∃ j0 : Fin 3, v_y j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hvy_ne (funext hall)
    -- `v_y j0` is pure-`y` linear, so evaluate `y5` at a point `ypt` where `v_y j0` is nonzero!
    have hvy_lin : ∃ b : Fin 3 → K, v_y j0 = linY b :=
      ⟨fun m => (if j0 = m then 1 else 0) - (D'.α0y 3 m * Cinv 1 j0 + D'.α0y 4 m * Cinv 2 j0), by
        fin_cases j0 <;>
          (simp [v_y, Matrix.vecMul, dotProduct, Fin.sum_univ_three, PureXData.α0yVec, linY]; ring)⟩
    rcases hvy_lin with ⟨b, hb⟩
    have ⟨m0, hm0⟩ : ∃ m0 : Fin 3, b m0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hj0 (by rw [hb, linY_eq_zero_iff]; exact funext hall)
    let ev_y : R5 K →ₐ[K] R5 K :=
      MvPolynomial.aeval ![x5 K 0, x5 K 1, if m0 = 0 then 1 else 0, if m0 = 1 then 1 else 0, if m0 = 2 then 1 else 0]
    have hev := congrArg ev_y (congrFun hadj j0)
    have hlinX_fix : ev_y (D'.α0xVec 2) = linX (D'.α0x 2) := by
      simp [ev_y, PureXData.α0xVec, linX, x5]
    have hdet_fix : ev_y (My4_5 K is3a).det = (My4_5 K is3a).det := by
      rw [det_My4_5]; cases is3a <;> simp [ev_y, x5, map_neg, map_ofNat]
    have hvy_ev : ev_y (v_y j0) = C (b m0) := by
      rw [hb]; fin_cases m0 <;> simp [ev_y, linY, y5]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.smul_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_mul, hlinX_fix, hdet_fix, hvy_ev] at hev
    refine ⟨C (b m0)⁻¹ * ev_y ((q2 ᵥ* (My4_5 K is3a).adjugate) j0), ?_⟩
    have hinv_b : C (b m0)⁻¹ * C (b m0) = (1 : R5 K) := by rw [← map_mul, inv_mul_cancel₀ hm0, map_one]
    calc (My4_5 K is3a).det = (C (b m0)⁻¹ * C (b m0)) * (My4_5 K is3a).det := by rw [hinv_b, one_mul]
      _ = C (b m0)⁻¹ * (C (b m0) * (My4_5 K is3a).det) := by rw [mul_assoc]
      _ = C (b m0)⁻¹ * (linX (D'.α0x 2) * ev_y ((q2 ᵥ* (My4_5 K is3a).adjugate) j0)) := by rw [← hev]; rfl
      _ = linX (D'.α0x 2) * (C (b m0)⁻¹ * ev_y ((q2 ᵥ* (My4_5 K is3a).adjugate) j0)) := by ring
  -- Helper: `aeval ![a, b, y5 0, y5 1, y5 2]` fixes `v_y j` and `q2 j`:
  have hvy_fix_any : ∀ (a b : R5 K) (j : Fin 3),
      MvPolynomial.aeval ![a, b, y5 K 0, y5 K 1, y5 K 2] (v_y j) = v_y j := fun a b j => by
    have hvj : v_y j = y5 K j - (D'.α0yVec 3 * C (Cinv 1 j) + D'.α0yVec 4 * C (Cinv 2 j)) := by
      simp [v_y, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    rw [hvj]
    simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      PureXData.α0yVec, aeval_xy_fix_y, aeval_xy_fix_y5]
  have hq2_fix_any : ∀ (a b : R5 K) (j : Fin 3),
      MvPolynomial.aeval ![a, b, y5 K 0, y5 K 1, y5 K 2] (q2 j) = q2 j := fun a b j =>
    aeval_xy_fix_y a b (D'.Q0y 2 j)
  -- Split into the 3 cases for `is3a = false` and 2 options for `is3a = true`:
  rcases linX_dvd_det_My4_cases h2 is3a (D'.α0x 2) hα2_ne hdvd with ⟨rfl, hcases⟩ | ⟨rfl, hcases⟩
  · -- Cases 3b/3c (`is3a = false`):
    rcases hcases with ha1 | ha0 | ha01
    · -- `α0x 2 = (a0, 0)` with `a0 ≠ 0`: set `x5 0 = 0, x5 1 = 1` in `h11` ⇒ `v_y = ![0, f, f]` ⇒ `q2 ⬝ᵥ ![1, 1, 0] = 0`!
      have ha0 : D'.α0x 2 0 ≠ 0 := fun h => hα2_ne (by funext m; fin_cases m <;> assumption)
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![0, 1, y5 K 0, y5 K 1, y5 K 2]
      have hv_fix : ∀ j, ev0 (v_y j) = v_y j := hvy_fix_any 0 1
      have h0_1 := congrArg ev0 (congrFun h11 1)
      have h0_2 := congrArg ev0 (congrFun h11 2)
      have h0_0 := congrArg ev0 (congrFun h11 0)
      have hα_0 : ev0 (D'.α0xVec 2) = 0 := by simp [ev0, PureXData.α0xVec, linX, x5, ha1]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_0, hv_fix] at h0_0 h0_1 h0_2
      simp [ev0, x5] at h0_0 h0_1 h0_2
      have hvy0 : v_y 0 = 0 := by linear_combination -h0_2
      have hvy12 : v_y 1 = v_y 2 := by linear_combination h0_0
      -- Now evaluate `h11` at `x5 0 = 1, x5 1 = 0` ⇒ `C a0 * (q2 0 + q2 1) = 0`!
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      have hq_fix : ∀ j, ev1 (q2 j) = q2 j := hq2_fix_any 1 0
      have hv_fix1 : ∀ j, ev1 (v_y j) = v_y j := hvy_fix_any 1 0
      have h1_0 := congrArg ev1 (congrFun h11 0)
      have h1_1 := congrArg ev1 (congrFun h11 1)
      have hα_1 : ev1 (D'.α0xVec 2) = C (D'.α0x 2 0) := by simp [ev1, PureXData.α0xVec, linX, x5, ha1]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_1, hq_fix, hv_fix1] at h1_0 h1_1
      simp [ev1, x5] at h1_0 h1_1
      have hq01 : q2 0 + q2 1 = 0 := by
        have h : C (D'.α0x 2 0) * (q2 0 + q2 1) = 0 := by linear_combination h1_0 + h1_1 - hvy0 - hvy12
        exact (mul_eq_zero.mp h).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne ha0)
      exact hkill_v0 ![1, 1, 0] (by simpa [dotProduct, Fin.sum_univ_three] using hq01)
        (by simp [dotProduct, Fin.sum_univ_three, eH5]; exact show (1 : K) + 1 ≠ 0 by simpa [one_add_one_eq_two] using h2)
    · -- `α0x 2 = (0, a1)` with `a1 ≠ 0`: set `x5 0 = 1, x5 1 = 0` ⇒ `v_y 1 = 0, v_y 0 = v_y 2` ⇒ `q2 0 + q2 1 = 0`!
      have ha1 : D'.α0x 2 1 ≠ 0 := fun h => hα2_ne (by funext m; fin_cases m <;> assumption)
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      have hv_fix : ∀ j, ev0 (v_y j) = v_y j := hvy_fix_any 1 0
      have h0_1 := congrArg ev0 (congrFun h11 1)
      have h0_2 := congrArg ev0 (congrFun h11 2)
      have hα_0 : ev0 (D'.α0xVec 2) = 0 := by simp [ev0, PureXData.α0xVec, linX, x5, ha0]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_0, hv_fix] at h0_1 h0_2
      simp [ev0, x5] at h0_1 h0_2
      have hvy1 : v_y 1 = 0 := by linear_combination -h0_2
      have hvy02 : v_y 0 = v_y 2 := by linear_combination h0_1
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![0, 1, y5 K 0, y5 K 1, y5 K 2]
      have hq_fix : ∀ j, ev1 (q2 j) = q2 j := hq2_fix_any 0 1
      have hv_fix1 : ∀ j, ev1 (v_y j) = v_y j := hvy_fix_any 0 1
      have h1_0 := congrArg ev1 (congrFun h11 0)
      have h1_1 := congrArg ev1 (congrFun h11 1)
      have hα_1 : ev1 (D'.α0xVec 2) = C (D'.α0x 2 1) := by simp [ev1, PureXData.α0xVec, linX, x5, ha0]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_1, hq_fix, hv_fix1] at h1_0 h1_1
      simp [ev1, x5] at h1_0 h1_1
      have hq01 : q2 0 + q2 1 = 0 := by
        have h : C (D'.α0x 2 1) * (q2 0 + q2 1) = 0 := by linear_combination h1_0 + h1_1 - hvy1 - hvy02
        exact (mul_eq_zero.mp h).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne ha1)
      exact hkill_v0 ![1, 1, 0] (by simpa [dotProduct, Fin.sum_univ_three] using hq01)
        (by simp [dotProduct, Fin.sum_univ_three, eH5]; exact show (1 : K) + 1 ≠ 0 by simpa [one_add_one_eq_two] using h2)
    · -- `α0x 2 = (a0, a0)` with `a0 ≠ 0`: set `x5 0 = 1, x5 1 = -1` ⇒ `v_y 2 = 0, v_y 0 = v_y 1` ⇒ `q2 0 + q2 2 = 0`!
      have ha0 : D'.α0x 2 0 ≠ 0 := fun h => hα2_ne (by funext m; fin_cases m <;> simp [← ha01, h])
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, -1, y5 K 0, y5 K 1, y5 K 2]
      have hv_fix : ∀ j, ev0 (v_y j) = v_y j := hvy_fix_any 1 (-1)
      have h0_0 := congrArg ev0 (congrFun h11 0)
      have h0_2 := congrArg ev0 (congrFun h11 2)
      have hα_0 : ev0 (D'.α0xVec 2) = 0 := by simp [ev0, PureXData.α0xVec, linX, x5, ha01]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_0, hv_fix] at h0_0 h0_2
      simp [ev0, x5] at h0_0 h0_2
      have hvy2 : v_y 2 = 0 := by linear_combination h0_0
      have hvy01 : v_y 0 = v_y 1 := by linear_combination h0_2
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      have hq_fix : ∀ j, ev1 (q2 j) = q2 j := hq2_fix_any 1 0
      have hv_fix1 : ∀ j, ev1 (v_y j) = v_y j := hvy_fix_any 1 0
      have h1_0 := congrArg ev1 (congrFun h11 0)
      have h1_2 := congrArg ev1 (congrFun h11 2)
      have hα_1 : ev1 (D'.α0xVec 2) = C (D'.α0x 2 0) := by simp [ev1, PureXData.α0xVec, linX, x5]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_1, hq_fix, hv_fix1] at h1_0 h1_2
      simp [ev1, x5] at h1_0 h1_2
      have hq02 : q2 0 + q2 2 = 0 := by
        have h : C (D'.α0x 2 0) * (q2 0 + q2 2) = 0 := by linear_combination h1_0 + h1_2
        exact (mul_eq_zero.mp h).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne ha0)
      exact hkill_v0 ![1, 0, 1] (by simpa [dotProduct, Fin.sum_univ_three] using hq02)
        (by simp [dotProduct, Fin.sum_univ_three, eH5]; exact show (1 : K) + 1 ≠ 0 by simpa [one_add_one_eq_two] using h2)
  · -- Case 3a (`is3a = true`):
    rcases hcases with ha1 | ha0
    · -- Option 1 (`α0x 2 = (a0, 0)` with `a0 ≠ 0`): set `x5 0 = 0, x5 1 = 1` ⇒ `v_y 0 = v_y 1 = 0` ⇒ `q2 0 + q2 1 = 0`!
      have ha0 : D'.α0x 2 0 ≠ 0 := fun h => hα2_ne (by funext m; fin_cases m <;> assumption)
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![0, 1, y5 K 0, y5 K 1, y5 K 2]
      have hv_fix : ∀ j, ev0 (v_y j) = v_y j := hvy_fix_any 0 1
      have h0_0 := congrArg ev0 (congrFun h11 0)
      have h0_1 := congrArg ev0 (congrFun h11 1)
      have hα_0 : ev0 (D'.α0xVec 2) = 0 := by simp [ev0, PureXData.α0xVec, linX, x5, ha1]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_0, hv_fix] at h0_0 h0_1
      simp [ev0, x5] at h0_0 h0_1
      have hvy1 : v_y 1 = 0 := by linear_combination -h0_0
      have hvy0 : v_y 0 = 0 := by linear_combination -h0_1
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      have hq_fix : ∀ j, ev1 (q2 j) = q2 j := hq2_fix_any 1 0
      have hv_fix1 : ∀ j, ev1 (v_y j) = v_y j := hvy_fix_any 1 0
      have h1_0 := congrArg ev1 (congrFun h11 0)
      have h1_1 := congrArg ev1 (congrFun h11 1)
      have hα_1 : ev1 (D'.α0xVec 2) = C (D'.α0x 2 0) := by simp [ev1, PureXData.α0xVec, linX, x5, ha1]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_1, hq_fix, hv_fix1] at h1_0 h1_1
      simp [ev1, x5] at h1_0 h1_1
      have hq01 : q2 0 + q2 1 = 0 := by
        have h : C (D'.α0x 2 0) * (q2 0 + q2 1) = 0 := by linear_combination h1_0 + h1_1
        exact (mul_eq_zero.mp h).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne ha0)
      exact hkill_v0 ![1, 1, 0] (by simpa [dotProduct, Fin.sum_univ_three] using hq01)
        (by simp [dotProduct, Fin.sum_univ_three, eH5]; exact show (1 : K) + 1 ≠ 0 by simpa [one_add_one_eq_two] using h2)
    · -- Option 2 (`α0x 2 = (0, a1)` with `a1 ≠ 0`): Final Residual → `case3a_final_residual_impossible`!
      have ha1 : D'.α0x 2 1 ≠ 0 := fun h => hα2_ne (by funext m; fin_cases m <;> assumption)
      -- Step A: `v_y = f • ![1, 1, 0]` and `q2 = (a1⁻¹ • f) • ![1, 1, 0]`!
      let ev0 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![1, 0, y5 K 0, y5 K 1, y5 K 2]
      have hv_fix : ∀ j, ev0 (v_y j) = v_y j := hvy_fix_any 1 0
      have h0_0 := congrArg ev0 (congrFun h11 0)
      have h0_2 := congrArg ev0 (congrFun h11 2)
      have hα_0 : ev0 (D'.α0xVec 2) = 0 := by simp [ev0, PureXData.α0xVec, linX, x5, ha0]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_0, hv_fix] at h0_0 h0_2
      simp [ev0, x5] at h0_0 h0_2
      have hvy2 : v_y 2 = 0 := by linear_combination h0_0
      have hvy01 : v_y 0 = v_y 1 := by linear_combination h0_2
      let ev1 : R5 K →ₐ[K] R5 K := MvPolynomial.aeval ![0, 1, y5 K 0, y5 K 1, y5 K 2]
      have hq_fix : ∀ j, ev1 (q2 j) = q2 j := hq2_fix_any 0 1
      have hv_fix1 : ∀ j, ev1 (v_y j) = v_y j := hvy_fix_any 0 1
      have h1_0 := congrArg ev1 (congrFun h11 0)
      have h1_1 := congrArg ev1 (congrFun h11 1)
      have h1_2 := congrArg ev1 (congrFun h11 2)
      have hα_1 : ev1 (D'.α0xVec 2) = C (D'.α0x 2 1) := by simp [ev1, PureXData.α0xVec, linX, x5, ha0]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_three, My4_5, M_y4, M_y4_id, xFull, map_mul, map_add, map_neg, map_sub, hα_1, hq_fix, hv_fix1] at h1_0 h1_1 h1_2
      simp [ev1, x5] at h1_0 h1_1 h1_2
      have hq2_eq : q2 0 = q2 1 ∧ q2 2 = 0 := by
        have hCa1 : (C (D'.α0x 2 1) : R5 K) ≠ 0 := by simpa using (MvPolynomial.C_injective (Fin 5) K).ne ha1
        exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1_0 - h1_1 - hvy01)).resolve_left hCa1),
               h1_2.resolve_left ha1⟩
      -- `v_y 0 = (u 0 + u 1)⁻¹ • (y5 ⬝ᵥ C u)` and `u 0 + u 1 ≠ 0`:
      have hu01 : u 0 + u 1 ≠ 0 := by
        intro h0
        have : v_y ⬝ᵥ (fun i => C (u i)) = 0 := by
          simp only [dotProduct, Fin.sum_univ_three, hvy2, hvy01, zero_mul, add_zero]
          have hCu01 : C (u 0) + C (u 1) = (0 : R5 K) := by rw [← map_add, h0, map_zero]
          linear_combination v_y 1 * hCu01
        rw [hvy_dot_u] at this
        exact hu ((linY_eq_zero_iff u).mp (by simpa [dotProduct, linY, Fin.sum_univ_three, mul_comm] using this))
      let f_y : R5 K := C (u 0 + u 1)⁻¹ * (y5 K ⬝ᵥ fun i => C (u i))
      have hvy_eq : v_y = f_y • (fun j => C (eH5 K true j)) := by
        have hvy0_eq : v_y 0 = f_y := by
          have h1 : C (u 0 + u 1) * v_y 0 = y5 K ⬝ᵥ fun i => C (u i) := by
            rw [← hvy_dot_u]; simp only [dotProduct, Fin.sum_univ_three, hvy2, hvy01, zero_mul, add_zero, map_add]; ring
          calc v_y 0 = C (u 0 + u 1)⁻¹ * (C (u 0 + u 1) * v_y 0) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu01, map_one, one_mul]
            _ = f_y := by rw [h1]
        funext j; fin_cases j
        · simp [eH5, hvy0_eq]
        · simp [eH5, ← hvy01, hvy0_eq]
        · simp [eH5, hvy2]
      let g_y : R5 K := C (D'.α0x 2 1)⁻¹ * f_y
      have hQ0y_01 : (∀ j, D'.Q0yMat 0 j = 0) ∧ (∀ j, D'.Q0yMat 1 j = 0) :=
        ⟨fun j => hQ0y_lo 0 j (by omega), fun j => hQ0y_lo 1 j (by omega)⟩
      have hQ0y_2 : ∀ j, D'.Q0yMat 2 j = g_y * C (eH5 K true j) := by
        intro j
        have hq0_eq : q2 0 = g_y := by
          have hCa1 : C (D'.α0x 2 1)⁻¹ * C (D'.α0x 2 1) = (1 : R5 K) := by
            rw [← map_mul, inv_mul_cancel₀ ha1, map_one]
          have h1 : C (D'.α0x 2 1) * q2 0 = v_y 1 := by linear_combination h1_0
          calc q2 0 = C (D'.α0x 2 1)⁻¹ * (C (D'.α0x 2 1) * q2 0) := by rw [← mul_assoc, hCa1, one_mul]
            _ = g_y := by rw [h1, ← hvy01, show v_y 0 = f_y by simpa [eH5] using congrFun hvy_eq 0]
        change q2 j = _
        fin_cases j
        · simp [eH5, hq0_eq]
        · simp [eH5, ← hq2_eq.1, hq0_eq]
        · simp [eH5, hq2_eq.2]
      -- Step B: By `eta_a_linear_syzygy_span`, `Pt = M_ya (y5 K) * A` for `A ∈ GL₂(K)`!
      have hcol_span : ∀ j : Fin 2, ∃ c0 c1 : K, ∀ i : Fin 3,
          Pt i j = C c0 * M_ya (y5 K) i 0 + C c1 * M_ya (y5 K) i 1 := by
        intro j
        have hj := congrFun hetaPy ⟨j.val, by omega⟩
        have hsyz : dotProduct (eta_a_id (yVar K)) (fun i => lin3 (D'.P0y i ⟨j.val, by omega⟩)) = 0 := by
          apply embedY_injective
          have hj0 : (eta5 K true ᵥ* D'.P0yMat) ⟨j.val, by omega⟩ = 0 := hj
          rw [map_zero, ← hj0]
          simp [embedY, dotProduct, eta_a_id, eta5, eta_a, yVar, lin3, PureXData.P0yMat, linY,
            Matrix.vecMul, Fin.sum_univ_three]
        obtain ⟨c0, c1, hc⟩ := eta_a_linear_syzygy_span h2 (fun i => D'.P0y i ⟨j.val, by omega⟩) hsyz
        refine ⟨c0, c1, fun i => ?_⟩
        have hi := congrArg embedY (hc i)
        fin_cases i <;> simpa [Pt, embedY, lin3, linY, PureXData.P0yMat, M_ya_id, M_ya, yVar] using hi
      choose a0 a1 ha_span using hcol_span
      let A : Matrix (Fin 2) (Fin 2) K := ![![a0 0, a0 1], ![a1 0, a1 1]]
      have hA00 : A.map (C : K → R5 K) 0 0 = C (a0 0) := rfl
      have hA01 : A.map (C : K → R5 K) 0 1 = C (a0 1) := rfl
      have hA10 : A.map (C : K → R5 K) 1 0 = C (a1 0) := rfl
      have hA11 : A.map (C : K → R5 K) 1 1 = C (a1 1) := rfl
      have hPtA : Pt = M_ya (y5 K) * A.map (C : K → R5 K) := by
        apply Matrix.ext; intro i j
        fin_cases j
        · change Pt i 0 = (M_ya (y5 K) * A.map (C : K → R5 K)) i 0
          rw [ha_span 0 i, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA10]; ring
        · change Pt i 1 = (M_ya (y5 K) * A.map (C : K → R5 K)) i 1
          rw [ha_span 1 i, Matrix.mul_apply, Fin.sum_univ_two, hA01, hA11]; ring
      have hAdet : A.det ≠ 0 := by
        intro h0
        -- If `A.det = 0`, every `2 × 2` minor of `Pt = M_ya * A` vanishes, contradicting `hPt_ne`!
        apply hPt_ne
        change Pt i₁ 0 * Pt i₂ 1 - Pt i₁ 1 * Pt i₂ 0 = 0
        rw [hPtA]
        have h1 : (M_ya (y5 K) * A.map (C : K → R5 K)) i₁ 0 * (M_ya (y5 K) * A.map (C : K → R5 K)) i₂ 1 -
            (M_ya (y5 K) * A.map (C : K → R5 K)) i₁ 1 * (M_ya (y5 K) * A.map (C : K → R5 K)) i₂ 0 =
            (M_ya (y5 K) i₁ 0 * M_ya (y5 K) i₂ 1 - M_ya (y5 K) i₁ 1 * M_ya (y5 K) i₂ 0) * C A.det := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, hA00, hA01, hA10, hA11, map_sub, map_mul]
          have hd : A 0 0 = a0 0 ∧ A 0 1 = a0 1 ∧ A 1 0 = a1 0 ∧ A 1 1 = a1 1 := ⟨rfl, rfl, rfl, rfl⟩
          rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; ring
        rw [h1, h0, map_zero, mul_zero]
      -- Define `Ainv := A⁻¹`, `Qs' := A * Qs^{(0,1)}`, `Qy4' := A * Qy4^{(0,1)}`, `ℓx_2 := ℓx'^{(0,1)} ᵥ* Ainv`!
      let Ainv : Matrix (Fin 2) (Fin 2) K := A⁻¹
      have hAAinv : A * Ainv = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)
      have hAinvA : Ainv * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)
      -- From `D'.hPβ_split`: `Pt *ᵥ ![β0y 0, β0y 1] = 0` ⇒ `β0y 0 = β0y 1 = 0`;
      -- `Pt *ᵥ ![β0x 0, β0x 1] = w5 = M_ya *ᵥ x5` ⇒ `A.map C *ᵥ ![β0x 0, β0x 1] = x5`;
      -- and `ℓx'^{(0,1)} ⬝ᵥ ![β0x 0, β0x 1] = 0` ⇒ `(ℓx'^{(0,1)} ᵥ* Ainv) ⬝ᵥ x5 = 0`!
      have hβ0y_01 : D'.β0yVec 0 = 0 ∧ D'.β0yVec 1 = 0 := by
        have hmul : Pt *ᵥ ![D'.β0yVec 0, D'.β0yVec 1] = 0 := by
          funext i
          have h := congrFun D'.hPβ_split.2.2 i
          simp [Pt, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
            hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)] at h ⊢
          exact h
        have hv0 := mulVec_eq_zero_of_2x2_minor_ne_zero (by exact hPt_ne : Pt i₁ 0 * Pt i₂ 1 - Pt i₁ 1 * Pt i₂ 0 ≠ 0) hmul
        exact ⟨congrFun hv0 0, congrFun hv0 1⟩
      have hAβx : A.map (C : K → R5 K) *ᵥ ![D'.β0xVec 0, D'.β0xVec 1] = x5 K := by
        have hmul : M_ya (y5 K) *ᵥ (A.map (C : K → R5 K) *ᵥ ![D'.β0xVec 0, D'.β0xVec 1] - x5 K) = 0 := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hPtA]
          have h1 : Pt *ᵥ ![D'.β0xVec 0, D'.β0xVec 1] = w5 K true := by
            funext i
            have h := congrFun D'.hPβ_split.2.1 i
            simp [Pt, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
              hP0x, hℓx_hi 2 (by omega), hℓx_hi 3 (by omega), hℓx_hi 4 (by omega),
              hβ0y_01.1, hβ0y_01.2, hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega),
              hP0y_hi i 4 (by omega), linX] at h ⊢
            exact h
          rw [h1, w5_eq_My5_mulVec]; simp [My5]
        have hMy_ne : M_ya (y5 K) 0 0 * M_ya (y5 K) 1 1 - M_ya (y5 K) 0 1 * M_ya (y5 K) 1 0 ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval (fun k : Fin 5 => if 2 ≤ k.val then (1 : K) else 0)) h0
          simp [M_ya, y5] at this; exact h2 (by linear_combination -this)
        exact sub_eq_zero.mp (mulVec_eq_zero_of_2x2_minor_ne_zero hMy_ne hmul)
      -- Let `ℓt : Fin 2 → Fin 2 → K := fun j m => (Ainvᵀ *ᵥ fun k => ℓx' ⟨k.val, by omega⟩ m) j`
      -- i.e. `linX (ℓt 0) = (ℓx' 0, ℓx' 1) · col 0 of Ainv`, `linX (ℓt 1) = (ℓx' 0, ℓx' 1) · col 1 of Ainv`:
      let ℓt : Fin 2 → R5 K := (![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) ᵥ* Ainv.map (C : K → R5 K)
      have hℓt_dot_x : ℓt ⬝ᵥ x5 K = 0 := by
        rw [← hAβx, Matrix.dotProduct_mulVec]
        have hAA : Ainv.map (C : K → R5 K) * A.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hAinvA i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have h1 : (ℓt ᵥ* A.map (C : K → R5 K)) = ![linX (ℓx' 0), linX (ℓx' 1)] := by
          simp only [ℓt, Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
        rw [h1]
        have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, u i0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hu (funext hall)
        have h20 := congrFun D'.hPβ_split.1 i0
        have hℓ2 : linX (ℓx' 2) = 0 := by rw [hℓx_hi 2 (by omega)]; simp [linX]
        have hℓ3 : linX (ℓx' 3) = 0 := by rw [hℓx_hi 3 (by omega)]; simp [linX]
        have hℓ4 : linX (ℓx' 4) = 0 := by rw [hℓx_hi 4 (by omega)]; simp [linX]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, hP0x,
          hℓ2, hℓ3, hℓ4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          zero_mul, add_zero, mul_zero, Pi.zero_apply] at h20 ⊢
        have hfac : C (u i0) * (linX (ℓx' 0) * D'.β0xVec 0 + linX (ℓx' 1) * D'.β0xVec 1) = 0 := by
          linear_combination h20
        exact (mul_eq_zero.mp hfac).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hi0)
      -- Since `ℓt 0` and `ℓt 1` are pure-`x` linear forms with `ℓt 0 * x5 0 + ℓt 1 * x5 1 = 0`,
      -- we have `∃ lam_x : K, ℓt 0 = C lam_x * x5 1 ∧ ℓt 1 = -C lam_x * x5 0`!
      have hℓt_form : ∃ lam_x : K, ℓt 0 = C lam_x * x5 K 1 ∧ ℓt 1 = -C lam_x * x5 K 0 := by
        let l0 : Fin 2 → K := fun m => ℓx' 0 m * Ainv 0 0 + ℓx' 1 m * Ainv 1 0
        let l1 : Fin 2 → K := fun m => ℓx' 0 m * Ainv 0 1 + ℓx' 1 m * Ainv 1 1
        have hl0 : ℓt 0 = linX l0 := by simp [ℓt, l0, linX, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul]; ring
        have hl1 : ℓt 1 = linX l1 := by simp [ℓt, l1, linX, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul]; ring
        simp only [dotProduct, Fin.sum_univ_two, hl0, hl1] at hℓt_dot_x
        have h00 : l0 0 = 0 := by
          have := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0] : Fin 5 → K)) hℓt_dot_x
          simpa [dotProduct, Fin.sum_univ_two, linX, x5] using this
        have h11' : l1 1 = 0 := by
          have := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → K)) hℓt_dot_x
          simpa [dotProduct, Fin.sum_univ_two, linX, x5] using this
        have h01 : l0 1 + l1 0 = 0 := by
          have := congrArg (MvPolynomial.eval (![1, 1, 0, 0, 0] : Fin 5 → K)) hℓt_dot_x
          simp [dotProduct, Fin.sum_univ_two, linX, x5, h00, h11'] at this; linear_combination this
        refine ⟨l0 1, ?_, ?_⟩
        · rw [hl0]; simp [linX, h00]
        · rw [hl1]; simp [linX, h11', show l1 0 = -l0 1 by linear_combination h01]
      rcases hℓt_form with ⟨lam_x, hℓt0, hℓt1⟩
      have hlam_x_ne : lam_x ≠ 0 := by
        intro hl0
        -- If `lam_x = 0`, then `ℓt = 0`, so `ℓx' 0 = ℓx' 1 = 0`, so `Mfact 0 j = 0`, contradicting `det_My4_5_ne_zero`!
        have hℓt_0 : ℓt = 0 := by funext j; fin_cases j <;> simp [hℓt0, hℓt1, hl0]
        have hAA : Ainv.map (C : K → R5 K) * A.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hAinvA i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have hℓx01 : (![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) = 0 := by
          calc (![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) = ℓt ᵥ* A.map (C : K → R5 K) := by
                simp only [ℓt, Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
            _ = 0 := by rw [hℓt_0, Matrix.zero_vecMul]
        have hM0 : ∀ j, Mfact 0 j = 0 := fun j => by
          have h0 : linX (ℓx' 0) = 0 := by simpa using congrFun hℓx01 0
          have h1 : linX (ℓx' 1) = 0 := by simpa using congrFun hℓx01 1
          have h2' : linX (ℓx' 2) = 0 := by rw [hℓx_hi 2 (by omega)]; simp [linX]
          have h3' : linX (ℓx' 3) = 0 := by rw [hℓx_hi 3 (by omega)]; simp [linX]
          have h4' : linX (ℓx' 4) = 0 := by rw [hℓx_hi 4 (by omega)]; simp [linX]
          simp [Mfact, Matrix.vecMul, dotProduct, Fin.sum_univ_five, h0, h1, h2', h3', h4']
        have hMdet : Mfact.det = 0 := by rw [Matrix.det_fin_three]; simp [hM0]
        have hdet := congrArg Matrix.det hCM
        rw [Matrix.det_mul, hMdet, mul_zero] at hdet
        exact det_My4_5_ne_zero h2 true hdet.symm
      -- Step C: Show `Q0yMat r 0 = Q0yMat r 1 ∧ Q0yMat r 2 = 0` for all `r : Fin 5`!
      let Qy4_01 : Matrix (Fin 2) (Fin 3) K := Matrix.of fun r j => D'.Qy4 ⟨r.val, by omega⟩ j
      let Qy4' : Matrix (Fin 2) (Fin 3) K := A * Qy4_01
      have hQy4_v0 : ∀ v0 : Fin 3 → K, eH5 K true ⬝ᵥ v0 = 0 → Qy4' *ᵥ v0 = 0 := by
        intro v0 hv0
        let wα : Fin 3 → R5 K := (![0, D'.α0yVec 3, D'.α0yVec 4] : Fin 3 → R5 K) ᵥ* Cinv.map (C : K → R5 K)
        have hwα_eq : wα = y5 K - f_y • (fun j => C (eH5 K true j)) := by
          rw [← hvy_eq]; simp [v_y, wα]
        have hCinvC_map : Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hCinvC i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have hwα_Py3 : wα ⬝ᵥ (fun i => C (D'.Py4 i 3)) = D'.α0yVec 3 := by
          have h1 := congrFun (by rw [Matrix.vecMul_vecMul, hCinvC_map, Matrix.vecMul_one] :
            wα ᵥ* Cmat.map (C : K → R5 K) = ![0, D'.α0yVec 3, D'.α0yVec 4]) 1
          simpa [Matrix.vecMul, dotProduct, Cmat, Fin.sum_univ_three] using h1
        have hwα_Py4 : wα ⬝ᵥ (fun i => C (D'.Py4 i 4)) = D'.α0yVec 4 := by
          have h1 := congrFun (by rw [Matrix.vecMul_vecMul, hCinvC_map, Matrix.vecMul_one] :
            wα ᵥ* Cmat.map (C : K → R5 K) = ![0, D'.α0yVec 3, D'.α0yVec 4]) 2
          simpa [Matrix.vecMul, dotProduct, Cmat, Fin.sum_univ_three] using h1
        -- Left-multiply `D'.hLy4_split.2` by `wα` and right-multiply by `C ∘ v0`:
        have hdot := congrArg (fun M => (wα ᵥ* M) ⬝ᵥ (fun j => C (v0 j))) D'.hLy4_split.2
        simp only [Matrix.vecMul_zero, zero_dotProduct, Matrix.vecMul_add, add_dotProduct] at hdot
        have hterm1 : (wα ᵥ* (D'.P0yMat * D'.Qy4.map (C : K → R5 K))) ⬝ᵥ (fun j => C (v0 j)) =
            (wα ᵥ* M_ya (y5 K)) ⬝ᵥ (fun r => C ((Qy4' *ᵥ v0) r)) := by
          have hPQy : D'.P0yMat * D'.Qy4.map (C : K → R5 K) = M_ya (y5 K) * Qy4'.map (C : K → R5 K) := by
            have h1 : D'.P0yMat * D'.Qy4.map (C : K → R5 K) = Pt * Qy4_01.map (C : K → R5 K) := by
              apply Matrix.ext; intro i j
              simp [Pt, Qy4_01, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_two,
                hP0y_hi i 2 (by omega), hP0y_hi i 3 (by omega), hP0y_hi i 4 (by omega)]
            have h2 : A.map (C : K → R5 K) * Qy4_01.map (C : K → R5 K) = Qy4'.map (C : K → R5 K) := by
              apply Matrix.ext; intro i j; simp [Qy4', Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
            rw [h1, hPtA, Matrix.mul_assoc, h2]
          rw [hPQy, ← Matrix.vecMul_vecMul]
          simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.map_apply,
            Fin.sum_univ_three, Fin.sum_univ_two, map_add, map_mul]
          ring
        have hterm2 : (wα ᵥ* (D'.Py4.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) = 0 := by
          have hQ0y_v0 : (D'.α0yVec 3 • D'.Q0yMat 3 + D'.α0yVec 4 • D'.Q0yMat 4) ⬝ᵥ (fun j => C (v0 j)) = 0 := by
            have h02 := congrArg (· ⬝ᵥ (fun j => C (v0 j))) D'.hαQ_split.2.2
            rw [zero_dotProduct] at h02
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_five,
              hQ0y_01.1, hQ0y_01.2, hQ0y_2, mul_zero, zero_add] at h02
            have hev0 : (∑ j : Fin 3, D'.α0yVec 2 * (g_y * C (eH5 K true j)) * C (v0 j)) = 0 := by
              have : (∑ j : Fin 3, D'.α0yVec 2 * (g_y * C (eH5 K true j)) * C (v0 j)) =
                  D'.α0yVec 2 * g_y * C (eH5 K true ⬝ᵥ v0) := by
                simp [dotProduct, Fin.sum_univ_three, map_add, map_mul]; ring
              rw [this, hv0, map_zero, mul_zero]
            simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
            simp only [Fin.sum_univ_three] at h02 hev0
            linear_combination h02 - hev0
          have h1 : (wα ᵥ* (D'.Py4.map (C : K → R5 K) * D'.Q0yMat)) ⬝ᵥ (fun j => C (v0 j)) =
              (wα ⬝ᵥ fun i => C (D'.Py4 i 2)) * g_y * C (eH5 K true ⬝ᵥ v0) +
              (D'.α0yVec 3 • D'.Q0yMat 3 + D'.α0yVec 4 • D'.Q0yMat 4) ⬝ᵥ (fun j => C (v0 j)) := by
            rw [← hwα_Py3, ← hwα_Py4]
            generalize wα = w0
            simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.map_apply, Fin.sum_univ_five, Fin.sum_univ_three, hQ0y_01.1, hQ0y_01.2, hQ0y_2,
              mul_zero, zero_add, map_add, map_mul]
            generalize g_y = g0
            ring
          rw [h1, hv0, map_zero, mul_zero, zero_add, hQ0y_v0]
        rw [hterm1, hterm2, add_zero, hwα_eq] at hdot
        -- Now `(y5 - f_y • eH5) ᵥ* M_ya` has entries `2*y3*(y2-y1)` and `2*y1*y2 - f_y*(y1+y2)`!
        let c := Qy4' *ᵥ v0
        have hc_eq : C (c 0) * ((2 : R5 K) * y5 K 2 * (y5 K 1 - y5 K 0)) +
            C (c 1) * ((2 : R5 K) * y5 K 0 * y5 K 1 - f_y * (y5 K 0 + y5 K 1)) = 0 := by
          have h0 : ((y5 K - f_y • fun j => C (eH5 K true j)) ᵥ* M_ya (y5 K)) 0 =
              2 * y5 K 2 * (y5 K 1 - y5 K 0) := by
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M_ya, eH5]; ring
          have h1 : ((y5 K - f_y • fun j => C (eH5 K true j)) ᵥ* M_ya (y5 K)) 1 =
              2 * y5 K 0 * y5 K 1 - f_y * (y5 K 0 + y5 K 1) := by
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M_ya, eH5]; ring
          simp only [dotProduct, Fin.sum_univ_two, h0, h1] at hdot
          linear_combination hdot
        have hc1 : c 1 = 0 := by
          by_contra hc1_ne
          have hev1 := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = 2 then (1 : K) else 0)) hc_eq
          have hev2 := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = 3 then (1 : K) else 0)) hc_eq
          simp [f_y, y5, dotProduct, Fin.sum_univ_three, hc1_ne, inv_ne_zero hu01] at hev1 hev2
          exact hu01 (by rw [hev1, hev2, add_zero])
        have hc0 : c 0 = 0 := by
          have hev3 := congrArg (MvPolynomial.eval (fun k : Fin 5 => if k = 3 ∨ k = 4 then (1 : K) else 0)) hc_eq
          simp [hc1, y5] at hev3
          exact hev3.resolve_right h2
        funext r; fin_cases r <;> assumption
      -- Right-multiplying `D'.hLy4_split.2` by `v0 ∈ {![1, -1, 0], ![0, 0, 1]}` kills `P0y * Qy4` and `Py4·2 • q2`,
      -- leaving `Py4^{(3,4)} * (Q0y^{(3,4)} *ᵥ v0) = 0` ⇒ `Q0y^{(3,4)} *ᵥ v0 = 0` (via `Cinv`)!
      have hQ0y_v0 : ∀ (v0 : Fin 3 → K), eH5 K true ⬝ᵥ v0 = 0 →
          ∀ r : Fin 5, (∑ j : Fin 3, D'.Q0yMat r j * C (v0 j)) = 0 := by
        intro v0 hv0
        have hQy_kill := hQy4_v0 v0 hv0
        have hzero : ∀ i : Fin 3,
            C (D'.Py4 i 3) * (∑ j : Fin 3, D'.Q0yMat 3 j * C (v0 j)) +
            C (D'.Py4 i 4) * (∑ j : Fin 3, D'.Q0yMat 4 j * C (v0 j)) = 0 := by
          intro i
          have h := congrFun (congrArg (· *ᵥ (fun j => C (v0 j))) D'.hLy4_split.2) i
          simp only [Matrix.zero_mulVec, Pi.zero_apply, Matrix.add_mulVec, Pi.add_apply] at h
          have hPQy : ((D'.P0yMat * D'.Qy4.map (C : K → R5 K)) *ᵥ (fun j => C (v0 j))) i = 0 := by
            have h1 : D'.P0yMat * D'.Qy4.map (C : K → R5 K) = M_ya (y5 K) * Qy4'.map (C : K → R5 K) := by
              have h1a : D'.P0yMat * D'.Qy4.map (C : K → R5 K) = Pt * Qy4_01.map (C : K → R5 K) := by
                apply Matrix.ext; intro a b
                simp [Pt, Qy4_01, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_two,
                  hP0y_hi a 2 (by omega), hP0y_hi a 3 (by omega), hP0y_hi a 4 (by omega)]
              have h1b : A.map (C : K → R5 K) * Qy4_01.map (C : K → R5 K) = Qy4'.map (C : K → R5 K) := by
                apply Matrix.ext; intro a b; simp [Qy4', Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
              rw [h1a, hPtA, Matrix.mul_assoc, h1b]
            rw [h1, ← Matrix.mulVec_mulVec]
            have hqv : Qy4'.map (C : K → R5 K) *ᵥ (fun j => C (v0 j)) = 0 := by
              funext r
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum]
              rw [show (∑ x : Fin 3, Qy4' r x * v0 x) = (Qy4' *ᵥ v0) r from rfl, hQy_kill,
                Pi.zero_apply, map_zero]; rfl
            rw [hqv, Matrix.mulVec_zero, Pi.zero_apply]
          rw [hPQy, zero_add] at h
          have hPy2 : C (D'.Py4 i 2) * (∑ j : Fin 3, D'.Q0yMat 2 j * C (v0 j)) = 0 := by
            have : (∑ j : Fin 3, D'.Q0yMat 2 j * C (v0 j)) = g_y * C (eH5 K true ⬝ᵥ v0) := by
              simp [hQ0y_2, dotProduct, Fin.sum_univ_three, map_add, map_mul]; ring
            rw [this, hv0, map_zero, mul_zero, mul_zero]
          simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.map_apply,
            Fin.sum_univ_three, Fin.sum_univ_five, hQ0y_01.1, hQ0y_01.2, mul_zero, zero_add] at h ⊢
          simp only [Fin.sum_univ_three] at hPy2
          linear_combination h - hPy2
        -- Left-multiply by `Cinv.map C`:
        let z : Fin 3 → R5 K := ![0, ∑ j : Fin 3, D'.Q0yMat 3 j * C (v0 j), ∑ j : Fin 3, D'.Q0yMat 4 j * C (v0 j)]
        have hCz : Cmat.map (C : K → R5 K) *ᵥ z = 0 := by
          funext i; simp only [Matrix.mulVec, dotProduct, Cmat, z, Matrix.map_apply, Fin.sum_univ_three,
            Matrix.of_apply, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, Pi.zero_apply]
          simpa [Fin.sum_univ_three] using hzero i
        have hCinvC_map : Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hCinvC i) j; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        have hz0 : z = 0 := by
          calc z = 1 *ᵥ z := (Matrix.one_mulVec z).symm
            _ = (Cinv.map (C : K → R5 K) * Cmat.map (C : K → R5 K)) *ᵥ z := by rw [hCinvC_map]
            _ = Cinv.map (C : K → R5 K) *ᵥ (Cmat.map (C : K → R5 K) *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hCz, Matrix.mulVec_zero]
        intro r; fin_cases r
        · simp [hQ0y_01.1]
        · simp [hQ0y_01.2]
        · have : (∑ j : Fin 3, D'.Q0yMat 2 j * C (v0 j)) = g_y * C (eH5 K true ⬝ᵥ v0) := by
            simp [hQ0y_2, dotProduct, Fin.sum_univ_three, map_add, map_mul]; ring
          change ∑ j : Fin 3, D'.Q0yMat 2 j * C (v0 j) = 0; rw [this, hv0, map_zero, mul_zero]
        · exact congrFun hz0 1
        · exact congrFun hz0 2
      have hQ0y_eH : ∀ r : Fin 5, D'.Q0yMat r 0 = D'.Q0yMat r 1 ∧ D'.Q0yMat r 2 = 0 := by
        intro r
        have h1 := hQ0y_v0 ![1, -1, 0] (by simp [dotProduct, eH5, Fin.sum_univ_three]) r
        have h2' := hQ0y_v0 ![0, 0, 1] (by simp [dotProduct, eH5, Fin.sum_univ_three]) r
        simp [Fin.sum_univ_three] at h1 h2'
        exact ⟨by linear_combination h1, h2'⟩
      -- Step D: Final contradiction `2 = 0` from `D'.hLs_split.2` and `D'.hLs_split.1`!
      let Qs_01 : Matrix (Fin 2) (Fin 3) K := Matrix.of fun r j => D'.Qs ⟨r.val, by omega⟩ j
      let Qs' : Matrix (Fin 2) (Fin 3) K := A * Qs_01
      have hPQs_y : D'.P0yMat * D'.Qs.map (C : K → R5 K) = M_ya (y5 K) * Qs'.map (C : K → R5 K) := by
        have h1a : D'.P0yMat * D'.Qs.map (C : K → R5 K) = Pt * Qs_01.map (C : K → R5 K) := by
          apply Matrix.ext; intro a b
          simp [Pt, Qs_01, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_two,
            hP0y_hi a 2 (by omega), hP0y_hi a 3 (by omega), hP0y_hi a 4 (by omega)]
        have h1b : A.map (C : K → R5 K) * Qs_01.map (C : K → R5 K) = Qs'.map (C : K → R5 K) := by
          apply Matrix.ext; intro a b; simp [Qs', Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
        rw [h1a, hPtA, Matrix.mul_assoc, h1b]
      have hQs_diff : Qs' 0 0 - Qs' 0 1 = 1 := by
        have h20 := congrFun (congrFun D'.hLs_split.2 2) 0
        have h21 := congrFun (congrFun D'.hLs_split.2 2) 1
        rw [Matrix.add_apply, hPQs_y] at h20 h21
        have hsub : (M_ya (y5 K) * Qs'.map (C : K → R5 K)) 2 0 - (M_ya (y5 K) * Qs'.map (C : K → R5 K)) 2 1 =
            Mx4_5 K 2 0 - Mx4_5 K 2 1 := by
          have hPs_eq : (D'.Ps.map (C : K → R5 K) * D'.Q0yMat) 2 0 = (D'.Ps.map (C : K → R5 K) * D'.Q0yMat) 2 1 := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five, (hQ0y_eH 0).1, (hQ0y_eH 1).1,
              (hQ0y_eH 2).1, (hQ0y_eH 3).1, (hQ0y_eH 4).1]
          linear_combination h20 - h21 - hPs_eq
        have hev := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0] : Fin 5 → K)) hsub
        simp [M_ya, Mx4_5, M_x4, y5, Matrix.mul_apply, Fin.sum_univ_two] at hev
        linear_combination hev
      have hQs_12 : Qs' 1 2 = 1 := by
        have h12 := congrFun (congrFun D'.hLs_split.2 1) 2
        rw [Matrix.add_apply, hPQs_y] at h12
        have hPs2 : (D'.Ps.map (C : K → R5 K) * D'.Q0yMat) 1 2 = 0 := by
          simp [Matrix.mul_apply, Fin.sum_univ_five, (hQ0y_eH 0).2, (hQ0y_eH 1).2,
            (hQ0y_eH 2).2, (hQ0y_eH 3).2, (hQ0y_eH 4).2]
        rw [hPs2, add_zero] at h12
        have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0] : Fin 5 → K)) h12
        simpa [M_ya, Mx4_5, M_x4, y5, Matrix.mul_apply, Fin.sum_univ_two] using hev
      -- Now evaluate `D'.hLs_split.1` at row `i0` with `u i0 ≠ 0`:
      have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, u i0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      let B0 : Fin 3 → K := fun k => D'.Ps i0 3 * Cinv 1 k + D'.Ps i0 4 * Cinv 2 k
      have hLs1_row : ∀ j : Fin 3,
          C (u i0) * (ℓt 0 * C (Qs' 0 j) + ℓt 1 * C (Qs' 1 j)) +
          ∑ k : Fin 3, C (B0 k) * My4_5 K true k j = 0 := by
        intro j
        have h := congrFun (congrFun D'.hLs_split.1 i0) j
        have hAA : Ainv.map (C : K → R5 K) * A.map (C : K → R5 K) = 1 := by
          apply Matrix.ext; intro a b; rw [Matrix.mul_apply]; simp only [Matrix.map_apply, ← map_mul, ← map_sum]
          have h1 := congrFun (congrFun hAinvA a) b; rw [Matrix.mul_apply] at h1; rw [h1]
          by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
        have hℓQs : (D'.P0xMat * D'.Qs.map (C : K → R5 K)) i0 j =
            C (u i0) * (ℓt 0 * C (Qs' 0 j) + ℓt 1 * C (Qs' 1 j)) := by
          have h1 : (D'.P0xMat * D'.Qs.map (C : K → R5 K)) i0 j =
              C (u i0) * ((![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) ᵥ* Qs_01.map (C : K → R5 K)) j := by
            have hℓ2 : linX (ℓx' 2) = 0 := by rw [hℓx_hi 2 (by omega)]; simp [linX]
            have hℓ3 : linX (ℓx' 3) = 0 := by rw [hℓx_hi 3 (by omega)]; simp [linX]
            have hℓ4 : linX (ℓx' 4) = 0 := by rw [hℓx_hi 4 (by omega)]; simp [linX]
            simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Qs_01, Matrix.map_apply, Matrix.of_apply,
              Fin.sum_univ_five, Fin.sum_univ_two, hP0x, hℓ2, hℓ3, hℓ4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              zero_mul, add_zero, mul_zero]
            have h0' : (⟨(0 : Fin 2).val, by omega⟩ : Fin 5) = 0 := rfl
            have h1' : (⟨(1 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
            rw [h0', h1']
            ring
          have h2' : ((![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) ᵥ* Qs_01.map (C : K → R5 K)) j =
              ℓt 0 * C (Qs' 0 j) + ℓt 1 * C (Qs' 1 j) := by
            have hAQs : A.map (C : K → R5 K) * Qs_01.map (C : K → R5 K) = Qs'.map (C : K → R5 K) := by
              apply Matrix.ext; intro a b; simp [Qs', Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
            have : (![linX (ℓx' 0), linX (ℓx' 1)] : Fin 2 → R5 K) ᵥ* Qs_01.map (C : K → R5 K) =
                ℓt ᵥ* Qs'.map (C : K → R5 K) := by
              simp only [ℓt, Matrix.vecMul_vecMul, ← hAQs, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
            rw [this]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          rw [h1, h2']
        have hPsQx : (D'.Ps.map (C : K → R5 K) * D'.Q0xMat) i0 j =
            ∑ k : Fin 3, C (B0 k) * My4_5 K true k j := by
          have hQ3 : D'.Q0xMat 3 j = (Cinv.map (C : K → R5 K) * My4_5 K true) 1 j := by
            simpa [Mfact] using congrFun (congrFun hMfact_eq 1) j
          have hQ4 : D'.Q0xMat 4 j = (Cinv.map (C : K → R5 K) * My4_5 K true) 2 j := by
            simpa [Mfact] using congrFun (congrFun hMfact_eq 2) j
          simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_five,
            hQ0x_lo 0 j (by omega), hQ0x_lo 1 j (by omega), hQ0x_lo 2 j (by omega),
            mul_zero, zero_add, hQ3, hQ4, B0, Fin.sum_univ_three, map_add, map_mul]
          ring
        rw [Matrix.add_apply, hℓQs, hPsQx] at h
        exact h
      have heq0 : u i0 * (lam_x * Qs' 0 0) + B0 1 = 0 := by
        have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → K)) (hLs1_row 0)
        simpa [hℓt0, hℓt1, x5, My4_5, M_y4, M_y4_id, xFull, Fin.sum_univ_three] using h
      have heq1 : u i0 * (lam_x * Qs' 0 1) + B0 0 = 0 := by
        have h := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → K)) (hLs1_row 1)
        simpa [hℓt0, hℓt1, x5, My4_5, M_y4, M_y4_id, xFull, Fin.sum_univ_three] using h
      have heq2 : u i0 * (-lam_x * Qs' 1 2) + (-B0 0 + B0 1) = 0 := by
        have h := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0] : Fin 5 → K)) (hLs1_row 2)
        simpa [hℓt0, hℓt1, x5, My4_5, M_y4, M_y4_id, xFull, Fin.sum_univ_three] using h
      have h2ul : (2 : K) * u i0 * lam_x = 0 := by
        linear_combination heq0 - heq1 - heq2 - u i0 * lam_x * hQs_diff - u i0 * lam_x * hQs_12
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2ul).resolve_right hlam_x_ne)).elim h2 hi0

/-- Complete Case (Ib) impossibility (all three dimension pairs `(2,3)`, `(3,2)`, `(2,2)`). -/
theorem caseIb_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (hIb : CaseIbData K is3a) : False := by
  let D := hIb.D
  have hle : Vx D ≤ VyPerp D := Vx_le_VyPerp D hIb.hP0y_Q0x
  obtain ⟨hdim_sum, G, Ginv, hG, hPy_zero, hQx_zero, hVℓ_zero⟩ := adapted_basis_Vy_Vx D hle
  let D' := D.changeBasis G Ginv hG
  have hdy_eq : Module.finrank K (Vy D') = Module.finrank K (Vy D) := finrank_Vy_changeBasis D G Ginv hG
  have hdx_eq : Module.finrank K (Vx D') = Module.finrank K (Vx D) := finrank_Vx_changeBasis D G Ginv hG
  -- `D'.P0xMat i k = C (hIb.u i) * linX (ℓx' k)` where `ℓx' k m = ((fun r => hIb.ℓx r m) ᵥ* G) k`:
  let ℓx' : Fin 5 → Fin 2 → K := fun k m => ((fun r => hIb.ℓx r m) ᵥ* G) k
  have hP0x' : ∀ i k, D'.P0xMat i k = C (hIb.u i) * linX (ℓx' k) := by
    intro i k
    have hPx_eq : ∀ r m, D.P0x i r m = hIb.u i * hIb.ℓx r m := fun r m => by
      have := (linX_eq_zero_iff (fun t => D.P0x i r t - hIb.u i * hIb.ℓx r t)).mp (by
        have h := hIb.hP0x i r
        simp only [PureXData.P0xMat, Matrix.map_apply, linX, map_sub, map_mul] at h ⊢
        linear_combination h)
      exact sub_eq_zero.mp (congrFun this m)
    simp only [D', PureXData.changeBasis, PureXData.P0xMat, Matrix.map_apply, Matrix.of_apply,
      ℓx', Matrix.vecMul, dotProduct, linX, Fin.sum_univ_five, map_add, map_mul, hPx_eq]
    ring
  have hℓx'_hi : ∀ (k : Fin 5), Module.finrank K (Vy D) ≤ k.val → ℓx' k = 0 := fun k hk =>
    funext fun m => hVℓ_zero (fun r => hIb.ℓx r m) (fun w hw => hIb.hVℓ_le w hw m) k hk
  have hetaPy' : eta5 K is3a ᵥ* D'.P0yMat = 0 := by
    have hPG : D'.P0yMat = D.P0yMat * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r; rw [Matrix.mul_apply]
      simp only [D', PureXData.changeBasis, PureXData.P0yMat, Matrix.map_apply, Matrix.of_apply,
        linY, Fin.sum_univ_five, map_add, map_mul]
      ring
    rw [hPG, ← Matrix.vecMul_vecMul, hIb.hetaPy, Matrix.zero_vecMul]
  -- `dim (Vx D) ≥ 2` (since `rk (My4_5) = 3` and `P0x` has rank 1, `Py4 * Q0x` has rank ≥ 2 ⇒ `dim Vx ≥ 2`):
  have hdx_ge2 : 2 ≤ Module.finrank K (Vx D) := by
    by_contra hlt; push Not at hlt
    -- If `dim Vx ≤ 1`, then `D'.Q0x` has at most 1 nonzero row (row 4), so `D'.P0x * Qy4 + Py4 * Q0x` has rank ≤ 2!
    let A : Matrix (Fin 3) (Fin 3) (R5 K) :=
      Matrix.of fun i j => if j = 0 then C (hIb.u i) else if j = 1 then C (D'.Py4 i 4) else 0
    let B : Matrix (Fin 3) (Fin 3) (R5 K) :=
      Matrix.of fun i j =>
        if i = 0 then ((fun k => linX (ℓx' k)) ᵥ* D'.Qy4.map (C : K → R5 K)) j
        else if i = 1 then D'.Q0xMat 4 j else 0
    have hAB : D'.P0xMat * D'.Qy4.map (C : K → R5 K) + D'.Py4.map (C : K → R5 K) * D'.Q0xMat = A * B := by
      apply Matrix.ext; intro i j
      have hq : ∀ (r : Fin 5), r.val < 4 → D'.Q0xMat r j = 0 := fun r hr => by
        change linX (D'.Q0x r j) = 0; rw [hQx_zero r j (by omega)]; simp [linX]
      simp only [A, B, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, hP0x',
        hq 0 (by omega), hq 1 (by omega), hq 2 (by omega), hq 3 (by omega),
        ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, add_zero]
      ring
    rw [D'.hLy4_split.1] at hAB
    have hdet := congrArg Matrix.det hAB
    have hAdet : A.det = 0 := by rw [Matrix.det_fin_three]; simp [A]
    rw [Matrix.det_mul, hAdet, zero_mul] at hdet
    exact det_My4_5_ne_zero h2 is3a hdet
  have hdy_ge2 : 2 ≤ Module.finrank K (Vy D) := hIb.hP0y_rk2
  have hcases : (Module.finrank K (Vy D) = 2 ∧ Module.finrank K (Vx D) = 3) ∨
      (Module.finrank K (Vy D) = 3 ∧ Module.finrank K (Vx D) = 2) ∨
      (Module.finrank K (Vy D) = 2 ∧ Module.finrank K (Vx D) = 2) := by omega
  rcases hcases with ⟨hdy, hdx⟩ | ⟨hdy, hdx⟩ | ⟨hdy, hdx⟩
  · exact caseIb_23_impossible h2 D' hIb.u hIb.hu ℓx' hP0x' hetaPy'
      (hdy_eq.trans hdy) (hdx_eq.trans hdx)
      (fun i r hr => hPy_zero i r (by omega)) (fun r l hr => hQx_zero r l (by omega))
  · cases is3a
    · exact caseIb_32_3bc_impossible h2 D' hIb.u hIb.hu ℓx' hP0x' (fun k hk => hℓx'_hi k (by omega)) hetaPy'
        (hdy_eq.trans hdy) (hdx_eq.trans hdx)
        (fun i r hr => hPy_zero i r (by omega)) (fun r l hr => hQx_zero r l (by omega))
    · exact caseIb_32_3a_impossible h2 D' hetaPy' (hdy_eq.trans hdy)
  · exact caseIb_22_impossible h2 D' hIb.u hIb.hu ℓx' hP0x' (fun k hk => hℓx'_hi k (by omega)) hetaPy'
      (hdy_eq.trans hdy) (hdx_eq.trans hdx)
      (fun i r hr => hPy_zero i r (by omega)) (fun r l hr => hQx_zero r l (by omega))

/-- Complete pure-`x` impossibility (`PureXData K is3a → False`). -/
theorem pureX_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a) : False := by
  have haux : ∀ (D0 : PureXData K is3a),
      (∀ k₀ k₁ k₂ : Fin 5, (D0.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0) → False := by
    intro D0 hdet
    obtain ⟨hIb⟩ := step6_to_caseIb h2 D0 hdet
    exact caseIb_impossible h2 hIb
  rcases exists_all_3x3_minors_zero_P0_or_Q0 D with hP | hQ
  · exact haux D hP
  · let Dt : PureXData K is3a := PureXData.transpose D D
    exact haux Dt (by
      intro k₀ k₁ k₂
      have h1 := hQ k₀ k₁ k₂
      have hM : (Dt.P0Mat.submatrix id ![k₀, k₁, k₂]) =
          (D.Q0Mat.submatrix ![k₀, k₁, k₂] id)ᵀ := by
        apply Matrix.ext; intro i j
        rw [Matrix.transpose_apply]
        fin_cases j <;> simp [Dt, PureXData.transpose, PureXData.P0Mat, PureXData.Q0Mat]
      rw [hM, Matrix.det_transpose]
      exact h1)

/-- **Full Theorem C (Theorem 6.9)**: Over any field `K` with `2 ≠ 0`, for every nonzero linear
    form `ℓ` in `(x₁,…,x₄, y₁,…,y₄)`, there is no width-5 linear factorization `T|_H = Ã B`. -/
theorem theorem_C_full (h2 : (2 : K) ≠ 0) (ℓ : LinearForm8 K) (hℓ : ¬ ℓ.isZero) :
    IsEmpty (Width5Factorization K ℓ) := by
  by_cases hpair : ∃ k : Fin 4, (∀ i ≠ k, ℓ.α i = 0) ∧ (∀ j ≠ k, ℓ.β j = 0)
  · rcases hpair with ⟨k, hα, hβ⟩
    exact theorem_C_partA_case1_singlePair h2 ℓ k hα hβ
  · by_cases hα_ne : ∃ i : Fin 4, ℓ.α i ≠ 0
    · by_cases hβ_ne : ∃ j : Fin 4, ℓ.β j ≠ 0
      · exact theorem_C_partA_case2_mixed h2 ℓ hα_ne hβ_ne hpair
      · -- Pure-`x` with at least 2 nonzero coefficients:
        push Not at hβ_ne
        have hβ0 : ℓ.β = 0 := funext hβ_ne
        have h2coeff : ∃ i j : Fin 4, i ≠ j ∧ ℓ.α i ≠ 0 ∧ ℓ.α j ≠ 0 := by
          rcases hα_ne with ⟨i, hi⟩
          by_contra hall; push Not at hall
          exact hpair ⟨i, fun m hm => hall i m hm.symm hi, fun j _ => hβ_ne j⟩
        refine ⟨fun F => ?_⟩
        rcases pureX_reduce_to_normal_form ℓ hβ0 h2coeff F with h | h | h
        · rcases h with ⟨F3a⟩; exact pureX_impossible h2 (extract_3a F3a)
        · rcases h with ⟨F3b⟩; exact pureX_impossible h2 (extract_3b F3b)
        · rcases h with ⟨F3c⟩; exact pureX_impossible h2 (extract_3c F3c)
    · -- Pure-`y`: swap `x ↔ y` and reduce to pure-`x`!
      push Not at hα_ne
      have hβ_ne : ∃ j : Fin 4, ℓ.β j ≠ 0 := by
        by_contra h; push Not at h
        exact hℓ ⟨funext hα_ne, funext h⟩
      have hα0 : ℓ.α = 0 := funext hα_ne
      have h2coeff : ∃ i j : Fin 4, i ≠ j ∧ ℓ.β i ≠ 0 ∧ ℓ.β j ≠ 0 := by
        rcases hβ_ne with ⟨i, hi⟩
        by_contra hall; push Not at hall
        exact hpair ⟨i, fun j _ => hα_ne j, fun m hm => hall i m hm.symm hi⟩
      refine ⟨fun F => ?_⟩
      have F' : Width5Factorization K ⟨ℓ.β, ℓ.α⟩ := F.swapXY
      rcases pureX_reduce_to_normal_form ⟨ℓ.β, ℓ.α⟩ hα0 h2coeff F' with h | h | h
      · rcases h with ⟨F3a⟩; exact pureX_impossible h2 (extract_3a F3a)
      · rcases h with ⟨F3b⟩; exact pureX_impossible h2 (extract_3b F3b)
      · rcases h with ⟨F3c⟩; exact pureX_impossible h2 (extract_3c F3c)

end

end PureXCaseIb

end Perm4TheoremC
