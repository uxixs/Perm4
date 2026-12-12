import Perm4.BidegreeAndAbsorption
import Perm4.S2.Prop43_Theorem
import Perm4.Bridge32ToThmC

namespace Perm4.Bridge43

open scoped BigOperators
open Matrix MvPolynomial

/-- Over any field `K`, if `N.abpPoly = targetPerm4 K` and `ℓ₀ ≠ 0`, `μ₀ ≠ 0`,
    then `a₀ ⬝ᵥ b₀ = 0`. -/
lemma dot_a0_b0_eq_zero {K : Type*} [Field K]
    (N : Perm4.Bidegree.NormalForm5 K)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0) :
    N.a₀ ⬝ᵥ N.b₀ = 0 := by
  have h00 := N.bideg_00 h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right hμ)).resolve_left hℓ

/-- At any point `v : Fin 8 → K` where `ℓ₀(v) = 0` and `μ₀(v) = 0`,
    `A₀(v) * B₀(v) = TMat(v)`. -/
lemma eval_A0_mul_B0_eq_TMat {K : Type*} [Field K]
    (N : Perm4.Bidegree.NormalForm5 K)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (v : Fin 8 → K)
    (hvℓ : MvPolynomial.eval v N.ℓ₀ = 0)
    (hvμ : MvPolynomial.eval v N.μ₀ = 0) :
    N.A₀.map (MvPolynomial.eval v) * N.B₀.map (MvPolynomial.eval v) =
      (Perm4S2.TMat K).map (MvPolynomial.eval v) := by
  have hab0 := dot_a0_b0_eq_zero N h hℓ hμ
  apply Matrix.ext; intro i j
  have h11 := congrArg (MvPolynomial.eval v) (N.bideg_11 h i j)
  have hmap_mul : MvPolynomial.eval v ((N.A₀ * N.B₀) i j) =
      (N.A₀.map (MvPolynomial.eval v) * N.B₀.map (MvPolynomial.eval v)) i j := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  simp only [hab0, zero_mul, add_zero, map_add, map_mul, hvℓ, hvμ] at h11; rw [hmap_mul] at h11
  
  simpa using h11

/-- At any point `v` with `ℓ₀(v) = 0` and `μ₀(v) = 0`, `A₀(v) *ᵥ b₀(v) = 0`. -/
lemma eval_A0_mulVec_b0_eq_zero {K : Type*} [Field K]
    (N : Perm4.Bidegree.NormalForm5 K)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (v : Fin 8 → K)
    (hvℓ : MvPolynomial.eval v N.ℓ₀ = 0) :
    N.A₀.map (MvPolynomial.eval v) *ᵥ (fun r => MvPolynomial.eval v (N.b₀ r)) = 0 := by
  have hab0 := dot_a0_b0_eq_zero N h hℓ hμ
  funext i
  have h10 := congrFun (N.bideg_10 h) i
  simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
             Pi.zero_apply] at h10
  have hsum : (N.A₀ *ᵥ N.b₀) i +
      N.ℓ₀ * ((N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i +
              (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i) = 0 := by
    have hfact : N.μ₀ * ((N.A₀ *ᵥ N.b₀) i +
        N.ℓ₀ * ((N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i +
                (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i)) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp hfact).resolve_left hμ
  have hev := congrArg (MvPolynomial.eval v) hsum
  simp only [map_add, map_mul, hvℓ, zero_mul, add_zero, map_zero] at hev
  simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using hev

/-- At any point `v` with `ℓ₀(v) = 0` and `μ₀(v) = 0`, `a₀(v) ᵥ* B₀(v) = 0`. -/
lemma eval_a0_vecMul_B0_eq_zero {K : Type*} [Field K]
    (N : Perm4.Bidegree.NormalForm5 K)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (v : Fin 8 → K)
    (hvμ : MvPolynomial.eval v N.μ₀ = 0) :
    (fun r => MvPolynomial.eval v (N.a₀ r)) ᵥ* N.B₀.map (MvPolynomial.eval v) = 0 := by
  have hab0 := dot_a0_b0_eq_zero N h hℓ hμ
  funext j
  have h01 := congrFun (N.bideg_01 h) j
  simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
             Pi.zero_apply] at h01
  have hsum : (N.a₀ ᵥ* N.B₀) j +
      N.μ₀ * ((N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j +
              (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j) = 0 := by
    have hfact : N.ℓ₀ * ((N.a₀ ᵥ* N.B₀) j +
        N.μ₀ * ((N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j +
                (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j)) = 0 := by
      linear_combination h01
    exact (mul_eq_zero.mp hfact).resolve_left hℓ
  have hev := congrArg (MvPolynomial.eval v) hsum
  simp only [map_add, map_mul, hvμ, zero_mul, add_zero, map_zero] at hev
  simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using hev

/-- At any point `v ∈ {ℓ₀ = μ₀ = 0}` where `a₀(v) ≠ 0` and `b₀(v) ≠ 0`,
    `F8(v) = 0`. -/
theorem eval_F8_eq_zero_of_eval_a0_b0_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (v : Fin 8 → K)
    (hvℓ : MvPolynomial.eval v N.ℓ₀ = 0)
    (hvμ : MvPolynomial.eval v N.μ₀ = 0)
    (ha : (fun r => MvPolynomial.eval v (N.a₀ r)) ≠ 0)
    (hb : (fun r => MvPolynomial.eval v (N.b₀ r)) ≠ 0) :
    MvPolynomial.eval v (Perm4S2.F8 K) = 0 := by
  have hab0 := dot_a0_b0_eq_zero N h hℓ hμ
  have hT := eval_A0_mul_B0_eq_TMat N h hℓ hμ v hvℓ hvμ
  have hAb := eval_A0_mulVec_b0_eq_zero N h hℓ hμ v hvℓ
  have haB := eval_a0_vecMul_B0_eq_zero N h hℓ hμ v hvμ
  have horth : (fun r => MvPolynomial.eval v (N.a₀ r)) ⬝ᵥ
      (fun r => MvPolynomial.eval v (N.b₀ r)) = 0 := by
    have hev := congrArg (MvPolynomial.eval v) hab0
    simpa [dotProduct, map_sum, map_mul] using hev
  have hdetAB : (N.A₀.map (MvPolynomial.eval v) * N.B₀.map (MvPolynomial.eval v)).det = 0 :=
    Perm4.Bidegree.lemma42_orth_kernel_det_zero
      (N.A₀.map (MvPolynomial.eval v))
      (N.B₀.map (MvPolynomial.eval v))
      (fun r => MvPolynomial.eval v (N.b₀ r))
      (fun r => MvPolynomial.eval v (N.a₀ r))
      hb ha hAb haB horth
  have hdet0 : ((Perm4S2.TMat K).map (MvPolynomial.eval v)).det = 0 := by
    rwa [← hT]
  have hdet_eq : ((Perm4S2.TMat K).map (MvPolynomial.eval v)).det =
      -4 * MvPolynomial.eval v (Perm4S2.F8 K) := by
    have hmd := RingHom.map_det (MvPolynomial.eval v) (Perm4S2.TMat K)
    rw [Perm4S2.det_TMat_eq] at hmd
    simpa [RingHom.mapMatrix_apply] using hmd.symm
  rw [hdet_eq] at hdet0
  have hm4 : (-4 : K) ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    exact neg_ne_zero.mpr h4
  exact (mul_eq_zero.mp hdet0).resolve_left hm4


/-- Homogeneity of degree 1 implies `eval` is linear on `Fin 8 → K`. -/
lemma eval_homog1_add_smul {K : Type*} [Field K]
    (f : MvPolynomial (Fin 8) K) (hf : f.IsHomogeneous 1)
    (v w : Fin 8 → K) (t : K) :
    MvPolynomial.eval (fun m => v m + t * w m) f =
      MvPolynomial.eval v f + t * MvPolynomial.eval w f := by
  have hlin : f = (Perm4.Bridge32ToThmC.ofHomog1 f).toPoly :=
    (Perm4.Bridge32ToThmC.ofHomog1_toPoly hf).symm
  conv_lhs => rw [hlin]
  conv_rhs => rw [hlin]
  simp only [Perm4TheoremC.LinearForm8.toPoly, Perm4TheoremC.X8, Perm4TheoremC.Y8,
             map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
             Fin.sum_univ_four]
  ring

/-- Zariski density on `W = {ℓ₀ = μ₀ = 0}`: if neither `a₀` nor `b₀` vanishes identically
    on `W`, then `F8` vanishes at every point `v ∈ W`. -/
theorem eval_F8_eq_zero_on_W_of_nonvanishing {K : Type*} [Field K] [Infinite K]
    (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1) (hμ1 : N.μ₀.IsHomogeneous 1)
    (ha1 : ∀ r, (N.a₀ r).IsHomogeneous 1) (hb1 : ∀ r, (N.b₀ r).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (va : Fin 8 → K) (hvaℓ : MvPolynomial.eval va N.ℓ₀ = 0) (hvaμ : MvPolynomial.eval va N.μ₀ = 0)
    (ra : Fin 5) (ha_ne : MvPolynomial.eval va (N.a₀ ra) ≠ 0)
    (vb : Fin 8 → K) (hvbℓ : MvPolynomial.eval vb N.ℓ₀ = 0) (hvbμ : MvPolynomial.eval vb N.μ₀ = 0)
    (rb : Fin 5) (hb_ne : MvPolynomial.eval vb (N.b₀ rb) ≠ 0) :
    ∀ v : Fin 8 → K, MvPolynomial.eval v N.ℓ₀ = 0 → MvPolynomial.eval v N.μ₀ = 0 →
      MvPolynomial.eval v (Perm4S2.F8 K) = 0 := by
  obtain ⟨w, hwℓ, hwμ, hwa, hwb⟩ :
      ∃ w : Fin 8 → K, MvPolynomial.eval w N.ℓ₀ = 0 ∧ MvPolynomial.eval w N.μ₀ = 0 ∧
        MvPolynomial.eval w (N.a₀ ra) ≠ 0 ∧ MvPolynomial.eval w (N.b₀ rb) ≠ 0 := by
    by_cases h1 : MvPolynomial.eval va (N.b₀ rb) ≠ 0
    · exact ⟨va, hvaℓ, hvaμ, ha_ne, h1⟩
    · push Not at h1
      by_cases h2' : MvPolynomial.eval vb (N.a₀ ra) ≠ 0
      · exact ⟨vb, hvbℓ, hvbμ, h2', hb_ne⟩
      · push Not at h2'
        refine ⟨fun m => va m + 1 * vb m, ?_, ?_, ?_, ?_⟩
        · rw [eval_homog1_add_smul _ hℓ1, hvaℓ, hvbℓ]; ring
        · rw [eval_homog1_add_smul _ hμ1, hvaμ, hvbμ]; ring
        · rw [eval_homog1_add_smul _ (ha1 ra), h2']; simpa using ha_ne
        · rw [eval_homog1_add_smul _ (hb1 rb), h1]; simpa using hb_ne
  intro v hvℓ hvμ
  let P : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C
      (fun m : Fin 8 => Polynomial.C (v m) + Polynomial.X * Polynomial.C (w m))
      (Perm4S2.F8 K)
  have hPeval : ∀ t : K, P.eval t = MvPolynomial.eval (fun m => v m + t * w m) (Perm4S2.F8 K) := by
    intro t
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext c; simp
    rw [hcomp, MvPolynomial.eval₂_id]
    apply congrArg (fun f => MvPolynomial.eval f (Perm4S2.F8 K))
    funext m
    simp
    ring
  have hPzero : P = 0 := by
    classical
    by_contra hPne
    let bad : Finset K :=
      P.roots.toFinset ∪ {-(MvPolynomial.eval v (N.a₀ ra) / MvPolynomial.eval w (N.a₀ ra)),
                          -(MvPolynomial.eval v (N.b₀ rb) / MvPolynomial.eval w (N.b₀ rb))}
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have htP : t ∉ P.roots.toFinset := fun hmem => ht (Finset.mem_union_left _ hmem)
    have hta : t ≠ -(MvPolynomial.eval v (N.a₀ ra) / MvPolynomial.eval w (N.a₀ ra)) := by
      intro heq; apply ht; apply Finset.mem_union_right; simp [heq]
    have htb : t ≠ -(MvPolynomial.eval v (N.b₀ rb) / MvPolynomial.eval w (N.b₀ rb)) := by
      intro heq; apply ht; apply Finset.mem_union_right; simp [heq]
    have hPa_ne : MvPolynomial.eval (fun m => v m + t * w m) (N.a₀ ra) ≠ 0 := by
      rw [eval_homog1_add_smul _ (ha1 ra)]
      intro heq
      apply hta
      field_simp [hwa]
      linear_combination heq
    have hPb_ne : MvPolynomial.eval (fun m => v m + t * w m) (N.b₀ rb) ≠ 0 := by
      rw [eval_homog1_add_smul _ (hb1 rb)]
      intro heq
      apply htb
      field_simp [hwb]
      linear_combination heq
    have hF0 : MvPolynomial.eval (fun m => v m + t * w m) (Perm4S2.F8 K) = 0 :=
      eval_F8_eq_zero_of_eval_a0_b0_ne_zero h2 N h hℓ hμ (fun m => v m + t * w m)
        (by rw [eval_homog1_add_smul _ hℓ1, hvℓ, hwℓ]; ring)
        (by rw [eval_homog1_add_smul _ hμ1, hvμ, hwμ]; ring)
        (fun h0 => hPa_ne (congrFun h0 ra))
        (fun h0 => hPb_ne (congrFun h0 rb))
    have hroot : t ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def, hPeval]
      exact hF0
    exact htP hroot
  have h0 := hPeval 0
  rw [hPzero, Polynomial.eval_zero] at h0
  simpa using h0.symm

end Perm4.Bridge43






