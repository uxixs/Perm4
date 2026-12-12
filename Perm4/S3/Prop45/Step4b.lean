import Perm4.S3.Prop45.Step4a

/-!
# Proposition 4.5, Step 4 (part b): the normal form

Normal form (0-indexed): `v₃ = 0`, `w₄ = 0`, `A₀₄ = y₂`, `A₁₄ = y₁`, `B₃₀ = y₂`, `B₃₁ = y₁`.
After setting `y₁ = y₂ = 0` (the map `phiY`) the top blocks satisfy `P Q = q J`.
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

/-- Normal-form data. -/
structure NF (A : Matrix (Fin 4) (Fin 5) (P6 K)) (B : Matrix (Fin 5) (Fin 4) (P6 K))
    (v w : Fin 5 → P6 K) : Prop where
  prob : Prob A B v w
  hv1 : HomVec 1 v
  hw1 : HomVec 1 w
  hv3 : v 3 = 0
  hw4 : w 4 = 0
  hA04 : A 0 4 = Y2
  hA14 : A 1 4 = Y1
  hB30 : B 3 0 = Y2
  hB31 : B 3 1 = Y1

lemma phiY_Y1 : phiY (Y1 : P6 K) = 0 := by simp [phiY, Y1]
lemma phiY_Y2 : phiY (Y2 : P6 K) = 0 := by simp [phiY, Y2]
lemma phiY_q : phiY (qPoly : P6 K) = qPoly := by simp [phiY, qPoly, X3, X4, Y3, Y4]
lemma phiY_C (a : K) : phiY (C a : P6 K) = C a := by simp [phiY]
lemma phiY_X4 : phiY (X4 : P6 K) = X4 := by simp [phiY, X4]
lemma phiY_X3 : phiY (X3 : P6 K) = X3 := by simp [phiY, X3]

lemma phiY_homog {p : P6 K} (hp : p.IsHomogeneous 1) : (phiY p).IsHomogeneous 1 := by
  have := hp.aeval (S := K) (τ := Fin 6) (n := 1)
    (g := fun i : Fin 6 => if i = 2 ∨ i = 3 then 0 else X i) ?_
  · simpa [phiY] using this
  · intro i
    split_ifs
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _

/-- The identities obtained by applying `phiY` to the normal form. -/
theorem NF.phi_eqs {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (N : NF A B v w) :
    let φ := (phiY : P6 K →ₐ[K] P6 K)
    (φ (A 0 0) * φ (B 0 0) + φ (A 0 1) * φ (B 1 0) + φ (A 0 2) * φ (B 2 0) = 0) ∧
    (φ (A 0 0) * φ (B 0 1) + φ (A 0 1) * φ (B 1 1) + φ (A 0 2) * φ (B 2 1) = qPoly) ∧
    (φ (A 1 0) * φ (B 0 0) + φ (A 1 1) * φ (B 1 0) + φ (A 1 2) * φ (B 2 0) = qPoly) ∧
    (φ (A 1 0) * φ (B 0 1) + φ (A 1 1) * φ (B 1 1) + φ (A 1 2) * φ (B 2 1) = 0) ∧
    (φ (A 0 0) * φ (v 0) + φ (A 0 1) * φ (v 1) + φ (A 0 2) * φ (v 2) = 0) ∧
    (φ (A 1 0) * φ (v 0) + φ (A 1 1) * φ (v 1) + φ (A 1 2) * φ (v 2) = 0) ∧
    (φ (w 0) * φ (B 0 0) + φ (w 1) * φ (B 1 0) + φ (w 2) * φ (B 2 0) = 0) ∧
    (φ (w 0) * φ (B 0 1) + φ (w 1) * φ (B 1 1) + φ (w 2) * φ (B 2 1) = 0) ∧
    (φ (w 0) * φ (v 0) + φ (w 1) * φ (v 1) + φ (w 2) * φ (v 2) = 0) := by
  intro φ
  have hT : ∀ i j, φ (TT i j) = ∑ k, φ (A i k) * φ (B k j) := by
    intro i j
    rw [← N.prob.lin.hAB, Matrix.mul_apply, map_sum]
    simp only [map_mul]
  have hAv : ∀ i, ∑ k, φ (A i k) * φ (v k) = 0 := by
    intro i
    have := congrArg φ (congrFun N.prob.hAv i)
    simpa [mulVec, dotProduct, map_sum] using this
  have hwB : ∀ j, ∑ k, φ (w k) * φ (B k j) = 0 := by
    intro j
    have := congrArg φ (congrFun N.prob.hwB j)
    simpa [vecMul, dotProduct, map_sum] using this
  have hwv : ∑ k, φ (w k) * φ (v k) = 0 := by
    have := congrArg φ N.prob.hvw
    simpa [dotProduct, map_sum] using this
  have hA04 : φ (A 0 4) = 0 := by rw [N.hA04]; exact phiY_Y2
  have hA14 : φ (A 1 4) = 0 := by rw [N.hA14]; exact phiY_Y1
  have hB30 : φ (B 3 0) = 0 := by rw [N.hB30]; exact phiY_Y2
  have hB31 : φ (B 3 1) = 0 := by rw [N.hB31]; exact phiY_Y1
  have hv3 : φ (v 3) = 0 := by rw [N.hv3, map_zero]
  have hw4 : φ (w 4) = 0 := by rw [N.hw4, map_zero]
  have T00 := hT 0 0
  have T01 := hT 0 1
  have T10 := hT 1 0
  have T11 := hT 1 1
  rw [TT00, map_zero] at T00
  rw [TT01, phiY_q] at T01
  rw [TT10, phiY_q] at T10
  rw [TT11, map_zero] at T11
  simp only [Fin.sum_univ_five, hA04, hA14, hB30, hB31, mul_zero, zero_mul,
    add_zero] at T00 T01 T10 T11
  have A0 := hAv 0
  have A1 := hAv 1
  have W0 := hwB 0
  have W1 := hwB 1
  simp only [Fin.sum_univ_five, hA04, hA14, hB30, hB31, hv3, hw4, mul_zero, zero_mul,
    add_zero] at A0 A1 W0 W1 hwv
  exact ⟨T00.symm, T01.symm, T10.symm, T11.symm, A0, A1, W0, W1, hwv⟩

/-- Normal form, case 1: both reduced kernel vectors survive `y₁ = y₂ = 0`. -/
theorem NF.case1 {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (N : NF A B v w)
    (hx : ¬ (phiY (v 0) = 0 ∧ phiY (v 1) = 0 ∧ phiY (v 2) = 0))
    (hy : ¬ (phiY (w 0) = 0 ∧ phiY (w 1) = 0 ∧ phiY (w 2) = 0)) : False := by
  obtain ⟨s00, s01, s10, s11, x0, x1, y0, y1, yx⟩ := N.phi_eqs
  set φ := (phiY : P6 K →ₐ[K] P6 K)
  let M3 : Matrix (Fin 3) (Fin 3) (P6 K) := !![φ (B 0 0), φ (B 0 1), φ (v 0);
    φ (B 1 0), φ (B 1 1), φ (v 1); φ (B 2 0), φ (B 2 1), φ (v 2)]
  let y : Fin 3 → P6 K := ![φ (w 0), φ (w 1), φ (w 2)]
  have hy0 : y ≠ 0 := by
    intro h; apply hy
    exact ⟨by simpa [y] using congrFun h 0, by simpa [y] using congrFun h 1,
      by simpa [y] using congrFun h 2⟩
  have hyM : y ᵥ* M3 = 0 := by
    funext k
    fin_cases k
    · simpa [y, M3, vecMul, dotProduct, Fin.sum_univ_three] using y0
    · simpa [y, M3, vecMul, dotProduct, Fin.sum_univ_three] using y1
    · simpa [y, M3, vecMul, dotProduct, Fin.sum_univ_three] using yx
  obtain ⟨γ, hγ, hMγ⟩ := exists_mulVec_of_vecMul M3 y hy0 hyM
  have e0 := congrFun hMγ 0
  have e1 := congrFun hMγ 1
  have e2 := congrFun hMγ 2
  simp [M3, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have hq := qPoly_ne_zero (K := K)
  have g1 : qPoly * γ 1 = 0 := by
    linear_combination φ (A 0 0) * e0 + φ (A 0 1) * e1 + φ (A 0 2) * e2 - γ 0 * s00
      - γ 1 * s01 - γ 2 * x0
  have g0 : qPoly * γ 0 = 0 := by
    linear_combination φ (A 1 0) * e0 + φ (A 1 1) * e1 + φ (A 1 2) * e2 - γ 0 * s10
      - γ 1 * s11 - γ 2 * x1
  have hg0 := (mul_eq_zero.mp g0).resolve_left hq
  have hg1 := (mul_eq_zero.mp g1).resolve_left hq
  rw [hg0, hg1] at e0 e1 e2
  simp only [mul_zero, zero_add] at e0 e1 e2
  have hg2 : γ 2 ≠ 0 := by
    intro h; apply hγ; funext k; fin_cases k
    · exact hg0
    · exact hg1
    · exact h
  apply hx
  exact ⟨(mul_eq_zero.mp e0).resolve_right hg2, (mul_eq_zero.mp e1).resolve_right hg2,
    (mul_eq_zero.mp e2).resolve_right hg2⟩

/-- Normal form, case 2: the reduced right kernel vector dies at `y₁ = y₂ = 0`. -/
theorem NF.case2 (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (N : NF A B v w)
    (hpv : ¬ IsMulConst v)
    (hx : phiY (v 0) = 0 ∧ phiY (v 1) = 0 ∧ phiY (v 2) = 0) : False := by
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨a0, b0, ha0⟩ := lin_of_phiY_zero (N.hv1 0) hx0
  obtain ⟨a1, b1, ha1⟩ := lin_of_phiY_zero (N.hv1 1) hx1
  obtain ⟨a2, b2, ha2⟩ := lin_of_phiY_zero (N.hv1 2) hx2
  set φ := (phiY : P6 K →ₐ[K] P6 K)
  by_cases h4 : φ (v 4) = 0
  · -- Case 2b: Step 3 with `λ = (y₁, y₂)`.
    obtain ⟨a4, b4, ha4⟩ := lin_of_phiY_zero (N.hv1 4) h4
    have hvab : v = fun k => Y1 * C (![a0, a1, a2, 0, a4] k) + Y2 * C (![b0, b1, b2, 0, b4] k) := by
      funext k
      fin_cases k
      · simp [ha0]; ring
      · simp [ha1]; ring
      · simp [ha2]; ring
      · simp [N.hv3]
      · simp [ha4]; ring
    exact step3 h2 N.prob N.hw1 Y1 Y2 Y2_isHomogeneous Y2_ne_zero Y2_not_dvd_Y1 _ _ hvab
      (hind_of_not_mulConst hpv Y1 Y2 _ _ hvab)
  · -- Case 2a: Case (3,3)(i).
    obtain ⟨s00, s01, s10, s11, -, -, -, -, -⟩ := N.phi_eqs
    have hAv0 := congrFun N.prob.hAv 0
    have hAv1 := congrFun N.prob.hAv 1
    simp only [mulVec, dotProduct, Fin.sum_univ_five, N.hv3, N.hA04, N.hA14, mul_zero,
      add_zero, Pi.zero_apply] at hAv0 hAv1
    rw [ha0, ha1, ha2] at hAv0 hAv1
    set pa0 := A 0 0 * C a0 + A 0 1 * C a1 + A 0 2 * C a2
    set pb0 := A 0 0 * C b0 + A 0 1 * C b1 + A 0 2 * C b2
    set pa1 := A 1 0 * C a0 + A 1 1 * C a1 + A 1 2 * C a2
    set pb1 := A 1 0 * C b0 + A 1 1 * C b1 + A 1 2 * C b2
    have hlin : ∀ i : Fin 4, ∀ a b c : K,
        (A i 0 * C a + A i 1 * C b + A i 2 * C c).IsHomogeneous 1 := by
      intro i a b c
      exact ((homog_mul_C (N.prob.lin.hA i 0) a).add (homog_mul_C (N.prob.lin.hA i 1) b)).add
        (homog_mul_C (N.prob.lin.hA i 2) c)
    obtain ⟨c0, hc0a, hc0b⟩ := split_lin_pair Y1 Y2 pa0 (pb0 + v 4) Y2_isHomogeneous Y2_ne_zero
      Y2_not_dvd_Y1 (hlin 0 a0 a1 a2) (by linear_combination hAv0)
    obtain ⟨c1, hc1a, hc1b⟩ := split_lin_pair Y1 Y2 (pa1 + v 4) pb1 Y2_isHomogeneous Y2_ne_zero
      Y2_not_dvd_Y1 ((hlin 1 a0 a1 a2).add (N.hv1 4)) (by linear_combination hAv1)
    have fa0 : φ pa0 = 0 := by rw [hc0a, map_mul, phiY_Y2, mul_zero]
    have fb0 : φ pb0 = -φ (v 4) := by
      have := congrArg φ hc0b
      rw [map_add, map_neg, map_mul, phiY_Y1, mul_zero, neg_zero] at this
      linear_combination this
    have fa1 : φ pa1 = -φ (v 4) := by
      have := congrArg φ hc1a
      rw [map_add, map_mul, phiY_Y2, mul_zero] at this
      linear_combination this
    have fb1 : φ pb1 = 0 := by rw [hc1b, map_neg, map_mul, phiY_Y1, mul_zero, neg_zero]
    set v50 := Perm4S2.linFormOfHomog1 (φ (v 4))
    have hv50 : v50.toPoly = φ (v 4) :=
      Perm4S2.linFormOfHomog1_toPoly _ (phiY_homog (N.hv1 4))
    let P0 : Matrix (Fin 2) (Fin 3) (P6 K) :=
      !![φ (A 0 0), φ (A 0 1), φ (A 0 2); φ (A 1 0), φ (A 1 1), φ (A 1 2)]
    let R0 : Matrix (Fin 3) (Fin 2) (P6 K) :=
      !![φ (B 0 0), φ (B 0 1); φ (B 1 0), φ (B 1 1); φ (B 2 0), φ (B 2 1)]
    let r12 : Matrix (Fin 3) (Fin 2) K := !![a0, b0; a1, b1; a2, b2]
    refine GapB.Case33I.case33_i_contradiction P0 R0 r12 v50 (by rw [hv50]; exact h4) ?_ ?_
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [P0, R0, JMat, Matrix.mul_apply, Fin.sum_univ_three]
      exacts [s00, s01, s10, s11]
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [P0, r12, JMat, Matrix.mul_apply, Fin.sum_univ_three, hv50]
      · have := fa0; simpa [pa0, phiY_C] using this
      · have := fb0; simpa [pb0, phiY_C] using this
      · have := fa1; simpa [pa1, phiY_C] using this
      · have := fb1; simpa [pb1, phiY_C] using this

/-- The swap of the last two coordinates. -/
def swap34 : Matrix (Fin 5) (Fin 5) K :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0]

lemma swap34_mul_self : (swap34 : Matrix (Fin 5) (Fin 5) K) * swap34 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap34, Matrix.mul_apply, Fin.sum_univ_five]

/-- The normal form is self-dual under transposition followed by swapping `3 ↔ 4`. -/
theorem NF.dual {A : Matrix (Fin 4) (Fin 5) (P6 K)} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    {v w : Fin 5 → P6 K} (N : NF A B v w) :
    NF (Bᵀ * (swap34 : Matrix (Fin 5) (Fin 5) K).map (C : K → P6 K)) (swap34.map (C : K → P6 K) * Aᵀ)
      (swap34.map (C : K → P6 K) *ᵥ w) (v ᵥ* swap34.map (C : K → P6 K)) := by
  have S := swap34_mul_self (K := K)
  refine ⟨N.prob.transpose.xf swap34 swap34 S S, xf_homVec _ N.hw1, xf_homCovec _ N.hv1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [swap34, mulVec, dotProduct, Fin.sum_univ_five, N.hw4]
  · simp [swap34, vecMul, dotProduct, Fin.sum_univ_five, N.hv3]
  · simp [swap34, Matrix.mul_apply, Fin.sum_univ_five, N.hB30]
  · simp [swap34, Matrix.mul_apply, Fin.sum_univ_five, N.hB31]
  · simp [swap34, Matrix.mul_apply, Fin.sum_univ_five, N.hA04]
  · simp [swap34, Matrix.mul_apply, Fin.sum_univ_five, N.hA14]

/-- The normal form is impossible. -/
theorem NF.false (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (N : NF A B v w)
    (hpv : ¬ IsMulConst v) (hpw : ¬ IsMulConst w) : False := by
  by_cases hx : phiY (v 0) = 0 ∧ phiY (v 1) = 0 ∧ phiY (v 2) = 0
  · exact N.case2 h2 hpv hx
  by_cases hy : phiY (w 0) = 0 ∧ phiY (w 1) = 0 ∧ phiY (w 2) = 0
  · refine N.dual.case2 h2 (not_mulConst_xf swap34 swap34 swap34_mul_self hpw) ?_
    simpa [swap34, mulVec, dotProduct, Fin.sum_univ_five] using hy
  · exact N.case1 hx hy

end

end Perm4.S3.Prop45
