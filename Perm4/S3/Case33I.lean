import Perm4.S3.QIrred

namespace GapB.Case33I

open Matrix MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K]

lemma cauchy_binet_2x3 {R : Type*} [CommRing R]
    (P : Matrix (Fin 2) (Fin 3) R) (Q : Matrix (Fin 3) (Fin 2) R) :
    (P * Q).det =
      (P 0 0 * P 1 1 - P 0 1 * P 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) +
      (P 0 0 * P 1 2 - P 0 2 * P 1 0) * (Q 0 0 * Q 2 1 - Q 0 1 * Q 2 0) +
      (P 0 1 * P 1 2 - P 0 2 * P 1 1) * (Q 1 0 * Q 2 1 - Q 1 1 * Q 2 0) := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  ring

lemma minors_Z_eq_zero_of_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (P : Matrix (Fin 2) (Fin 3) R) (Z : Matrix (Fin 3) (Fin 2) R)
    (hPZ : P * Z = 0)
    (hP : (P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0) ∨
          (P 0 0 * P 1 2 - P 0 2 * P 1 0 ≠ 0) ∨
          (P 0 1 * P 1 2 - P 0 2 * P 1 1 ≠ 0)) :
    (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = 0) ∧
    (Z 0 0 * Z 2 1 - Z 0 1 * Z 2 0 = 0) ∧
    (Z 1 0 * Z 2 1 - Z 1 1 * Z 2 0 = 0) := by
  have e00 : P 0 0 * Z 0 0 + P 0 1 * Z 1 0 + P 0 2 * Z 2 0 = 0 := by
    have := congr_fun (congr_fun hPZ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have e01 : P 0 0 * Z 0 1 + P 0 1 * Z 1 1 + P 0 2 * Z 2 1 = 0 := by
    have := congr_fun (congr_fun hPZ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have e10 : P 1 0 * Z 0 0 + P 1 1 * Z 1 0 + P 1 2 * Z 2 0 = 0 := by
    have := congr_fun (congr_fun hPZ 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have e11 : P 1 0 * Z 0 1 + P 1 1 * Z 1 1 + P 1 2 * Z 2 1 = 0 := by
    have := congr_fun (congr_fun hPZ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  rcases hP with hp01 | hp02 | hp12
  · refine ⟨(mul_eq_zero.mp ?_).resolve_left hp01,
            (mul_eq_zero.mp ?_).resolve_left hp01,
            (mul_eq_zero.mp ?_).resolve_left hp01⟩
    · linear_combination
        ((P 1 0 * Z 0 1 + P 1 1 * Z 1 1 + P 1 2 * Z 2 1) - P 1 2 * Z 2 1) * e00 +
        (-(P 1 0 * Z 0 0 + P 1 1 * Z 1 0 + P 1 2 * Z 2 0) + P 1 2 * Z 2 0) * e01 +
        (P 0 2 * Z 2 1) * e10 + (-P 0 2 * Z 2 0) * e11
    · linear_combination
        (P 1 1 * Z 2 1) * e00 + (-P 1 1 * Z 2 0) * e01 +
        (-P 0 1 * Z 2 1) * e10 + (P 0 1 * Z 2 0) * e11
    · linear_combination
        (-P 1 0 * Z 2 1) * e00 + (P 1 0 * Z 2 0) * e01 +
        (P 0 0 * Z 2 1) * e10 + (-P 0 0 * Z 2 0) * e11
  · refine ⟨(mul_eq_zero.mp ?_).resolve_left hp02,
            (mul_eq_zero.mp ?_).resolve_left hp02,
            (mul_eq_zero.mp ?_).resolve_left hp02⟩
    · linear_combination
        (P 1 2 * Z 1 1) * e00 + (-P 1 2 * Z 1 0) * e01 +
        (-P 0 2 * Z 1 1) * e10 + (P 0 2 * Z 1 0) * e11
    · linear_combination
        ((P 1 0 * Z 0 1 + P 1 1 * Z 1 1 + P 1 2 * Z 2 1) - P 1 1 * Z 1 1) * e00 +
        (-(P 1 0 * Z 0 0 + P 1 1 * Z 1 0 + P 1 2 * Z 2 0) + P 1 1 * Z 1 0) * e01 +
        (P 0 1 * Z 1 1) * e10 + (-P 0 1 * Z 1 0) * e11
    · linear_combination
        (P 1 0 * Z 1 1) * e00 + (-P 1 0 * Z 1 0) * e01 +
        (-P 0 0 * Z 1 1) * e10 + (P 0 0 * Z 1 0) * e11
  · refine ⟨(mul_eq_zero.mp ?_).resolve_left hp12,
            (mul_eq_zero.mp ?_).resolve_left hp12,
            (mul_eq_zero.mp ?_).resolve_left hp12⟩
    · linear_combination
        (-P 1 2 * Z 0 1) * e00 + (P 1 2 * Z 0 0) * e01 +
        (P 0 2 * Z 0 1) * e10 + (-P 0 2 * Z 0 0) * e11
    · linear_combination
        (P 1 1 * Z 0 1) * e00 + (-P 1 1 * Z 0 0) * e01 +
        (-P 0 1 * Z 0 1) * e10 + (P 0 1 * Z 0 0) * e11
    · linear_combination
        ((P 1 0 * Z 0 1 + P 1 1 * Z 1 1 + P 1 2 * Z 2 1) - P 1 0 * Z 0 1) * e00 +
        (-(P 1 0 * Z 0 0 + P 1 1 * Z 1 0 + P 1 2 * Z 2 0) + P 1 0 * Z 0 0) * e01 +
        (P 0 0 * Z 0 1) * e10 + (-P 0 0 * Z 0 0) * e11

lemma exists_eval_zero_q_ne_zero [IsDomain K] (L : LinForm K) :
    ∃ p : Fin 6 → K,
      MvPolynomial.eval p L.toPoly = 0 ∧
      MvPolynomial.eval p (qPoly (K := K)) ≠ 0 := by
  by_cases ha3 : L.x3 = 0
  · by_cases hb4 : L.y4 = 0
    · refine ⟨![1, 0, 0, 0, 0, 1], ?_, ?_⟩
      · rw [eval_linForm_vec6]; simp [ha3, hb4]
      · rw [eval_q_vec6]; simp
    · by_cases ha4 : L.x4 = 0
      · by_cases hb3 : L.y3 = 0
        · refine ⟨![0, 1, 0, 0, 1, 0], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [ha4, hb3]
          · rw [eval_q_vec6]; simp
        · refine ⟨![1, 0, 0, 0, L.y4, -L.y3], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [ha3, ha4]; ring
          · rw [eval_q_vec6]; simp [neg_ne_zero.mpr hb3]
      · by_cases hb3 : L.y3 = 0
        · refine ⟨![1, L.y4, 0, 0, 0, -L.x4], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [ha3, hb3]; ring
          · rw [eval_q_vec6]; simp [neg_ne_zero.mpr ha4]
        · refine ⟨![0, L.y3, 0, 0, -L.x4, 0], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp; ring
          · rw [eval_q_vec6]
            have : L.y3 * -L.x4 ≠ 0 := mul_ne_zero hb3 (neg_ne_zero.mpr ha4)
            simpa using this
  · by_cases hb4 : L.y4 = 0
    · by_cases ha4 : L.x4 = 0
      · by_cases hb3 : L.y3 = 0
        · refine ⟨![0, 1, 0, 0, 1, 0], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [ha4, hb3]
          · rw [eval_q_vec6]; simp
        · refine ⟨![L.y3, 1, 0, 0, -L.x3, 0], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [ha4, hb4]; ring
          · rw [eval_q_vec6]; simp [neg_ne_zero.mpr ha3]
      · by_cases hb3 : L.y3 = 0
        · refine ⟨![L.x4, -L.x3, 0, 0, 0, 1], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp [hb3, hb4]; ring
          · rw [eval_q_vec6]; simpa using ha4
        · refine ⟨![0, L.y3, 0, 0, -L.x4, 0], ?_, ?_⟩
          · rw [eval_linForm_vec6]; simp; ring
          · rw [eval_q_vec6]
            have : L.y3 * -L.x4 ≠ 0 := mul_ne_zero hb3 (neg_ne_zero.mpr ha4)
            simpa using this
    · refine ⟨![L.y4, 0, 0, 0, 0, -L.x3], ?_, ?_⟩
      · rw [eval_linForm_vec6]; simp; ring
      · rw [eval_q_vec6]
        have : L.y4 * -L.x3 ≠ 0 := mul_ne_zero hb4 (neg_ne_zero.mpr ha3)
        simpa using this

theorem case33_i_contradiction [IsDomain K]
    (P0 : Matrix (Fin 2) (Fin 3) (P6 K))
    (R0 : Matrix (Fin 3) (Fin 2) (P6 K))
    (r12 : Matrix (Fin 3) (Fin 2) K)
    (v50 : LinForm K) (hv : v50.toPoly ≠ 0)
    (hPR : P0 * R0 = (qPoly (K := K)) • JMat)
    (hPr : P0 * r12.map (C : K → P6 K) = (-v50.toPoly) • (JMat (K := K))) :
    False := by
  have hP_ne :
      (P0 0 0 * P0 1 1 - P0 0 1 * P0 1 0 ≠ 0) ∨
      (P0 0 0 * P0 1 2 - P0 0 2 * P0 1 0 ≠ 0) ∨
      (P0 0 1 * P0 1 2 - P0 0 2 * P0 1 1 ≠ 0) := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h01, h02, h12⟩
    have hdet : (P0 * R0).det = 0 := by
      rw [cauchy_binet_2x3, h01, h02, h12]
      ring
    rw [hPR] at hdet
    have hqJ : (qPoly (K := K) • (JMat (K := K))).det = -(qPoly (K := K)) ^ 2 := by
      simp [Matrix.det_fin_two, JMat]; ring
    rw [hqJ] at hdet
    have hq2 : (qPoly (K := K)) ^ 2 = 0 := by linear_combination -hdet
    exact qPoly_ne_zero (sq_eq_zero_iff.mp hq2)
  set Z : Matrix (Fin 3) (Fin 2) (P6 K) := v50.toPoly • R0 + (qPoly (K := K)) • r12.map (C : K → P6 K)
  have hPZ : P0 * Z = 0 := by
    apply Matrix.ext
    intro i j
    have hpr_ij := congr_fun (congr_fun hPR i) j
    have hpr2_ij := congr_fun (congr_fun hPr i) j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_three, JMat] at hpr_ij hpr2_ij ⊢ <;>
      linear_combination v50.toPoly * hpr_ij + (qPoly (K := K)) * hpr2_ij
  obtain ⟨hz01, hz02, hz12⟩ := minors_Z_eq_zero_of_mul_eq_zero P0 Z hPZ hP_ne
  obtain ⟨p, hv0, hqp⟩ := exists_eval_zero_q_ne_zero v50
  have hqp2 : (MvPolynomial.eval p (qPoly (K := K))) ^ 2 ≠ 0 := pow_ne_zero 2 hqp
  have hZeval : ∀ i j, MvPolynomial.eval p (Z i j) =
      MvPolynomial.eval p (qPoly (K := K)) * r12 i j := by
    intro i j
    simp [Z, hv0, smul_eq_mul]
  have hr01 : r12 0 0 * r12 1 1 - r12 0 1 * r12 1 0 = 0 := by
    have h := congr_arg (MvPolynomial.eval p) hz01
    simp only [map_sub, map_mul, map_zero, hZeval] at h
    have h' : (MvPolynomial.eval p (qPoly (K := K))) ^ 2 *
        (r12 0 0 * r12 1 1 - r12 0 1 * r12 1 0) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hqp2
  have hr02 : r12 0 0 * r12 2 1 - r12 0 1 * r12 2 0 = 0 := by
    have h := congr_arg (MvPolynomial.eval p) hz02
    simp only [map_sub, map_mul, map_zero, hZeval] at h
    have h' : (MvPolynomial.eval p (qPoly (K := K))) ^ 2 *
        (r12 0 0 * r12 2 1 - r12 0 1 * r12 2 0) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hqp2
  have hr12 : r12 1 0 * r12 2 1 - r12 1 1 * r12 2 0 = 0 := by
    have h := congr_arg (MvPolynomial.eval p) hz12
    simp only [map_sub, map_mul, map_zero, hZeval] at h
    have h' : (MvPolynomial.eval p (qPoly (K := K))) ^ 2 *
        (r12 1 0 * r12 2 1 - r12 1 1 * r12 2 0) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hqp2
  have hdetPr : (P0 * r12.map (C : K → P6 K)).det = 0 := by
    rw [cauchy_binet_2x3 (P := P0) (Q := r12.map (C : K → P6 K))]
    have c01 : C (r12 0 0) * C (r12 1 1) - C (r12 0 1) * C (r12 1 0) = (0 : P6 K) := by
      rw [← map_mul, ← map_mul, ← map_sub, hr01, map_zero]
    have c02 : C (r12 0 0) * C (r12 2 1) - C (r12 0 1) * C (r12 2 0) = (0 : P6 K) := by
      rw [← map_mul, ← map_mul, ← map_sub, hr02, map_zero]
    have c12 : C (r12 1 0) * C (r12 2 1) - C (r12 1 1) * C (r12 2 0) = (0 : P6 K) := by
      rw [← map_mul, ← map_mul, ← map_sub, hr12, map_zero]
    simp [c01, c02, c12]
  rw [hPr] at hdetPr
  have hvJ : ((-v50.toPoly) • (JMat (K := K))).det = -(v50.toPoly) ^ 2 := by
    simp [Matrix.det_fin_two, JMat]; ring
  rw [hvJ] at hdetPr
  have hv2 : (v50.toPoly) ^ 2 = 0 := by linear_combination -hdetPr
  exact hv (sq_eq_zero_iff.mp hv2)

lemma minorVec_cross_identities {R : Type*} [CommRing R]
    (P0 : Matrix (Fin 2) (Fin 3) R) (v0 : Fin 3 → R)
    (hPv : P0 *ᵥ v0 = 0) :
    let m0 := P0 0 1 * P0 1 2 - P0 0 2 * P0 1 1
    let m1 := -(P0 0 0 * P0 1 2 - P0 0 2 * P0 1 0)
    let m2 := P0 0 0 * P0 1 1 - P0 0 1 * P0 1 0
    m0 * v0 1 = m1 * v0 0 ∧
    m0 * v0 2 = m2 * v0 0 ∧
    m1 * v0 2 = m2 * v0 1 := by
  have r0 : P0 0 0 * v0 0 + P0 0 1 * v0 1 + P0 0 2 * v0 2 = 0 := by
    have := congr_fun hPv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have r1 : P0 1 0 * v0 0 + P0 1 1 * v0 1 + P0 1 2 * v0 2 = 0 := by
    have := congr_fun hPv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  refine ⟨?_, ?_, ?_⟩
  · linear_combination P0 1 2 * r0 - P0 0 2 * r1
  · linear_combination -P0 1 1 * r0 + P0 0 1 * r1
  · linear_combination P0 1 0 * r0 - P0 0 0 * r1

def partL0 (L : LinForm K) : LinForm K :=
  ⟨L.x3, L.x4, 0, 0, L.y3, L.y4⟩

lemma decomp_y1_y2 (L : LinForm K) :
    L.toPoly = (partL0 L).toPoly + C L.y1 * Y1 + C L.y2 * Y2 := by
  simp [LinForm.toPoly, partL0]
  ring

lemma y1_y2_coeff_eq_neg_v50_J
    (P0 : Matrix (Fin 2) (Fin 3) (LinForm K))
    (P1 P2 : Matrix (Fin 2) (Fin 3) K)
    (r1 r2 : Fin 3 → K)
    (v50 : LinForm K) (c1 c2 : K)
    (hP0_L0 : ∀ i j, (P0 i j).y1 = 0 ∧ (P0 i j).y2 = 0)
    (hv50_L0 : v50.y1 = 0 ∧ v50.y2 = 0)
    (hAv : ∀ i : Fin 2,
      (∑ k : Fin 3, ((P0 i k).toPoly + C (P1 i k) * Y1 + C (P2 i k) * Y2) *
        (C (r1 k) * Y1 + C (r2 k) * Y2)) +
      (if i = 0 then Y2 else Y1) * (v50.toPoly + C c1 * Y1 + C c2 * Y2) = 0) :
    P0.map LinForm.toPoly *
      (Matrix.of fun (k : Fin 3) (j : Fin 2) => if j = 0 then r1 k else r2 k).map (C : K → P6 K) =
      (-v50.toPoly) • (JMat (K := K)) := by
  have eval_y1 : ∀ (i : Fin 2) (a b f g : K),
      (∑ k : Fin 3, ((P0 i k).x3 * a + (P0 i k).x4 * b +
                     (P0 i k).y3 * f + (P0 i k).y4 * g) * r1 k) +
      (if i = 0 then 0 else v50.x3 * a + v50.x4 * b + v50.y3 * f + v50.y4 * g) = 0 := by
    intro i a b f g
    fin_cases i
    · have h1 := congr_arg (MvPolynomial.eval ![a, b, 1, 0, f, g]) (hAv 0)
      have h0 := congr_arg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) (hAv 0)
      simp [eval_linForm_vec6, Y1, Y2, Fin.sum_univ_three, hP0_L0, hv50_L0] at h1 h0 ⊢
      linear_combination h1 - h0
    · have h1 := congr_arg (MvPolynomial.eval ![a, b, 1, 0, f, g]) (hAv 1)
      have h0 := congr_arg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) (hAv 1)
      simp [eval_linForm_vec6, Y1, Y2, Fin.sum_univ_three, hP0_L0, hv50_L0] at h1 h0 ⊢
      linear_combination h1 - h0
  have eval_y2 : ∀ (i : Fin 2) (a b f g : K),
      (∑ k : Fin 3, ((P0 i k).x3 * a + (P0 i k).x4 * b +
                     (P0 i k).y3 * f + (P0 i k).y4 * g) * r2 k) +
      (if i = 0 then v50.x3 * a + v50.x4 * b + v50.y3 * f + v50.y4 * g else 0) = 0 := by
    intro i a b f g
    fin_cases i
    · have h1 := congr_arg (MvPolynomial.eval ![a, b, 0, 1, f, g]) (hAv 0)
      have h0 := congr_arg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) (hAv 0)
      simp [eval_linForm_vec6, Y1, Y2, Fin.sum_univ_three, hP0_L0, hv50_L0] at h1 h0 ⊢
      linear_combination h1 - h0
    · have h1 := congr_arg (MvPolynomial.eval ![a, b, 0, 1, f, g]) (hAv 1)
      have h0 := congr_arg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) (hAv 1)
      simp [eval_linForm_vec6, Y1, Y2, Fin.sum_univ_three, hP0_L0, hv50_L0] at h1 h0 ⊢
      linear_combination h1 - h0
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j
  · have hx3 := eval_y1 0 1 0 0 0
    have hx4 := eval_y1 0 0 1 0 0
    have hy3 := eval_y1 0 0 0 1 0
    have hy4 := eval_y1 0 0 0 0 1
    simp [Fin.sum_univ_three] at hx3 hx4 hy3 hy4
    simp [Fin.sum_univ_three, JMat, LinForm.toPoly, hP0_L0]
    have hsum :
        C ((P0 0 0).x3 * r1 0 + (P0 0 1).x3 * r1 1 + (P0 0 2).x3 * r1 2) * X3 +
        C ((P0 0 0).x4 * r1 0 + (P0 0 1).x4 * r1 1 + (P0 0 2).x4 * r1 2) * X4 +
        C ((P0 0 0).y3 * r1 0 + (P0 0 1).y3 * r1 1 + (P0 0 2).y3 * r1 2) * Y3 +
        C ((P0 0 0).y4 * r1 0 + (P0 0 1).y4 * r1 1 + (P0 0 2).y4 * r1 2) * Y4 = 0 := by
      rw [hx3, hx4, hy3, hy4]; simp
    simp only [map_add, map_mul] at hsum
    linear_combination hsum
  · have hx3 := eval_y2 0 1 0 0 0
    have hx4 := eval_y2 0 0 1 0 0
    have hy3 := eval_y2 0 0 0 1 0
    have hy4 := eval_y2 0 0 0 0 1
    simp [Fin.sum_univ_three] at hx3 hx4 hy3 hy4
    simp [Fin.sum_univ_three, JMat, LinForm.toPoly, hP0_L0, hv50_L0]
    have hsum :
        C ((P0 0 0).x3 * r2 0 + (P0 0 1).x3 * r2 1 + (P0 0 2).x3 * r2 2 + v50.x3) * X3 +
        C ((P0 0 0).x4 * r2 0 + (P0 0 1).x4 * r2 1 + (P0 0 2).x4 * r2 2 + v50.x4) * X4 +
        C ((P0 0 0).y3 * r2 0 + (P0 0 1).y3 * r2 1 + (P0 0 2).y3 * r2 2 + v50.y3) * Y3 +
        C ((P0 0 0).y4 * r2 0 + (P0 0 1).y4 * r2 1 + (P0 0 2).y4 * r2 2 + v50.y4) * Y4 = 0 := by
      rw [hx3, hx4, hy3, hy4]; simp
    simp only [map_add, map_mul] at hsum
    linear_combination hsum
  · have hx3 := eval_y1 1 1 0 0 0
    have hx4 := eval_y1 1 0 1 0 0
    have hy3 := eval_y1 1 0 0 1 0
    have hy4 := eval_y1 1 0 0 0 1
    simp [Fin.sum_univ_three] at hx3 hx4 hy3 hy4
    simp [Fin.sum_univ_three, JMat, LinForm.toPoly, hP0_L0, hv50_L0]
    have hsum :
        C ((P0 1 0).x3 * r1 0 + (P0 1 1).x3 * r1 1 + (P0 1 2).x3 * r1 2 + v50.x3) * X3 +
        C ((P0 1 0).x4 * r1 0 + (P0 1 1).x4 * r1 1 + (P0 1 2).x4 * r1 2 + v50.x4) * X4 +
        C ((P0 1 0).y3 * r1 0 + (P0 1 1).y3 * r1 1 + (P0 1 2).y3 * r1 2 + v50.y3) * Y3 +
        C ((P0 1 0).y4 * r1 0 + (P0 1 1).y4 * r1 1 + (P0 1 2).y4 * r1 2 + v50.y4) * Y4 = 0 := by
      rw [hx3, hx4, hy3, hy4]; simp
    simp only [map_add, map_mul] at hsum
    linear_combination hsum
  · have hx3 := eval_y2 1 1 0 0 0
    have hx4 := eval_y2 1 0 1 0 0
    have hy3 := eval_y2 1 0 0 1 0
    have hy4 := eval_y2 1 0 0 0 1
    simp [Fin.sum_univ_three] at hx3 hx4 hy3 hy4
    simp [Fin.sum_univ_three, JMat, LinForm.toPoly, hP0_L0]
    have hsum :
        C ((P0 1 0).x3 * r2 0 + (P0 1 1).x3 * r2 1 + (P0 1 2).x3 * r2 2) * X3 +
        C ((P0 1 0).x4 * r2 0 + (P0 1 1).x4 * r2 1 + (P0 1 2).x4 * r2 2) * X4 +
        C ((P0 1 0).y3 * r2 0 + (P0 1 1).y3 * r2 1 + (P0 1 2).y3 * r2 2) * Y3 +
        C ((P0 1 0).y4 * r2 0 + (P0 1 1).y4 * r2 1 + (P0 1 2).y4 * r2 2) * Y4 = 0 := by
      rw [hx3, hx4, hy3, hy4]; simp
    simp only [map_add, map_mul] at hsum
    linear_combination hsum

lemma v50_ne_zero_of_R5 {vpp : Fin 3 → LinForm K} {v5 : LinForm K}
    (hR5 : ¬ ((∀ k : Fin 3, (partL0 (vpp k)).toPoly = 0) ∧ (partL0 v5).toPoly = 0))
    (hvpp0 : ∀ k : Fin 3, (partL0 (vpp k)).toPoly = 0) :
    (partL0 v5).toPoly ≠ 0 :=
  fun hv50 => hR5 ⟨hvpp0, hv50⟩

theorem case33_i_from_normal_form [IsDomain K]
    (P0 : Matrix (Fin 2) (Fin 3) (LinForm K))
    (P1 P2 : Matrix (Fin 2) (Fin 3) K)
    (R0 : Matrix (Fin 3) (Fin 2) (P6 K))
    (r1 r2 : Fin 3 → K)
    (v50 : LinForm K) (c1 c2 : K)
    (hP0_L0 : ∀ i j, (P0 i j).y1 = 0 ∧ (P0 i j).y2 = 0)
    (hv50_L0 : v50.y1 = 0 ∧ v50.y2 = 0)
    (hv : v50.toPoly ≠ 0)
    (hPR : P0.map LinForm.toPoly * R0 = (qPoly (K := K)) • JMat)
    (hAv : ∀ i : Fin 2,
      (∑ k : Fin 3, ((P0 i k).toPoly + C (P1 i k) * Y1 + C (P2 i k) * Y2) *
        (C (r1 k) * Y1 + C (r2 k) * Y2)) +
      (if i = 0 then Y2 else Y1) * (v50.toPoly + C c1 * Y1 + C c2 * Y2) = 0) :
    False := by
  have hPr := y1_y2_coeff_eq_neg_v50_J P0 P1 P2 r1 r2 v50 c1 c2 hP0_L0 hv50_L0 hAv
  exact case33_i_contradiction
    (P0.map LinForm.toPoly) R0
    (Matrix.of fun k j => if j = 0 then r1 k else r2 k)
    v50 hv hPR hPr

end

end GapB.Case33I