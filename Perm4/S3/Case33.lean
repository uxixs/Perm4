import Perm4.S3.QIrred

namespace GapB.Case33

open Matrix MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K]

theorem case33_iii_contradiction [IsDomain K]
    (P0' : Matrix (Fin 2) (Fin 2) (P6 K))
    (R0' : Matrix (Fin 2) (Fin 2) (LinForm K))
    (r12 : Matrix (Fin 2) (Fin 2) K)
    (v50 : LinForm K) (hv : v50.toPoly ≠ 0)
    (hPR : P0' * R0'.map LinForm.toPoly = (qPoly (K := K)) • JMat)
    (hPr : P0' * r12.map (C : K → P6 K) = (-v50.toPoly) • JMat) :
    False := by
  have hdetP : P0'.det ≠ 0 := by
    intro h0
    have hdet := congr_arg Matrix.det hPR
    rw [Matrix.det_mul, h0, zero_mul] at hdet
    have hqJ : ((qPoly (K := K)) • (JMat (K := K))).det = -(qPoly (K := K)) ^ 2 := by
      simp [Matrix.det_fin_two, JMat]
      ring
    rw [hqJ] at hdet
    have hq2 : (qPoly (K := K)) ^ 2 = 0 := neg_eq_zero.mp hdet.symm
    exact qPoly_ne_zero (sq_eq_zero_iff.mp hq2)
  have hPZ : P0' * (v50.toPoly • R0'.map LinForm.toPoly + (qPoly (K := K)) • r12.map (C : K → P6 K)) = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hPR, hPr]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [JMat] <;> ring
  have hZ0 : v50.toPoly • R0'.map LinForm.toPoly + (qPoly (K := K)) • r12.map (C : K → P6 K) = 0 := by
    have h := congr_arg (P0'.adjugate * ·) hPZ
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_zero] at h
    apply Matrix.ext
    intro i j
    have hij := congr_fun (congr_fun h i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left hdetP
  have hR0 : R0'.map LinForm.toPoly = 0 := by
    apply Matrix.ext
    intro i j
    have hij := congr_fun (congr_fun hZ0 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
               smul_eq_mul, Matrix.zero_apply] at hij
    have hfac : v50.toPoly * (R0' i j).toPoly = C (-r12 i j) * qPoly := by
      rw [map_neg]
      linear_combination hij
    have hmul0 : v50.toPoly * (R0' i j).toPoly = 0 :=
      q_no_linear_factor_mul_eq_zero v50 (R0' i j) (-r12 i j) hfac
    exact (mul_eq_zero.mp hmul0).resolve_left hv
  rw [hR0, Matrix.mul_zero] at hPR
  have hq0 : qPoly (K := K) = 0 := by
    have h01 := congr_fun (congr_fun hPR 0) 1
    simpa [JMat] using h01.symm
  exact qPoly_ne_zero hq0

lemma mul_eq_submatrix_mul_of_col2_zero {R : Type*} [CommRing R]
    (P0 : Matrix (Fin 2) (Fin 3) R) (M : Matrix (Fin 3) (Fin 2) R)
    (hcol : ∀ i : Fin 2, P0 i 2 = 0) :
    P0 * M = P0.submatrix id Fin.castSucc * M.submatrix Fin.castSucc id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix, Fin.sum_univ_three, Fin.sum_univ_two, hcol]

theorem case33_iii_contradiction_2x3 [IsDomain K]
    (P0 : Matrix (Fin 2) (Fin 3) (P6 K))
    (R0 : Matrix (Fin 3) (Fin 2) (LinForm K))
    (r12 : Matrix (Fin 3) (Fin 2) K)
    (v50 : LinForm K) (hv : v50.toPoly ≠ 0)
    (hcol : ∀ i : Fin 2, P0 i 2 = 0)
    (hPR : P0 * R0.map LinForm.toPoly = (qPoly (K := K)) • JMat)
    (hPr : P0 * r12.map (C : K → P6 K) = (-v50.toPoly) • JMat) :
    False := by
  have hPR' : P0.submatrix id Fin.castSucc *
      (R0.submatrix Fin.castSucc id).map LinForm.toPoly = (qPoly (K := K)) • JMat := by
    calc P0.submatrix id Fin.castSucc * (R0.submatrix Fin.castSucc id).map LinForm.toPoly
        = P0.submatrix id Fin.castSucc * (R0.map LinForm.toPoly).submatrix Fin.castSucc id := rfl
      _ = P0 * R0.map LinForm.toPoly := (mul_eq_submatrix_mul_of_col2_zero P0 (R0.map LinForm.toPoly) hcol).symm
      _ = (qPoly (K := K)) • JMat := hPR
  have hPr' : P0.submatrix id Fin.castSucc *
      (r12.submatrix Fin.castSucc id).map (C : K → P6 K) = (-v50.toPoly) • JMat := by
    calc P0.submatrix id Fin.castSucc * (r12.submatrix Fin.castSucc id).map (C : K → P6 K)
        = P0.submatrix id Fin.castSucc * (r12.map (C : K → P6 K)).submatrix Fin.castSucc id := rfl
      _ = P0 * r12.map (C : K → P6 K) := (mul_eq_submatrix_mul_of_col2_zero P0 (r12.map (C : K → P6 K)) hcol).symm
      _ = (-v50.toPoly) • JMat := hPr
  exact case33_iii_contradiction
    (P0.submatrix id Fin.castSucc)
    (R0.submatrix Fin.castSucc id)
    (r12.submatrix Fin.castSucc id)
    v50 hv hPR' hPr'

end

end GapB.Case33