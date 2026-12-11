import Perm4.S3.R0
import Perm4.S3.R1
import Perm4.S3.R2
import Perm4.S3.R3
import Perm4.S3.KerSpan
import Perm4.S3.QIrred
import Perm4.S3.R4
import Perm4.S3.Case33
import Perm4.S3.Case33I


namespace Perm4.S3

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred GapB.R4 GapB.Case33 GapB.Case33I

noncomputable section
variable {K : Type*} [CommRing K]

/-- R0 matrix split: a linear matrix annihilating an affine vector also
    annihilates its constant and degree-one parts separately. -/
theorem prop4_5_R0_matrix_action_split {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (v₀ : AffinePolynomial.ScalarVec K n)
    (v₁ : AffinePolynomial.PolyVec K n)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hv₁ : ∀ j, (v₁ j).IsHomogeneous 1)
    (hAv : ∀ i, AffinePolynomial.matVec A (fun j => C (v₀ j) + v₁ j) i = 0) :
    (∀ i, AffinePolynomial.matVec A (AffinePolynomial.constVec v₀) i = 0) ∧
    (∀ i, AffinePolynomial.matVec A v₁ i = 0) :=
  AffinePolynomial.matrix_action_split A v₀ v₁ hA hv₁ hAv

/-- R0: extract the mixed and quadratic orthogonality equations, then choose
    nonzero homogeneous kernel vectors that remain orthogonal. -/
theorem prop4_5_R0_homogeneous_choice {n : ℕ}
    (rightKernel leftKernel : AffinePolynomial.PolyVec K n → Prop)
    (v₀ w₀ : AffinePolynomial.ScalarVec K n)
    (v₁ w₁ : AffinePolynomial.PolyVec K n)
    (hv₁ : ∀ i, (v₁ i).IsHomogeneous 1)
    (hw₁ : ∀ i, (w₁ i).IsHomogeneous 1)
    (hR₀ : rightKernel (AffinePolynomial.constVec v₀))
    (hR₁ : rightKernel v₁)
    (hL₀ : leftKernel (AffinePolynomial.constVec w₀))
    (hL₁ : leftKernel w₁)
    (hv : AffinePolynomial.constVec v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hw : AffinePolynomial.constVec w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hnotBothConstant : v₁ ≠ 0 ∨ w₁ ≠ 0)
    (hpair : AffinePolynomial.affinePair
      (AffinePolynomial.constVec v₀) v₁ (AffinePolynomial.constVec w₀) w₁ = 0) :
    ∃ v w : AffinePolynomial.PolyVec K n,
      rightKernel v ∧ leftKernel w ∧ v ≠ 0 ∧ w ≠ 0 ∧
      AffinePolynomial.pairLinear v w = 0 ∧
      ((v = v₁ ∧ w = w₁ ∧ v₁ ≠ 0 ∧ w₁ ≠ 0) ∨
       (v = v₁ ∧ w = AffinePolynomial.constVec w₀ ∧ v₁ ≠ 0 ∧ w₁ = 0) ∨
       (v = AffinePolynomial.constVec v₀ ∧ w = w₁ ∧ v₁ = 0 ∧ w₁ ≠ 0)) :=
  AffinePolynomial.R0_from_affine_pair rightKernel leftKernel v₀ w₀ v₁ w₁
    hv₁ hw₁ hR₀ hR₁ hL₀ hL₁ hv hw hnotBothConstant hpair
/-- R0 assembled: split both matrix-kernel equations and the orthogonality
    equation by degree, then choose the required homogeneous kernel pair. -/
theorem prop4_5_R0_affine_matrix_normalization {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (B : Matrix (Fin n) (Fin m) (P6 K))
    (v₀ w₀ : AffinePolynomial.ScalarVec K n)
    (v₁ w₁ : AffinePolynomial.PolyVec K n)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hB : ∀ i j, (B i j).IsHomogeneous 1)
    (hv₁ : ∀ i, (v₁ i).IsHomogeneous 1)
    (hw₁ : ∀ i, (w₁ i).IsHomogeneous 1)
    (hAv : ∀ i, AffinePolynomial.matVec A
      (fun j => C (v₀ j) + v₁ j) i = 0)
    (hwB : ∀ i, AffinePolynomial.matVec (Matrix.transpose B)
      (fun j => C (w₀ j) + w₁ j) i = 0)
    (hv : AffinePolynomial.constVec v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hw : AffinePolynomial.constVec w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hnotBothConstant : v₁ ≠ 0 ∨ w₁ ≠ 0)
    (hpair : AffinePolynomial.affinePair
      (AffinePolynomial.constVec v₀) v₁ (AffinePolynomial.constVec w₀) w₁ = 0) :
    ∃ v w : AffinePolynomial.PolyVec K n,
      (∀ i, AffinePolynomial.matVec A v i = 0) ∧
      (∀ i, AffinePolynomial.matVec (Matrix.transpose B) w i = 0) ∧
      v ≠ 0 ∧ w ≠ 0 ∧ AffinePolynomial.pairLinear v w = 0 ∧
      ((v = v₁ ∧ w = w₁ ∧ v₁ ≠ 0 ∧ w₁ ≠ 0) ∨
       (v = v₁ ∧ w = AffinePolynomial.constVec w₀ ∧ v₁ ≠ 0 ∧ w₁ = 0) ∨
       (v = AffinePolynomial.constVec v₀ ∧ w = w₁ ∧ v₁ = 0 ∧ w₁ ≠ 0)) :=
  AffinePolynomial.R0_affine_matrix_normalization A B v₀ w₀ v₁ w₁
    hA hB hv₁ hw₁ hAv hwB hv hw hnotBothConstant hpair

/-- R2: a shared nonzero polynomial factor in a degree-one kernel vector
    descends to a constant kernel, and its orthogonality descends as well. -/
theorem prop4_5_R2_common_factor [IsDomain K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) (P6 K))
    (ell : P6 K) (c : Fin n → K) (w : Fin n → P6 K)
    (hell : ell ≠ 0)
    (hAc : A *ᵥ (fun j => ell * C (c j)) = 0)
    (hpair : dotProduct (fun j => ell * C (c j)) w = 0) :
    A *ᵥ (fun j => C (c j)) = 0 ∧
      dotProduct (fun j => C (c j)) w = 0 := by
  exact ⟨GapB.R2.cancel_common_factor_matrix_kernel A ell c hell hAc,
    GapB.R2.cancel_common_factor_pairing ell c w hell hpair⟩

/-- Transpose/symmetry reduction for Case (3,3)(ii): from `P0 * R0 = q • JMat`
and `P0 * r12^C = (-v50) • JMat`, deduces `R0ᵀ * P0ᵀ = q • JMat` and
`((r12ᵀ).map C) * P0ᵀ = (-v50) • JMat`. -/
theorem case33_ii_transpose_identities
    (P0 : Matrix (Fin 2) (Fin 3) (P6 K))
    (R0 : Matrix (Fin 3) (Fin 2) (P6 K))
    (r12 : Matrix (Fin 3) (Fin 2) K)
    (v50 : LinForm K)
    (hPR : P0 * R0 = (qPoly (K := K)) • (JMat (K := K)))
    (hPr : P0 * r12.map (C : K → P6 K) = (-v50.toPoly) • (JMat (K := K))) :
    R0ᵀ * P0ᵀ = (qPoly (K := K)) • (JMat (K := K)) ∧
    (r12ᵀ).map (C : K → P6 K) * P0ᵀ = (-v50.toPoly) • (JMat (K := K)) := by
  have hJ : (JMat (K := K))ᵀ = JMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [JMat]
  constructor
  · have ht := congrArg (fun M => Mᵀ) hPR
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, hJ] using ht
  · have ht := congrArg (fun M => Mᵀ) hPr
    have hmap : (r12ᵀ).map (C : K → P6 K) = (r12.map (C : K → P6 K))ᵀ := by
      ext i j
      rfl
    simpa [Matrix.transpose_mul, Matrix.transpose_smul, hJ, hmap] using ht
/-- Step R4 (`d = 2`, `ε = 0` branch): closes the `a1 * a2 = 0` case via `R4_eps_zero_complete`. -/
theorem r4_eps_zero_branch [IsDomain K] {a1 a2 : K} (ha : a1 ≠ 0 ∨ a2 ≠ 0)
    (rho1 rho2 rho3 rho4 : LinForm K)
    (hM023 : (!![rho1.toPoly, rho3.toPoly, rho4.toPoly;
                 -C a1 * qPoly, (C a2 * Y2 - C a1 * Y1) * X4, (C a2 * Y2 - C a1 * Y1) * X3;
                 Y2, 0, 0] : Matrix (Fin 3) (Fin 3) (P6 K)).det = 0)
    (hM012 : (!![rho1.toPoly, rho2.toPoly, rho3.toPoly;
                 -C a1 * qPoly, C a2 * qPoly, (C a2 * Y2 - C a1 * Y1) * X4;
                 Y2, Y1, 0] : Matrix (Fin 3) (Fin 3) (P6 K)).det = 0) :
    ∃ k : K,
      rho1.toPoly = C k * Y2 ∧
      rho2.toPoly = C k * Y1 ∧
      rho3.toPoly = 0 ∧
      rho4.toPoly = 0 :=
  R4_eps_zero_complete ha rho1 rho2 rho3 rho4 hM023 hM012

/-- Proposition 4.5 (Gap B) contradiction wrapper for the `(3,3)` normal-form branch. -/
theorem prop4_5_case33_contradiction [IsDomain K]
    (P0' : Matrix (Fin 2) (Fin 2) (P6 K))
    (R0' : Matrix (Fin 2) (Fin 2) (LinForm K))
    (r12 : Matrix (Fin 2) (Fin 2) K)
    (v50 : LinForm K) (hv : v50.toPoly ≠ 0)
    (hPR : P0' * R0'.map LinForm.toPoly = (qPoly (K := K)) • (JMat (K := K)))
    (hPr : P0' * r12.map (C : K → P6 K) = (-v50.toPoly) • (JMat (K := K))) :
    False :=
  case33_iii_contradiction P0' R0' r12 v50 hv hPR hPr

end

end Perm4.S3
