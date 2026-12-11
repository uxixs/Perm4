import Perm4.S3.QIrred

namespace GapB.R2

open Matrix MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K] [IsDomain K] {m n : ℕ}

/-- A nonzero common polynomial factor can be cancelled from a homogeneous
    kernel equation, so a vector of the form `ℓ • c` yields the constant
    kernel vector `c`. -/
theorem cancel_common_factor_matrix_kernel
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (ell : P6 K) (c : Fin n → K)
    (hell : ell ≠ 0)
    (hAc : A *ᵥ (fun j => ell * C (c j)) = 0) :
    A *ᵥ (fun j => C (c j)) = 0 := by
  funext i
  have hrow := congrFun hAc i
  have hfactor :
      (A *ᵥ (fun j => ell * C (c j))) i =
        ell * (A *ᵥ (fun j => C (c j))) i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfactor] at hrow
  exact (mul_eq_zero.mp hrow).resolve_left hell

/-- Orthogonality to a vector with a nonzero common factor descends to its
    constant coefficient vector. -/
theorem cancel_common_factor_pairing
    (ell : P6 K) (c : Fin n → K) (w : Fin n → P6 K)
    (hell : ell ≠ 0)
    (hpair : dotProduct (fun j => ell * C (c j)) w = 0) :
    dotProduct (fun j => C (c j)) w = 0 := by
  have hfactor :
      dotProduct (fun j => ell * C (c j)) w =
        ell * dotProduct (fun j => C (c j)) w := by
    simp only [dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfactor] at hpair
  exact (mul_eq_zero.mp hpair).resolve_left hell

end

end GapB.R2
