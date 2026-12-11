import Perm4.S3.R1

namespace GapB.R3

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section
variable {K : Type*} [Field K]

/-- A constant right-kernel direction that is already the final coordinate
    deletes one intermediate state from the factorization. -/
theorem drop_constant_kernel_column
    (A : Matrix (Fin 4) (Fin 5) (P6 K))
    (B : Matrix (Fin 5) (Fin 4) (P6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hAB : A * B = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4)
    (hA_last : ∀ i, A i (Fin.last 4) = 0) :
    ∃ A₄ : Matrix (Fin 4) (Fin 4) (P6 K),
      ∃ B₄ : Matrix (Fin 4) (Fin 4) (P6 K),
        A₄ * B₄ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 ∧
        (∀ i r, (A₄ i r).IsHomogeneous 1) ∧
        (∀ r j, (B₄ r j).IsHomogeneous 1) := by
  let A₄ := GapB.R1.firstFourCols A
  let B₄ := GapB.R1.firstFourRows B
  have hA4 : ∀ i, A i 4 = 0 := by
    intro i
    simpa [Fin.last] using hA_last i
  have hprod : A₄ * B₄ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (congrFun hAB i) j
    simpa [A₄, B₄, GapB.R1.firstFourCols, GapB.R1.firstFourRows,
      Matrix.mul_apply, Fin.sum_univ_castSucc, hA4] using h
  refine ⟨A₄, B₄, hprod, ?_, ?_⟩
  · intro i r
    exact hA1 i r.castSucc
  · intro r j
    exact hB1 r.castSucc j

end

end GapB.R3
