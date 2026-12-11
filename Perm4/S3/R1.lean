import Perm4.S3.KerSpan
import Perm4.S3.QIrred

namespace GapB.R1

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section
variable {K : Type*} [Field K]

def firstFourCols (A : Matrix (Fin 4) (Fin 5) (P6 K)) : Matrix (Fin 4) (Fin 4) (P6 K) :=
  fun i j => A i j.castSucc

def firstFourRows (B : Matrix (Fin 5) (Fin 4) (P6 K)) : Matrix (Fin 4) (Fin 4) (P6 K) :=
  fun i j => B i.castSucc j

def firstThreeCols (A : Matrix (Fin 4) (Fin 5) (P6 K)) : Matrix (Fin 4) (Fin 3) (P6 K) :=
  fun i j => A i (Fin.castSucc (Fin.castSucc j))

def firstThreeRows (B : Matrix (Fin 5) (Fin 4) (P6 K)) : Matrix (Fin 3) (Fin 4) (P6 K) :=
  fun i j => B (Fin.castSucc (Fin.castSucc i)) j

def firstThreeVec (w : Fin 5 → P6 K) : Fin 3 → P6 K :=
  fun i => w (Fin.castSucc (Fin.castSucc i))

/-- If the last column of A vanishes, a width-five product factors through its first four
    intermediate coordinates. A left-kernel vector whose last coordinate is zero restricts too. -/
theorem extract_width4_after_last_col_zero
    (A : Matrix (Fin 4) (Fin 5) (P6 K))
    (B : Matrix (Fin 5) (Fin 4) (P6 K))
    (w : Fin 5 → P6 K)
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hw1 : ∀ r, (w r).IsHomogeneous 1)
    (hw_ne : w ≠ 0)
    (hAB : A * B = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4)
    (hA_last : ∀ i, A i (Fin.last 4) = 0)
    (hw_last : w (Fin.last 4) = 0)
    (hwB : w ᵥ* B = 0) :
    ∃ A₄ B₄ w₄,
      A₄ * B₄ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 ∧
      (∀ i r, (A₄ i r).IsHomogeneous 1) ∧
      (∀ r j, (B₄ r j).IsHomogeneous 1) ∧
      (∀ r, (w₄ r).IsHomogeneous 1) ∧ w₄ ≠ 0 ∧ w₄ ᵥ* B₄ = 0 := by
  let A₄ := firstFourCols A
  let B₄ := firstFourRows B
  let w₄ : Fin 4 → P6 K := fun i => w i.castSucc
  have hA4 : ∀ i, A i 4 = 0 := by
    intro i
    simpa [Fin.last] using hA_last i
  have hAB₄ : A₄ * B₄ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (congrFun hAB i) j
    simpa [A₄, B₄, firstFourCols, firstFourRows, Matrix.mul_apply,
      Fin.sum_univ_castSucc, hA4] using h
  have hw₄_ne : w₄ ≠ 0 := by
    intro hzero
    apply hw_ne
    funext r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · exact hw_last
    · simpa [w₄] using congrFun hzero i
  have hw₄B₄ : w₄ ᵥ* B₄ = 0 := by
    funext j
    have hj := congrFun hwB j
    have hw4 : w 4 = 0 := by simpa using hw_last
    simpa [w₄, B₄, firstFourRows, Matrix.vecMul, dotProduct,
      Fin.sum_univ_castSucc, hw4] using hj
  refine ⟨A₄, B₄, w₄, hAB₄, ?_, ?_, ?_, hw₄_ne, hw₄B₄⟩
  · intro i r; exact hA1 i r.castSucc
  · intro r j; exact hB1 r.castSucc j
  · intro r; exact hw1 r.castSucc

/-- If column five of A and row four of B vanish, the product factors through the first
    three coordinates; this is the normalized both-constant-kernel reduction in R1. -/
theorem extract_width3_after_two_zero_coordinates
    (A : Matrix (Fin 4) (Fin 5) (P6 K))
    (B : Matrix (Fin 5) (Fin 4) (P6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r j, (B r j).IsHomogeneous 1)
    (hAB : A * B = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4)
    (hA_last : ∀ i, A i (Fin.last 4) = 0)
    (hB_fourth : ∀ j, B (Fin.castSucc (Fin.last 3)) j = 0) :
    ∃ (A₃ : Matrix (Fin 4) (Fin 3) (P6 K))
      (B₃ : Matrix (Fin 3) (Fin 4) (P6 K)),
      A₃ * B₃ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 ∧
      (∀ i r, (A₃ i r).IsHomogeneous 1) ∧
      (∀ r j, (B₃ r j).IsHomogeneous 1) := by
  let A₃ := firstThreeCols A
  let B₃ := firstThreeRows B
  have hA4 : ∀ i, A i 4 = 0 := by
    intro i
    simpa [Fin.last] using hA_last i
  have hB3 : ∀ j, B 3 j = 0 := by
    intro j
    simpa [Fin.castSucc, Fin.last] using hB_fourth j
  have hAB₃ : A₃ * B₃ = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4 := by
    apply Matrix.ext
    intro i j
    have h := congrFun (congrFun hAB i) j
    simpa [A₃, B₃, firstThreeCols, firstThreeRows, Matrix.mul_apply,
      Fin.sum_univ_castSucc, hA4, hB3] using h
  refine ⟨A₃, B₃, hAB₃, ?_, ?_⟩
  · intro i r; exact hA1 i (Fin.castSucc (Fin.castSucc r))
  · intro r j; exact hB1 (Fin.castSucc (Fin.castSucc r)) j

end

end GapB.R1
