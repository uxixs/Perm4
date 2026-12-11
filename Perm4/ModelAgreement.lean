import Mathlib
import Perm4.S3.KerSpan
import Perm4.S3.QIrred

namespace Perm4.ModelAgreement

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

abbrev PairPoly := MvPolynomial (Fin 8) ℂ

def pairX (i : Fin 4) : PairPoly :=
  MvPolynomial.X ⟨i.val, by omega⟩

def pairY (i : Fin 4) : PairPoly :=
  MvPolynomial.X ⟨4 + i.val, by omega⟩

def cofactorTensorEntry (i l : Fin 4) : PairPoly :=
  ∑ j : Fin 4, ∑ k : Fin 4,
    if i ≠ l ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ j ≠ k then
      pairX j * pairY k
    else 0

def cofactorTensor4 : Matrix (Fin 4) (Fin 4) PairPoly :=
  fun i l => cofactorTensorEntry i l

def F8 : PairPoly :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    if i.val < j.val then
      (pairX i ^ 2 * pairY j ^ 2 + pairX j ^ 2 * pairY i ^ 2) *
        ∏ k ∈ (Finset.univ : Finset (Fin 4)).filter
          (fun k => k ≠ i ∧ k ≠ j), pairX k * pairY k
    else 0

theorem cofactorTensor4_diagonal (i : Fin 4) : cofactorTensor4 i i = 0 := by
  simp [cofactorTensor4, cofactorTensorEntry]

theorem cofactorTensor4_det_eq_neg_four_F8 :
    cofactorTensor4.det = -4 * F8 := by
  classical
  rw [Matrix.det_succ_row_zero]
  simp [cofactorTensor4, cofactorTensorEntry, F8,
    Matrix.det_fin_three, Fin.sum_univ_four, Fin.prod_univ_four,
    Finset.prod_filter, Fin.succAbove]
  ring

def restrictSVar (i : Fin 8) : GapB.QIrred.P6 ℂ :=
  match i.val with
  | 2 => GapB.QIrred.X3
  | 3 => GapB.QIrred.X4
  | 4 => GapB.QIrred.Y1
  | 5 => GapB.QIrred.Y2
  | 6 => GapB.QIrred.Y3
  | 7 => GapB.QIrred.Y4
  | _ => 0

def restrictS : PairPoly →+* GapB.QIrred.P6 ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C restrictSVar

theorem cofactorTensor4_restrict_x1_x2_zero :
    cofactorTensor4.map restrictS =
      GapB.KerSpan.TMat
        (GapB.QIrred.X3 (K := ℂ)) GapB.QIrred.X4
        GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cofactorTensor4, cofactorTensorEntry, restrictS, restrictSVar, pairX, pairY,
      GapB.KerSpan.TMat, GapB.KerSpan.qExpr, Fin.sum_univ_four] <;> ring

end

end Perm4.ModelAgreement