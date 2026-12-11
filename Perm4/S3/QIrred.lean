import Mathlib

open MvPolynomial

namespace GapB.QIrred

noncomputable section
section PolyBasics
variable {K : Type*} [CommRing K]

abbrev P6 (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

def X3 : P6 K := MvPolynomial.X 0
def X4 : P6 K := MvPolynomial.X 1
def Y1 : P6 K := MvPolynomial.X 2
def Y2 : P6 K := MvPolynomial.X 3
def Y3 : P6 K := MvPolynomial.X 4
def Y4 : P6 K := MvPolynomial.X 5

def qPoly : P6 K := X3 * Y4 + X4 * Y3

structure LinForm (K : Type*) where
  x3 : K
  x4 : K
  y1 : K
  y2 : K
  y3 : K
  y4 : K

def LinForm.toPoly (L : LinForm K) : P6 K :=
  MvPolynomial.C L.x3 * X3 + MvPolynomial.C L.x4 * X4 +
  MvPolynomial.C L.y1 * Y1 + MvPolynomial.C L.y2 * Y2 +
  MvPolynomial.C L.y3 * Y3 + MvPolynomial.C L.y4 * Y4

lemma eval_linForm (L : LinForm K) (v : Fin 6 → K) :
    MvPolynomial.eval v L.toPoly =
      L.x3 * v 0 + L.x4 * v 1 + L.y1 * v 2 + L.y2 * v 3 + L.y3 * v 4 + L.y4 * v 5 := by
  simp [LinForm.toPoly, X3, X4, Y1, Y2, Y3, Y4]

lemma eval_linForm_vec6 (L : LinForm K) (a b d e f g : K) :
    MvPolynomial.eval ![a, b, d, e, f, g] L.toPoly =
      L.x3 * a + L.x4 * b + L.y1 * d + L.y2 * e + L.y3 * f + L.y4 * g := by
  rw [eval_linForm]
  rfl

lemma eval_q_vec6 (a b d e f g : K) :
    MvPolynomial.eval ![a, b, d, e, f, g] (qPoly (K := K)) = a * g + b * f := by
  simp [qPoly, X3, X4, Y3, Y4]

lemma qPoly_ne_zero [Nontrivial K] : (qPoly (K := K)) ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![1, 0, 0, 0, 0, 1]) h
  rw [eval_q_vec6, map_zero] at h1
  simp at h1

lemma X3_ne_zero [Nontrivial K] : (X3 (K := K)) ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) h
  simp [X3] at h1

lemma X4_ne_zero [Nontrivial K] : (X4 (K := K)) ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0]) h
  simp [X4] at h1

lemma Y1_ne_zero [Nontrivial K] : (Y1 (K := K)) ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) h
  simp [Y1] at h1

lemma Y2_ne_zero [Nontrivial K] : (Y2 (K := K)) ≠ 0 := by
  intro h
  have h1 := congr_arg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) h
  simp [Y2] at h1

theorem q_no_linear_factor [IsDomain K] (L1 L2 : LinForm K) (c : K)
    (h : L1.toPoly * L2.toPoly = MvPolynomial.C c * qPoly) : c = 0 := by
  have ev : ∀ a b d e f g : K,
      (L1.x3 * a + L1.x4 * b + L1.y1 * d + L1.y2 * e + L1.y3 * f + L1.y4 * g) *
      (L2.x3 * a + L2.x4 * b + L2.y1 * d + L2.y2 * e + L2.y3 * f + L2.y4 * g) =
        c * (a * g + b * f) := by
    intro a b d e f g
    have h' := congr_arg (MvPolynomial.eval ![a, b, d, e, f, g]) h
    simpa [map_mul, eval_linForm_vec6, eval_q_vec6, MvPolynomial.eval_C] using h'
  have h100000 : L1.x3 * L2.x3 = 0 := by simpa using ev 1 0 0 0 0 0
  have h010000 : L1.x4 * L2.x4 = 0 := by simpa using ev 0 1 0 0 0 0
  have h000010 : L1.y3 * L2.y3 = 0 := by simpa using ev 0 0 0 0 1 0
  have h000001 : L1.y4 * L2.y4 = 0 := by simpa using ev 0 0 0 0 0 1
  have h100001 : (L1.x3 + L1.y4) * (L2.x3 + L2.y4) = c := by simpa using ev 1 0 0 0 0 1
  have h010010 : (L1.x4 + L1.y3) * (L2.x4 + L2.y3) = c := by simpa using ev 0 1 0 0 1 0
  have h110000 : (L1.x3 + L1.x4) * (L2.x3 + L2.x4) = 0 := by simpa using ev 1 1 0 0 0 0
  have h100010 : (L1.x3 + L1.y3) * (L2.x3 + L2.y3) = 0 := by simpa using ev 1 0 0 0 1 0
  rcases mul_eq_zero.mp h100000 with ha | hb
  · have hc  : L1.y4 * L2.x3 = c := by
      linear_combination h100001 - h000001 - ha * (L2.x3 + L2.y4)
    have h12 : L1.x4 * L2.x3 = 0 := by
      linear_combination h110000 - h010000 - ha * (L2.x3 + L2.x4)
    have h15 : L1.y3 * L2.x3 = 0 := by
      linear_combination h100010 - h000010 - ha * (L2.x3 + L2.y3)
    by_cases hb0 : L2.x3 = 0
    · rw [hb0, mul_zero] at hc
      exact hc.symm
    · have ha4 : L1.x4 = 0 := (mul_eq_zero.mp h12).resolve_right hb0
      have ha3 : L1.y3 = 0 := (mul_eq_zero.mp h15).resolve_right hb0
      rw [ha4, ha3, zero_add, zero_mul] at h010010
      exact h010010.symm
  · have hc  : L1.x3 * L2.y4 = c := by
      linear_combination h100001 - h000001 - (L1.x3 + L1.y4) * hb
    have h12 : L1.x3 * L2.x4 = 0 := by
      linear_combination h110000 - h010000 - (L1.x3 + L1.x4) * hb
    have h15 : L1.x3 * L2.y3 = 0 := by
      linear_combination h100010 - h000010 - (L1.x3 + L1.y3) * hb
    by_cases ha0 : L1.x3 = 0
    · rw [ha0, zero_mul] at hc
      exact hc.symm
    · have hb4 : L2.x4 = 0 := (mul_eq_zero.mp h12).resolve_left ha0
      have hb3 : L2.y3 = 0 := (mul_eq_zero.mp h15).resolve_left ha0
      rw [hb4, hb3, zero_add, mul_zero] at h010010
      exact h010010.symm

theorem q_no_linear_factor_mul_eq_zero [IsDomain K] (L1 L2 : LinForm K) (c : K)
    (h : L1.toPoly * L2.toPoly = MvPolynomial.C c * qPoly) : L1.toPoly * L2.toPoly = 0 := by
  have hc := q_no_linear_factor L1 L2 c h
  rw [h, hc, map_zero, zero_mul]

lemma X3_mul_eq_X4_mul (L3 L4 : LinForm K)
    (h : X3 * L3.toPoly = X4 * L4.toPoly) :
    ∃ c : K, L3.toPoly = MvPolynomial.C c * X4 ∧ L4.toPoly = MvPolynomial.C c * X3 := by
  have ev : ∀ a b d e f g : K,
      a * (L3.x3 * a + L3.x4 * b + L3.y1 * d + L3.y2 * e + L3.y3 * f + L3.y4 * g) =
      b * (L4.x3 * a + L4.x4 * b + L4.y1 * d + L4.y2 * e + L4.y3 * f + L4.y4 * g) := by
    intro a b d e f g
    have h' := congr_arg (MvPolynomial.eval ![a, b, d, e, f, g]) h
    simpa [map_mul, eval_linForm_vec6, X3, X4] using h'
  have h3x3 : L3.x3 = 0 := by simpa using ev 1 0 0 0 0 0
  have h4x4 : L4.x4 = 0 := by simpa using (ev 0 1 0 0 0 0).symm
  have h3y1 : L3.y1 = 0 := by have h' := ev 1 0 1 0 0 0; linear_combination h' - h3x3
  have h3y2 : L3.y2 = 0 := by have h' := ev 1 0 0 1 0 0; linear_combination h' - h3x3
  have h3y3 : L3.y3 = 0 := by have h' := ev 1 0 0 0 1 0; linear_combination h' - h3x3
  have h3y4 : L3.y4 = 0 := by have h' := ev 1 0 0 0 0 1; linear_combination h' - h3x3
  have h4y1 : L4.y1 = 0 := by have h' := ev 0 1 1 0 0 0; linear_combination -h' - h4x4
  have h4y2 : L4.y2 = 0 := by have h' := ev 0 1 0 1 0 0; linear_combination -h' - h4x4
  have h4y3 : L4.y3 = 0 := by have h' := ev 0 1 0 0 1 0; linear_combination -h' - h4x4
  have h4y4 : L4.y4 = 0 := by have h' := ev 0 1 0 0 0 1; linear_combination -h' - h4x4
  have hceq : L3.x4 = L4.x3 := by
    have h' := ev 1 1 0 0 0 0
    linear_combination h' - h3x3 + h4x4
  refine ⟨L3.x4, ?_, ?_⟩
  · simp [LinForm.toPoly, h3x3, h3y1, h3y2, h3y3, h3y4]
  · simp [LinForm.toPoly, h4x4, h4y1, h4y2, h4y3, h4y4, hceq]

lemma Y2_mul_eq_Y1_mul (L1 L2 : LinForm K)
    (h : Y2 * L2.toPoly = Y1 * L1.toPoly) :
    ∃ k : K, L1.toPoly = MvPolynomial.C k * Y2 ∧ L2.toPoly = MvPolynomial.C k * Y1 := by
  have ev : ∀ a b d e f g : K,
      e * (L2.x3 * a + L2.x4 * b + L2.y1 * d + L2.y2 * e + L2.y3 * f + L2.y4 * g) =
      d * (L1.x3 * a + L1.x4 * b + L1.y1 * d + L1.y2 * e + L1.y3 * f + L1.y4 * g) := by
    intro a b d e f g
    have h' := congr_arg (MvPolynomial.eval ![a, b, d, e, f, g]) h
    simpa [map_mul, eval_linForm_vec6, Y1, Y2] using h'
  have h2y2 : L2.y2 = 0 := by simpa using ev 0 0 0 1 0 0
  have h1y1 : L1.y1 = 0 := by simpa using (ev 0 0 1 0 0 0).symm
  have h2x3 : L2.x3 = 0 := by have h' := ev 1 0 0 1 0 0; linear_combination h' - h2y2
  have h2x4 : L2.x4 = 0 := by have h' := ev 0 1 0 1 0 0; linear_combination h' - h2y2
  have h2y3 : L2.y3 = 0 := by have h' := ev 0 0 0 1 1 0; linear_combination h' - h2y2
  have h2y4 : L2.y4 = 0 := by have h' := ev 0 0 0 1 0 1; linear_combination h' - h2y2
  have h1x3 : L1.x3 = 0 := by have h' := ev 1 0 1 0 0 0; linear_combination -h' - h1y1
  have h1x4 : L1.x4 = 0 := by have h' := ev 0 1 1 0 0 0; linear_combination -h' - h1y1
  have h1y3 : L1.y3 = 0 := by have h' := ev 0 0 1 0 1 0; linear_combination -h' - h1y1
  have h1y4 : L1.y4 = 0 := by have h' := ev 0 0 1 0 0 1; linear_combination -h' - h1y1
  have hkeq : L1.y2 = L2.y1 := by
    have h' := ev 0 0 1 1 0 0
    linear_combination -h' + h2y2 - h1y1
  refine ⟨L1.y2, ?_, ?_⟩
  · simp [LinForm.toPoly, h1x3, h1x4, h1y1, h1y3, h1y4]
  · simp [LinForm.toPoly, h2x3, h2x4, h2y2, h2y3, h2y4, hkeq]

def JMat : Matrix (Fin 2) (Fin 2) (P6 K) :=
  !![0, 1; 1, 0]

end PolyBasics
end

end GapB.QIrred
