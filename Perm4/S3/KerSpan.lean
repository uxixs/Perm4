import Mathlib

namespace GapB.KerSpan

open Matrix

section RingLevel
variable {R : Type*} [CommRing R]

def qExpr (x3 x4 y3 y4 : R) : R := x3 * y4 + x4 * y3

def TMat (x3 x4 y1 y2 y3 y4 : R) : Matrix (Fin 4) (Fin 4) R :=
  let q := qExpr x3 x4 y3 y4
  !![0,       q,       y2 * x4, y2 * x3;
     q,       0,       y1 * x4, y1 * x3;
     y2 * x4, y1 * x4, 0,       0;
     y2 * x3, y1 * x3, 0,       0]

def kappaHomog (x3 x4 : R) : Fin 4 → R :=
  ![0, 0, x3, -x4]

lemma TMat_mulVec_kappaHomog (x3 x4 y1 y2 y3 y4 : R) :
    TMat x3 x4 y1 y2 y3 y4 *ᵥ kappaHomog x3 x4 = 0 := by
  ext i
  fin_cases i <;>
    simp [TMat, kappaHomog, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma smul_x3_eq_smul_u2_kappaHomog {x3 x4 : R} {u : Fin 4 → R}
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (h34 : x4 * u 2 + x3 * u 3 = 0) :
    x3 • u = u 2 • kappaHomog x3 x4 := by
  ext i
  fin_cases i
  · simp [hu0, kappaHomog]
  · simp [hu1, kappaHomog]
  · simp [kappaHomog, smul_eq_mul]; ring
  · change x3 * u 3 = u 2 * (-x4)
    linear_combination h34

lemma smul_x4_eq_smul_neg_u3_kappaHomog {x3 x4 : R} {u : Fin 4 → R}
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (h34 : x4 * u 2 + x3 * u 3 = 0) :
    x4 • u = (-u 3) • kappaHomog x3 x4 := by
  ext i
  fin_cases i
  · simp [hu0, kappaHomog]
  · simp [hu1, kappaHomog]
  · change x4 * u 2 = (-u 3) * x3
    linear_combination h34
  · simp [kappaHomog, smul_eq_mul]; ring

lemma ker_T_coords [IsDomain R] {x3 x4 y1 y2 y3 y4 : R}
    (h2 : (2 : R) ≠ 0) (hx : x3 ≠ 0 ∨ x4 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hq : qExpr x3 x4 y3 y4 ≠ 0)
    (u : Fin 4 → R) (hTu : TMat x3 x4 y1 y2 y3 y4 *ᵥ u = 0) :
    u 0 = 0 ∧ u 1 = 0 ∧ x4 * u 2 + x3 * u 3 = 0 := by
  set q := qExpr x3 x4 y3 y4
  have r0 : q * u 1 + y2 * x4 * u 2 + y2 * x3 * u 3 = 0 := by
    have := congr_fun hTu 0
    simpa [TMat, q, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
  have r1 : q * u 0 + y1 * x4 * u 2 + y1 * x3 * u 3 = 0 := by
    have := congr_fun hTu 1
    simpa [TMat, q, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
  have hyu : y2 * u 0 + y1 * u 1 = 0 := by
    rcases hx with hx3 | hx4
    · have r3 : y2 * x3 * u 0 + y1 * x3 * u 1 = 0 := by
        have := congr_fun hTu 3
        simpa [TMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have : x3 * (y2 * u 0 + y1 * u 1) = 0 := by linear_combination r3
      exact (mul_eq_zero.mp this).resolve_left hx3
    · have r2 : y2 * x4 * u 0 + y1 * x4 * u 1 = 0 := by
        have := congr_fun hTu 2
        simpa [TMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
      have : x4 * (y2 * u 0 + y1 * u 1) = 0 := by linear_combination r2
      exact (mul_eq_zero.mp this).resolve_left hx4
  have hcomb : 2 * y1 * y2 * (x4 * u 2 + x3 * u 3) = 0 := by
    linear_combination y1 * r0 + y2 * r1 - q * hyu
  have h2y1y2 : (2 : R) * y1 * y2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hy1) hy2
  have h34 : x4 * u 2 + x3 * u 3 = 0 := (mul_eq_zero.mp hcomb).resolve_left h2y1y2
  have hu1 : u 1 = 0 := by
    have : q * u 1 = 0 := by linear_combination r0 - y2 * h34
    exact (mul_eq_zero.mp this).resolve_left hq
  have hu0 : u 0 = 0 := by
    have : q * u 0 = 0 := by linear_combination r1 - y1 * h34
    exact (mul_eq_zero.mp this).resolve_left hq
  exact ⟨hu0, hu1, h34⟩

end RingLevel

section FieldLevel
variable {K : Type*} [Field K]

lemma mem_span_kappaHomog_of_coords {x3 x4 : K} (hx : x3 ≠ 0 ∨ x4 ≠ 0)
    {u : Fin 4 → K}
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (h34 : x4 * u 2 + x3 * u 3 = 0) :
    u ∈ Submodule.span K ({kappaHomog x3 x4} : Set (Fin 4 → K)) := by
  rw [Submodule.mem_span_singleton]
  rcases hx with hx3 | hx4
  · refine ⟨x3⁻¹ * u 2, ?_⟩
    have h := smul_x3_eq_smul_u2_kappaHomog hu0 hu1 h34
    have h' := congr_arg (fun v => x3⁻¹ • v) h
    simpa [smul_smul, inv_mul_cancel₀ hx3] using h'.symm
  · refine ⟨x4⁻¹ * (-u 3), ?_⟩
    have h := smul_x4_eq_smul_neg_u3_kappaHomog hu0 hu1 h34
    have h' := congr_arg (fun v => x4⁻¹ • v) h
    simpa [smul_smul, inv_mul_cancel₀ hx4] using h'.symm

theorem ker_TMat_eq_span_kappaHomog {x3 x4 y1 y2 y3 y4 : K}
    (h2 : (2 : K) ≠ 0) (hx : x3 ≠ 0 ∨ x4 ≠ 0) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hq : qExpr x3 x4 y3 y4 ≠ 0) :
    LinearMap.ker (TMat x3 x4 y1 y2 y3 y4).mulVecLin =
      Submodule.span K ({kappaHomog x3 x4} : Set (Fin 4 → K)) := by
  apply le_antisymm
  · intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    obtain ⟨hu0, hu1, h34⟩ := ker_T_coords h2 hx hy1 hy2 hq u hu
    exact mem_span_kappaHomog_of_coords hx hu0 hu1 h34
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact TMat_mulVec_kappaHomog x3 x4 y1 y2 y3 y4

end FieldLevel

end GapB.KerSpan
