import Perm4.S3.QIrred

namespace GapB.R4

open Matrix MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K]

theorem R4_eps_zero_complete [IsDomain K] {a1 a2 : K} (ha : a1 ≠ 0 ∨ a2 ≠ 0)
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
      rho4.toPoly = 0 := by
  set s : P6 K := C a2 * Y2 - C a1 * Y1
  have hs_ne : s ≠ 0 := by
    intro hs0
    rcases ha with ha1 | ha2
    · have h := congr_arg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) hs0
      simp [s, Y1, Y2] at h
      exact ha1 h
    · have h := congr_arg (MvPolynomial.eval ![0, 0, 0, 1, 0, 0]) hs0
      simp [s, Y1, Y2] at h
      exact ha2 h
  have h34_fac : Y2 * s * (X3 * rho3.toPoly - X4 * rho4.toPoly) = 0 := by
    simp [Matrix.det_fin_three] at hM023
    linear_combination hM023
  have h34_eq : X3 * rho3.toPoly = X4 * rho4.toPoly := by
    have hsub := (mul_eq_zero.mp h34_fac).resolve_left (mul_ne_zero Y2_ne_zero hs_ne)
    exact sub_eq_zero.mp hsub
  obtain ⟨c, hr3, hr4⟩ := X3_mul_eq_X4_mul rho3 rho4 h34_eq
  have h012_fac :
      X4 * (s * (Y2 * rho2.toPoly - Y1 * rho1.toPoly) -
            C c * qPoly * (C a2 * Y2 + C a1 * Y1)) = 0 := by
    simp [Matrix.det_fin_three] at hM012
    rw [hr3] at hM012
    linear_combination hM012
  have h012_eq :
      s * (Y2 * rho2.toPoly - Y1 * rho1.toPoly) = C c * qPoly * (C a2 * Y2 + C a1 * Y1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h012_fac).resolve_left X4_ne_zero)
  have hc_a2 : c * a2 = 0 := by
    have ev : ∀ u v : K,
        a2 * (rho2.x3 * u + rho2.y2 + rho2.y4 * v) = c * (u * v) * a2 := by
      intro u v
      have h' := congr_arg (MvPolynomial.eval ![u, 0, 0, 1, 0, v]) h012_eq
      simpa [s, map_mul, map_sub, map_add, eval_linForm_vec6, eval_q_vec6, Y1, Y2] using h'
    linear_combination -(ev 1 1) + (ev 1 0) + (ev 0 1) - (ev 0 0)
  have hc_a1 : c * a1 = 0 := by
    have ev : ∀ u v : K,
        (-a1) * (-(rho1.x3 * u + rho1.y1 + rho1.y4 * v)) = c * (u * v) * a1 := by
      intro u v
      have h' := congr_arg (MvPolynomial.eval ![u, 0, 1, 0, 0, v]) h012_eq
      simpa [s, map_mul, map_sub, map_add, eval_linForm_vec6, eval_q_vec6, Y1, Y2] using h'
    linear_combination -(ev 1 1) + (ev 1 0) + (ev 0 1) - (ev 0 0)
  have hc0 : c = 0 := by
    rcases ha with ha1 | ha2
    · exact (mul_eq_zero.mp hc_a1).resolve_right ha1
    · exact (mul_eq_zero.mp hc_a2).resolve_right ha2
  rw [hc0, map_zero, zero_mul] at hr3 hr4
  rw [hc0, map_zero, zero_mul, zero_mul] at h012_eq
  have h12_eq : Y2 * rho2.toPoly = Y1 * rho1.toPoly :=
    sub_eq_zero.mp ((mul_eq_zero.mp h012_eq).resolve_left hs_ne)
  obtain ⟨k, hr1, hr2⟩ := Y2_mul_eq_Y1_mul rho1 rho2 h12_eq
  exact ⟨k, hr1, hr2, hr3, hr4⟩

end

end GapB.R4
