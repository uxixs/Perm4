import Mathlib
import Perm4.S2.Irreducibility

open Matrix

namespace Perm4S2

noncomputable section

variable (K : Type*) [Field K]

/-- Reusable 2×2 adjugate obstruction: if A' : 2×2 satisfies det(A') ≠ 0
    and A' * v' + v2 • rhs = 0, then v2 = 0 implies v' = 0. -/
theorem adjugate_2x2_v2_zero
    (A' : Matrix (Fin 2) (Fin 2) (R4 K))
    (rhs : Fin 2 → R4 K)
    (v' : Fin 2 → R4 K)
    (v2 : R4 K)
    (hdet_ne : A'.det ≠ 0)
    (heq : A' *ᵥ v' + v2 • rhs = 0)
    (hv2 : v2 = 0) :
    v' = 0 := by
  rw [hv2, zero_smul, add_zero] at heq
  have hadj : A'.det • v' = 0 := by
    calc A'.det • v' = (A'.det • (1 : Matrix (Fin 2) (Fin 2) (R4 K))) *ᵥ v' := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A'.adjugate * A') *ᵥ v' := by rw [Matrix.adjugate_mul]
      _ = A'.adjugate *ᵥ (A' *ᵥ v') := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [heq, Matrix.mulVec_zero]
  funext i
  have hi : A'.det * v' i = 0 := by
    have := congrFun hadj i
    simpa using this
  exact (mul_eq_zero.mp hi).resolve_left hdet_ne

/-- Part 1 (width 3, rank (1,1)): setting y₁ = y₂ = 0 in A_top B_left = U makes a rank-1
    matrix equal U, which is impossible because det(U) = -q² ≠ 0. -/
theorem part1_width3_rank11_contradiction
    (a3 b3 : Fin 2 → R4 K)
    (hU : Matrix.vecMulVec a3 b3 = !![0, qPoly K; qPoly K, 0]) :
    False := by
  have hdet0 : (Matrix.vecMulVec a3 b3).det = 0 := by
    simp [Matrix.vecMulVec, Matrix.det_fin_two]
    ring
  have hdetU : (!![0, qPoly K; qPoly K, 0] : Matrix (Fin 2) (Fin 2) (R4 K)).det =
      -(qPoly K) ^ 2 := by
    simp [Matrix.det_fin_two]
    ring
  rw [hU, hdetU] at hdet0
  have hq0 : qPoly K = 0 := by
    have hneg : (qPoly K) ^ 2 = 0 := neg_eq_zero.mp hdet0
    exact sq_eq_zero_iff.mp hneg
  exact (qPoly_prime K).ne_zero hq0

/-- Part 1 (width 3, rank (2,1)): if (A_top * B_left)|_{y₁ = y₂ = 0} = U while B_left|_{y₁ = y₂ = 0} = 0,
    then U = 0, contradicting q ≠ 0. -/
theorem part1_width3_rank21_zero_contradiction
    {S : Type*} [CommRing S] (π : S →+* R4 K)
    (Atop Bleft : Matrix (Fin 2) (Fin 2) S)
    (hB0 : Bleft.map π = 0)
    (hU : (Atop * Bleft).map π = !![0, qPoly K; qPoly K, 0]) :
    False := by
  have hmul : (Atop * Bleft).map π = Atop.map π * Bleft.map π := by
    apply Matrix.ext; intro i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmul, hB0, Matrix.mul_zero] at hU
  have hq0 : qPoly K = 0 := by
    have := congrArg (fun M => M 0 1) hU
    simpa using this.symm
  exact (qPoly_prime K).ne_zero hq0

/-- Part 2, Case (2,2) with rk(A_{bot,0}) = 2: if A₀ is invertible and A₀ v = 0, then v = 0. -/
theorem part2_rank22_rkAbot0_eq2
    (A0 : Matrix (Fin 4) (Fin 4) (R4 K))
    (v : Fin 4 → R4 K)
    (hdet : A0.det ≠ 0)
    (hAv : A0 *ᵥ v = 0) :
    v = 0 := by
  have hadj : A0.det • v = 0 := by
    calc A0.det • v = (A0.det • (1 : Matrix (Fin 4) (Fin 4) (R4 K))) *ᵥ v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A0.adjugate * A0) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = A0.adjugate *ᵥ (A0 *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  funext i
  have hi : A0.det * v i = 0 := by
    have := congrFun hadj i
    simpa using this
  exact (mul_eq_zero.mp hi).resolve_left hdet

/-- rk(A_{bot,0}) = 0, subcase rk(B_{right,0}) = 1: if the first column of B₀ has the form
    ℓ₁ • u₁ where ℓ₁ is linear and u₁ is constant, then ℓ₁ divides (x₃ y₄ + x₄ y₃). -/
theorem rkAbot0_eq0_rkBright1_divides_q
    (ℓ1 : R4 K) (u1 A0_3 : Fin 4 → R4 K)
    (hcol0 : (ℓ1 • u1) ⬝ᵥ A0_3 = qPoly K) :
    ℓ1 ∣ qPoly K := by
  refine ⟨u1 ⬝ᵥ A0_3, ?_⟩
  rw [← hcol0]
  simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- rk(A_{bot,0}) = 0, subcase rk(B_{right,0}) = 0: ker(A_{top,0} D₁) ∩ K² = {0}. -/
theorem rkAbot0_eq0_rkBright0_ker_trivial
    (c1 c2 : K)
    (h0 : (MvPolynomial.X 2 * MvPolynomial.C c1 + MvPolynomial.X 1 * MvPolynomial.C c2 : R4 K) = 0) :
    c1 = 0 ∧ c2 = 0 := by
  have hc1 : c1 = 0 := by
    have := congrArg (MvPolynomial.eval (![(0 : K), 0, 1, 0] : Fin 4 → K)) h0
    simpa using this
  have hc2 : c2 = 0 := by
    have := congrArg (MvPolynomial.eval (![(0 : K), 1, 0, 0] : Fin 4 → K)) h0
    simpa using this
  exact ⟨hc1, hc2⟩

end

end Perm4S2
