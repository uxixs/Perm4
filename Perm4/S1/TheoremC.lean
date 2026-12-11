import Mathlib

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section AlgebraicIdentities

variable {R : Type*} [CommRing R]

def M_x4_id (y : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, y 2, y 1; y 2, 0, y 0; y 1, y 0, 0]

def M_y4_id (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0]

def w_id (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 + x 2 * y 1, x 0 * y 2 + x 2 * y 0, x 0 * y 1 + x 1 * y 0]

def adj_id (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![-(x 0)^2, x 0 * x 1, x 0 * x 2;
     x 0 * x 1, -(x 1)^2, x 1 * x 2;
     x 0 * x 2, x 1 * x 2, -(x 2)^2]

def M_ya_id (y : Fin 3 → R) : Matrix (Fin 3) (Fin 2) R :=
  !![-y 2, y 1; y 2, y 0; y 1 - y 0, 0]

def M_yb_id (y : Fin 3 → R) : Matrix (Fin 3) (Fin 2) R :=
  !![-y 1, y 2 - y 1; y 2 - y 0, -y 0; y 1, y 0]

def eta_a_id (y : Fin 3 → R) : Fin 3 → R :=
  ![y 0 * (y 0 - y 1), y 1 * (y 1 - y 0), -y 2 * (y 0 + y 1)]

def eta_b_id (y : Fin 3 → R) : Fin 3 → R :=
  ![y 0 * (y 2 - y 0 + y 1), y 1 * (y 0 + y 2 - y 1), y 2 * (y 0 + y 1 - y 2)]

def eHa_id : Fin 3 → R := ![1, 1, 0]
def eHb_id : Fin 3 → R := ![1, 1, 1]

theorem det_M_x4_id (y : Fin 3 → R) : (M_x4_id y).det = 2 * y 0 * y 1 * y 2 := by
  rw [Matrix.det_fin_three]; simp [M_x4_id]; ring

theorem det_M_y4_id (x : Fin 3 → R) : (M_y4_id x).det = 2 * x 0 * x 1 * x 2 := by
  rw [Matrix.det_fin_three]; simp [M_y4_id]; ring

theorem M_y4_mul_adj_id (x : Fin 3 → R) :
    M_y4_id x * adj_id x = (2 * x 0 * x 1 * x 2) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [M_y4_id, adj_id, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem y_vecMul_M_y4_id (x y : Fin 3 → R) : y ᵥ* M_y4_id x = w_id x y := by
  funext j
  fin_cases j <;> simp [M_y4_id, w_id, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem w_vecMul_adj_My4_id (x y : Fin 3 → R) :
    w_id x y ᵥ* adj_id x = (2 * x 0 * x 1 * x 2) • y := by
  funext j
  fin_cases j <;> simp [adj_id, w_id, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem eta_a_vecMul_M_x4_id (y : Fin 3 → R) :
    eta_a_id y ᵥ* M_x4_id y = (-2 * y 0 * y 1 * y 2) • eHa_id := by
  funext j
  fin_cases j <;> simp [eta_a_id, M_x4_id, eHa_id, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem eta_b_vecMul_M_x4_id (y : Fin 3 → R) :
    eta_b_id y ᵥ* M_x4_id y = (2 * y 0 * y 1 * y 2) • eHb_id := by
  funext j
  fin_cases j <;> simp [eta_b_id, M_x4_id, eHb_id, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

end AlgebraicIdentities

section PolynomialSyzygies

noncomputable section

def deg3 (e0 e1 e2 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2

lemma deg3_injective {a0 a1 a2 b0 b1 b2 : ℕ}
    (h : deg3 a0 a1 a2 = deg3 b0 b1 b2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [deg3] using congrArg (fun f => f 0) h
  · simpa [deg3] using congrArg (fun f => f 1) h
  · simpa [deg3] using congrArg (fun f => f 2) h

lemma monomial_deg3 {R : Type*} [CommSemiring R] (e0 e1 e2 : ℕ) (c : R) :
    MvPolynomial.monomial (deg3 e0 e1 e2) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ e0 * MvPolynomial.X 1 ^ e1 * MvPolynomial.X 2 ^ e2 := by
  simp only [deg3, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    Finsupp.smul_single, smul_eq_mul]

lemma deg3_eq_iff {a0 a1 a2 b0 b1 b2 : ℕ} :
    deg3 a0 a1 a2 = deg3 b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 :=
  ⟨deg3_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

abbrev yVar (K : Type*) [CommRing K] : Fin 3 → MvPolynomial (Fin 3) K :=
  fun i => MvPolynomial.X i

def lin3 {K : Type*} [CommRing K] (a : Fin 3 → K) : MvPolynomial (Fin 3) K :=
  C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2

theorem eta_a_u_not_target_monomial {K : Type*} [Field K] (u : Fin 3 → K) (hu : u ≠ 0) (c : K) :
    dotProduct (eta_a_id (yVar K)) (fun i => C (u i)) ≠ C c * X 0 * X 1 ∧
    dotProduct (eta_a_id (yVar K)) (fun i => C (u i)) ≠ C c * X 0 * X 2 ∧
    dotProduct (eta_a_id (yVar K)) (fun i => C (u i)) ≠ C c * X 1 * X 2 := by
  have hexp : dotProduct (eta_a_id (yVar K)) (fun i => C (u i)) =
      monomial (deg3 2 0 0) (u 0) +
      monomial (deg3 0 2 0) (u 1) +
      monomial (deg3 1 1 0) (-(u 0 + u 1)) +
      monomial (deg3 1 0 1) (-u 2) +
      monomial (deg3 0 1 1) (-u 2) := by
    simp [monomial_deg3, dotProduct, eta_a_id, yVar, Fin.sum_univ_three]
    ring
  have hzero : ∀ (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0), False := fun h0 h1 h2 =>
    hu (by ext i; fin_cases i <;> assumption)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hexp, show C c * X 0 * X 1 = monomial (deg3 1 1 0) c by simp [monomial_deg3]] at h
    have h0 : u 0 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h
    have h1 : u 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h
    have h2 : -u 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 0 1)) h
    exact hzero h0 h1 (neg_eq_zero.mp h2)
  · rw [hexp, show C c * X 0 * X 2 = monomial (deg3 1 0 1) c by simp [monomial_deg3]] at h
    have h0 : u 0 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h
    have h1 : u 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h
    have h2 : -u 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 1 1)) h
    exact hzero h0 h1 (neg_eq_zero.mp h2)
  · rw [hexp, show C c * X 1 * X 2 = monomial (deg3 0 1 1) c by simp [monomial_deg3]] at h
    have h0 : u 0 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h
    have h1 : u 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h
    have h2 : -u 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 0 1)) h
    exact hzero h0 h1 (neg_eq_zero.mp h2)

theorem eta_b_u_not_target_monomial {K : Type*} [Field K] (u : Fin 3 → K) (hu : u ≠ 0) (c : K) :
    dotProduct (eta_b_id (yVar K)) (fun i => C (u i)) ≠ C c * X 0 * X 1 ∧
    dotProduct (eta_b_id (yVar K)) (fun i => C (u i)) ≠ C c * X 0 * X 2 ∧
    dotProduct (eta_b_id (yVar K)) (fun i => C (u i)) ≠ C c * X 1 * X 2 := by
  have hexp : dotProduct (eta_b_id (yVar K)) (fun i => C (u i)) =
      monomial (deg3 2 0 0) (-u 0) +
      monomial (deg3 0 2 0) (-u 1) +
      monomial (deg3 0 0 2) (-u 2) +
      monomial (deg3 1 1 0) (u 0 + u 1) +
      monomial (deg3 1 0 1) (u 0 + u 2) +
      monomial (deg3 0 1 1) (u 1 + u 2) := by
    simp [monomial_deg3, dotProduct, eta_b_id, yVar, Fin.sum_univ_three]
    ring
  have hzero : ∀ (h0 : -u 0 = 0) (h1 : -u 1 = 0) (h2 : -u 2 = 0), False := fun h0 h1 h2 =>
    hu (by ext i; fin_cases i <;> exact neg_eq_zero.mp (by assumption))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hexp, show C c * X 0 * X 1 = monomial (deg3 1 1 0) c by simp [monomial_deg3]] at h
    exact hzero
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 2)) h)
  · rw [hexp, show C c * X 0 * X 2 = monomial (deg3 1 0 1) c by simp [monomial_deg3]] at h
    exact hzero
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 2)) h)
  · rw [hexp, show C c * X 1 * X 2 = monomial (deg3 0 1 1) c by simp [monomial_deg3]] at h
    exact hzero
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h)
      (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 2)) h)

theorem eta_a_linear_syzygy_span {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a : Fin 3 → Fin 3 → K)
    (hsyz : dotProduct (eta_a_id (yVar K)) (fun i => lin3 (a i)) = 0) :
    ∃ c1 c2 : K, ∀ i : Fin 3,
      lin3 (a i) = C c1 * M_ya_id (yVar K) i 0 + C c2 * M_ya_id (yVar K) i 1 := by
  have hexp : dotProduct (eta_a_id (yVar K)) (fun i => lin3 (a i)) =
      monomial (deg3 3 0 0) (a 0 0) +
      monomial (deg3 0 3 0) (a 1 1) +
      monomial (deg3 2 1 0) (a 0 1 - a 0 0 - a 1 0) +
      monomial (deg3 1 2 0) (-a 0 1 + a 1 0 - a 1 1) +
      monomial (deg3 2 0 1) (a 0 2 - a 2 0) +
      monomial (deg3 0 2 1) (a 1 2 - a 2 1) +
      monomial (deg3 1 1 1) (-a 0 2 - a 1 2 - a 2 0 - a 2 1) +
      monomial (deg3 1 0 2) (-a 2 2) +
      monomial (deg3 0 1 2) (-a 2 2) := by
    simp [monomial_deg3, dotProduct, eta_a_id, lin3, yVar, Fin.sum_univ_three]
    ring
  rw [hexp] at hsyz
  have h00 : a 0 0 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 3 0 0)) hsyz
  have h11 : a 1 1 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 3 0)) hsyz
  have h210 : a 0 1 - a 0 0 - a 1 0 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 1 0)) hsyz
  have h201 : a 0 2 - a 2 0 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 1)) hsyz
  have h021 : a 1 2 - a 2 1 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 1)) hsyz
  have h111 : -a 0 2 - a 1 2 - a 2 0 - a 2 1 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 1)) hsyz
  have h22 : -a 2 2 = 0 := by
    simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 0 2)) hsyz
  have ha10 : a 1 0 = a 0 1 := by linear_combination -h210 - h00
  have ha02 : a 0 2 = a 2 0 := sub_eq_zero.mp h201
  have ha21 : a 2 1 = a 1 2 := (sub_eq_zero.mp h021).symm
  have ha22 : a 2 2 = 0 := neg_eq_zero.mp h22
  have hsum : (2 : K) * (a 2 0 + a 1 2) = 0 := by
    linear_combination -h111 - ha02 - ha21
  have ha12 : a 1 2 = -a 2 0 := by
    have h := (mul_eq_zero.mp hsum).resolve_left h2
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨-a 2 0, a 0 1, fun i => ?_⟩
  fin_cases i
  · simp [lin3, M_ya_id, yVar, h00, ha02]; ring
  · simp [lin3, M_ya_id, yVar, ha10, h11, ha12]; ring
  · simp [lin3, M_ya_id, yVar, ha21, ha12, ha22]; ring

end

end PolynomialSyzygies

section PartE_FinalResidual

variable {K : Type*} [CommRing K] [NoZeroDivisors K]

def M_ya_coeff : Fin 3 → Matrix (Fin 3) (Fin 2) K
  | 0 => !![0, 0; 0, 1; -1, 0]
  | 1 => !![0, 1; 0, 0; 1, 0]
  | 2 => !![-1, 0; 1, 0; 0, 0]

def M_x4_coeff : Fin 3 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | 2 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]

def ell_x_coeff : Fin 2 → Fin 2 → K
  | 0 => ![0, -1]
  | 1 => ![1, 0]

def M_y4a_coeff : Fin 2 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![0, 0, -1; 0, 0, 1; -1, 1, 0]
  | 1 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]

theorem case3a_final_residual_impossible
    (h2 : (2 : K) ≠ 0)
    (u : Fin 3 → K) (hu : u ≠ 0)
    (Qs : Matrix (Fin 2) (Fin 3) K)
    (c : Fin 3 → Fin 3 → K)
    (B : Matrix (Fin 3) (Fin 3) K)
    (h_slift_y : ∀ k : Fin 3,
      M_ya_coeff k * Qs + Matrix.vecMulVec (c k) (eHa_id (R := K)) = M_x4_coeff k)
    (h_slift_x : ∀ k : Fin 2,
      Matrix.vecMulVec u (ell_x_coeff k ᵥ* Qs) + B * M_y4a_coeff k = 0) :
    False := by
  have hy0 := h_slift_y 0
  have h20 : -Qs 0 0 + c 0 2 = 0 := by
    have := congrFun (congrFun hy0 2) 0
    change (∑ j : Fin 2, M_ya_coeff (K := K) 0 2 j * Qs j 0) +
      Matrix.vecMulVec (c 0) (eHa_id (R := K)) 2 0 = M_x4_coeff 0 2 0 at this
    simpa [M_ya_coeff, M_x4_coeff, eHa_id, Matrix.vecMulVec, Fin.sum_univ_two] using this
  have h21 : -Qs 0 1 + c 0 2 = 1 := by
    have := congrFun (congrFun hy0 2) 1
    change (∑ j : Fin 2, M_ya_coeff (K := K) 0 2 j * Qs j 1) +
      Matrix.vecMulVec (c 0) (eHa_id (R := K)) 2 1 = M_x4_coeff 0 2 1 at this
    simpa [M_ya_coeff, M_x4_coeff, eHa_id, Matrix.vecMulVec, Fin.sum_univ_two] using this
  have h12 : Qs 1 2 = 1 := by
    have := congrFun (congrFun hy0 1) 2
    change (∑ j : Fin 2, M_ya_coeff (K := K) 0 1 j * Qs j 2) +
      Matrix.vecMulVec (c 0) (eHa_id (R := K)) 1 2 = M_x4_coeff 0 1 2 at this
    simpa [M_ya_coeff, M_x4_coeff, eHa_id, Matrix.vecMulVec, Fin.sum_univ_two] using this
  have hq_diff : Qs 0 0 - Qs 0 1 = 1 := by linear_combination h21 - h20
  have hi0 : ∃ i0 : Fin 3, u i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (funext hall)
  rcases hi0 with ⟨i0, hui0⟩
  have hx1 := h_slift_x 0
  have hx3 := h_slift_x 1
  have hx3_0 : u i0 * Qs 0 0 + B i0 1 = 0 := by
    have := congrFun (congrFun hx3 i0) 0
    simpa [ell_x_coeff, M_y4a_coeff, Matrix.mul_apply, Matrix.vecMul,
      Matrix.vecMulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  have hx3_1 : u i0 * Qs 0 1 + B i0 0 = 0 := by
    have := congrFun (congrFun hx3 i0) 1
    simpa [ell_x_coeff, M_y4a_coeff, Matrix.mul_apply, Matrix.vecMul,
      Matrix.vecMulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  have hx1_2 : u i0 * (-Qs 1 2) + (-B i0 0 + B i0 1) = 0 := by
    have := congrFun (congrFun hx1 i0) 2
    simpa [ell_x_coeff, M_y4a_coeff, Matrix.mul_apply, Matrix.vecMul,
      Matrix.vecMulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  have h2u : (2 : K) * u i0 = 0 := by
    linear_combination hx3_0 - hx3_1 - hx1_2 - u i0 * hq_diff - u i0 * h12
  exact (mul_eq_zero.mp h2u).elim h2 hui0

end PartE_FinalResidual

end Perm4TheoremC
