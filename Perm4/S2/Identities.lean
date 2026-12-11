import Mathlib

open Matrix

namespace Perm4S2

noncomputable section

variable (K : Type*) [CommRing K]

/-- Eight-variable polynomial ring K[x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄]. -/
abbrev R8 := MvPolynomial (Fin 8) K

def x1 : R8 K := MvPolynomial.X 0
def x2 : R8 K := MvPolynomial.X 1
def x3 : R8 K := MvPolynomial.X 2
def x4 : R8 K := MvPolynomial.X 3
def y1 : R8 K := MvPolynomial.X 4
def y2 : R8 K := MvPolynomial.X 5
def y3 : R8 K := MvPolynomial.X 6
def y4 : R8 K := MvPolynomial.X 7

/-- The 4×4 matrix T^(4) associated with Perm_4. -/
def TMat : Matrix (Fin 4) (Fin 4) (R8 K) :=
  !![0, x3 K * y4 K + x4 K * y3 K, x2 K * y4 K + x4 K * y2 K, x2 K * y3 K + x3 K * y2 K;
     x3 K * y4 K + x4 K * y3 K, 0, x1 K * y4 K + x4 K * y1 K, x1 K * y3 K + x3 K * y1 K;
     x2 K * y4 K + x4 K * y2 K, x1 K * y4 K + x4 K * y1 K, 0, x1 K * y2 K + x2 K * y1 K;
     x2 K * y3 K + x3 K * y2 K, x1 K * y3 K + x3 K * y1 K, x1 K * y2 K + x2 K * y1 K, 0]

def aPoly : R8 K :=
  y1 K * x2 K * x3 K * x4 K + y2 K * x1 K * x3 K * x4 K +
  y3 K * x1 K * x2 K * x4 K + y4 K * x1 K * x2 K * x3 K

def bPoly : R8 K :=
  x1 K * y2 K * y3 K * y4 K + x2 K * y1 K * y3 K * y4 K +
  x3 K * y1 K * y2 K * y4 K + x4 K * y1 K * y2 K * y3 K

def F8 : R8 K :=
  aPoly K * bPoly K - 4 * x1 K * x2 K * x3 K * x4 K * y1 K * y2 K * y3 K * y4 K

/-- Determinant identity det(T) = -4 F_8. -/
theorem det_TMat_eq : (TMat K).det = -4 * F8 K := by
  simp [TMat, F8, aPoly, bPoly, Matrix.det_succ_row_zero, Fin.sum_univ_four,
        Fin.sum_univ_three, Matrix.submatrix_apply, Fin.succAbove]
  ring

/-! ### Proposition 4.3 (6.11) Core Polynomial Identities -/

def s1 : R8 K := y1 K + y2 K + y3 K
def s2 : R8 K := y1 K * y2 K + y2 K * y3 K + y3 K * y1 K
def s3 : R8 K := y1 K * y2 K * y3 K

def gPoly : R8 K :=
  (y1 K + y2 K + y3 K + y4 K) *
    (y2 K * y3 K * y4 K + y1 K * y3 K * y4 K + y1 K * y2 K * y4 K + y1 K * y2 K * y3 K) -
  4 * y1 K * y2 K * y3 K * y4 K

/-- Quadratic expansion of g(y) in y₄. -/
theorem gPoly_eq_quadratic :
    gPoly K = s2 K * y4 K ^ 2 + (s1 K * s2 K - 3 * s3 K) * y4 K + s1 K * s3 K := by
  simp [gPoly, s1, s2, s3]
  ring

/-- Factorization of the discriminant Δ_{y₄}. -/
theorem disc_y4_factorization :
    (s1 K * s2 K - 3 * s3 K) ^ 2 - 4 * s1 K * s2 K * s3 K =
    (y1 K + y2 K) * (y2 K + y3 K) * (y3 K + y1 K) * (s1 K * s2 K - 9 * s3 K) := by
  simp [s1, s2, s3]
  ring

/-- Under xᵢ ↦ cᵢ and yᵢ ↦ cᵢ yᵢ, F₈ scales to (c₁ c₂ c₃ c₄)² g(y). -/
theorem F8_scaling (c : Fin 4 → K) :
    MvPolynomial.aeval
      (fun i : Fin 8 =>
        if h : i.1 < 4 then MvPolynomial.C (c ⟨i.1, h⟩)
        else MvPolynomial.C (c ⟨i.1 - 4, by omega⟩) * MvPolynomial.X i)
      (F8 K)
    = MvPolynomial.C ((c 0 * c 1 * c 2 * c 3) ^ 2) * gPoly K := by
  simp only [F8, aPoly, bPoly, gPoly, x1, x2, x3, x4, y1, y2, y3, y4,
             map_sub, map_add, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
  simp
  ring

/-- Expansion of F₈|_{x₁ = 0}. -/
theorem F8_restrict_x1 :
    MvPolynomial.aeval (fun i : Fin 8 => if i = 0 then (0 : R8 K) else MvPolynomial.X i) (F8 K) =
    y1 K ^ 2 * x2 K * x3 K * x4 K *
      (x2 K * y3 K * y4 K + x3 K * y2 K * y4 K + x4 K * y2 K * y3 K) := by
  simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]
  ring

/-- F₈ vanishes identically on V_k = {x_k = y_k = 0} for each k : Fin 4. -/
theorem F8_vanishes_Vk (k : Fin 4) :
    MvPolynomial.aeval
      (fun i : Fin 8 => if i.1 = k.1 ∨ i.1 = k.1 + 4 then (0 : R8 K) else MvPolynomial.X i)
      (F8 K) = 0 := by
  fin_cases k <;> simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]

/-- F₈ vanishes identically on {x_i = x_j = 0} for i ≠ j. -/
theorem F8_vanishes_xixj (i j : Fin 4) (hij : i ≠ j) :
    MvPolynomial.aeval
      (fun m : Fin 8 => if m.1 = i.1 ∨ m.1 = j.1 then (0 : R8 K) else MvPolynomial.X m)
      (F8 K) = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]

/-- F₈ vanishes identically on {y_i = y_j = 0} for i ≠ j. -/
theorem F8_vanishes_yiyj (i j : Fin 4) (hij : i ≠ j) :
    MvPolynomial.aeval
      (fun m : Fin 8 => if m.1 = i.1 + 4 ∨ m.1 = j.1 + 4 then (0 : R8 K) else MvPolynomial.X m)
      (F8 K) = 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]

/-! ### Block Forms on S = {x₁ = x₂ = 0} -/

/-- Six-variable coordinate ring on S = {x₁ = x₂ = 0} with ordering
    0 ↦ y₄, 1 ↦ x₃, 2 ↦ x₄, 3 ↦ y₃, 4 ↦ y₁, 5 ↦ y₂. -/
abbrev R6S := MvPolynomial (Fin 6) K

def UMat : Matrix (Fin 2) (Fin 2) (R6S K) :=
  !![0, MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2 * MvPolynomial.X 3;
     MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2 * MvPolynomial.X 3, 0]

def MMat : Matrix (Fin 2) (Fin 2) (R6S K) :=
  Matrix.vecMulVec ![MvPolynomial.X 5, MvPolynomial.X 4] ![MvPolynomial.X 2, MvPolynomial.X 1]

def TMat_S : Matrix (Fin 4) (Fin 4) (R6S K) :=
  (Matrix.fromBlocks (UMat K) (MMat K) ((MMat K)ᵀ) 0).submatrix
    (finSumFinEquiv (m := 2) (n := 2)).symm (finSumFinEquiv (m := 2) (n := 2)).symm

theorem TMat_restrict_S_eq :
    (TMat K).map
      (MvPolynomial.aeval
        (fun i : Fin 8 =>
          if i = 0 ∨ i = 1 then (0 : R6S K)
          else if i = 2 then MvPolynomial.X 1
          else if i = 3 then MvPolynomial.X 2
          else if i = 4 then MvPolynomial.X 4
          else if i = 5 then MvPolynomial.X 5
          else if i = 6 then MvPolynomial.X 3
          else MvPolynomial.X 0))
    = TMat_S K := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [TMat, TMat_S, UMat, MMat, Matrix.fromBlocks, Matrix.vecMulVec,
          x1, x2, x3, x4, y1, y2, y3, y4, finSumFinEquiv, Fin.addCases] <;>
    exact mul_comm _ _

/-! ### Gap 1: Width-5 Block Factorization & Domain Mirror Kernel Lemma -/

theorem gap1_width5_block_factorization
    {R : Type*} [CommRing R]
    (A0 B0 B1t B4t : Matrix (Fin 4) (Fin 4) R)
    (a0 c4 : Matrix (Fin 4) (Fin 1) R) (μ0 : R) :
    A0 * (B0 + μ0 • B4t) + (B1t * a0) * (μ0 • c4ᵀ) =
    Matrix.fromCols A0 (B1t * a0) *
      Matrix.fromRows (B0 + μ0 • B4t) (μ0 • c4ᵀ) := by
  apply Matrix.ext; intro i j
  have hL : ∀ a, Matrix.fromRows (B0 + μ0 • B4t) (μ0 • c4ᵀ) (Sum.inl a) j = (B0 + μ0 • B4t) a j := fun _ => rfl
  have hR : Matrix.fromRows (B0 + μ0 • B4t) (μ0 • c4ᵀ) (Sum.inr 0) j = (μ0 • c4ᵀ) 0 j := rfl
  have hCL : ∀ a, Matrix.fromCols A0 (B1t * a0) i (Sum.inl a) = A0 i a := fun _ => rfl
  have hCR : Matrix.fromCols A0 (B1t * a0) i (Sum.inr 0) = (B1t * a0) i 0 := rfl
  simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
             hL, hR, hCL, hCR, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]

theorem domain_mirror_kernel_mod
    {D : Type*} [CommRing D]
    (ℓ0 μ0 c : D) (hμ_prime : Prime μ0) (hμ_not_dvd : ¬ (μ0 ∣ ℓ0)) (h_dvd : μ0 ∣ ℓ0 * c) :
    μ0 ∣ c :=
  (hμ_prime.dvd_or_dvd h_dvd).resolve_left hμ_not_dvd

end

end Perm4S2
