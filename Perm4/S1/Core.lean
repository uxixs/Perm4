import Mathlib

open Matrix BigOperators

namespace Perm4TheoremC

section CoreDefs

variable {R : Type*} [CommRing R]

/-- Perm₄의 핵심 4×4 행렬 T(x, y):
    i = l이면 0, i ≠ l이면 나머지 두 인덱스 j, k에 대해 x_j y_k + x_k y_j. -/
def T_mat (x y : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i l =>
    if i = l then 0
    else ∑ j : Fin 4, ∑ k : Fin 4,
      if j ≠ i ∧ j ≠ l ∧ k ≠ i ∧ k ≠ l ∧ j ≠ k then x j * y k else 0

/-- 3×3 블록 M_{x₄}(y) -/
def M_x4 (y : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,   y 2, y 1;
     y 2, 0,   y 0;
     y 1, y 0, 0]

/-- 3×3 블록 M_{y₄}(x) -/
def M_y4 (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,   x 2, x 1;
     x 2, 0,   x 0;
     x 1, x 0, 0]

/-- 4번째 열/행 벡터 w(x, y) -/
def w_vec (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 + x 2 * y 1,
    x 0 * y 2 + x 2 * y 0,
    x 0 * y 1 + x 1 * y 0]

/-- M_{y₄}(x)의 수반행렬 adj(M_{y₄}) -/
def adj_My4 (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![-(x 0)^2,     x 0 * x 1,   x 0 * x 2;
     x 0 * x 1,    -(x 1)^2,    x 1 * x 2;
     x 0 * x 2,    x 1 * x 2,   -(x 2)^2]

/-- Case 3a (x₂ = -x₁)에서의 rank-2 행렬 M_{y,a} -/
def M_ya (y : Fin 3 → R) : Matrix (Fin 3) (Fin 2) R :=
  !![-y 2,        y 1;
     y 2,         y 0;
     y 1 - y 0,   0]

/-- Case 3b/3c (x₃ = -x₁ - x₂)에서의 rank-2 행렬 M_{y,b} -/
def M_yb (y : Fin 3 → R) : Matrix (Fin 3) (Fin 2) R :=
  !![-y 1,        y 2 - y 1;
     y 2 - y 0,   -y 0;
     y 1,         y 0]

/-- Case 3a의 순수-y 2차 syzygy η_a -/
def eta_a (y : Fin 3 → R) : Fin 3 → R :=
  ![y 0 * (y 0 - y 1),
    y 1 * (y 1 - y 0),
    -y 2 * (y 0 + y 1)]

/-- Case 3b/3c의 순수-y 2차 syzygy η_b -/
def eta_b (y : Fin 3 → R) : Fin 3 → R :=
  ![y 0 * (y 2 - y 0 + y 1),
    y 1 * (y 0 + y 2 - y 1),
    y 2 * (y 0 + y 1 - y 2)]

def e_Ha : Fin 3 → R := ![1, 1, 0]
def e_Hb : Fin 3 → R := ![1, 1, 1]

/-- T(x, y)는 대칭행렬이다. -/
theorem T_mat_transpose (x y : Fin 4 → R) : (T_mat x y)ᵀ = T_mat x y := by
  apply Matrix.ext; intro i l
  fin_cases i <;> fin_cases l <;>
    simp [T_mat, Matrix.transpose_apply, Fin.sum_univ_four] <;> ring

/-- x ↔ y 교환 대칭성: T(y, x) = T(x, y). -/
theorem T_mat_swap_xy (x y : Fin 4 → R) : T_mat y x = T_mat x y := by
  apply Matrix.ext; intro i l
  fin_cases i <;> fin_cases l <;>
    simp [T_mat, Fin.sum_univ_four] <;> ring

/-- Part B Step 1: S₄ 치환 불변성. -/
theorem T_mat_perm (x y : Fin 4 → R) (σ : Equiv.Perm (Fin 4)) (i l : Fin 4) :
    T_mat (x ∘ σ) (y ∘ σ) i l = T_mat x y (σ i) (σ l) := by
  unfold T_mat
  simp only [Matrix.of_apply, Function.comp_apply]
  by_cases hil : i = l
  · subst hil; simp
  · have hσ : σ i ≠ σ l := fun h => hil (σ.injective h)
    simp only [hil, hσ, ↓reduceIte]
    have hinner : ∀ j : Fin 4,
        (∑ k : Fin 4, if j ≠ i ∧ j ≠ l ∧ k ≠ i ∧ k ≠ l ∧ j ≠ k
          then x (σ j) * y (σ k) else 0) =
        (∑ k : Fin 4, if σ j ≠ σ i ∧ σ j ≠ σ l ∧ k ≠ σ i ∧ k ≠ σ l ∧ σ j ≠ k
          then x (σ j) * y k else 0) := by
      intro j
      trans (∑ k : Fin 4,
        if σ j ≠ σ i ∧ σ j ≠ σ l ∧ σ k ≠ σ i ∧ σ k ≠ σ l ∧ σ j ≠ σ k
          then x (σ j) * y (σ k) else 0)
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ne_eq, σ.injective.eq_iff]
      · exact Equiv.sum_comp σ (fun k =>
          if σ j ≠ σ i ∧ σ j ≠ σ l ∧ k ≠ σ i ∧ k ≠ σ l ∧ σ j ≠ k
            then x (σ j) * y k else 0)
    simp_rw [hinner]
    exact Equiv.sum_comp σ (fun j =>
      ∑ k : Fin 4, if j ≠ σ i ∧ j ≠ σ l ∧ k ≠ σ i ∧ k ≠ σ l ∧ j ≠ k
        then x j * y k else 0)

/-- Part B Step 1: (Kˣ)⁴ 스케일링 불변성. -/
theorem T_mat_scale {K : Type*} [Field K] (x y : Fin 4 → K) (c : Fin 4 → K)
    (hc : ∀ m, c m ≠ 0) (i l : Fin 4) :
    T_mat (fun m => c m * x m) (fun m => c m * y m) i l =
      (∏ m : Fin 4, c m) * (c i)⁻¹ * (c l)⁻¹ * T_mat x y i l := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  fin_cases i <;> fin_cases l <;>
    simp [T_mat, Fin.sum_univ_four, Fin.prod_univ_four] <;>
    field_simp <;> ring

/-- Part B Step 2: 4번째 행/열 기준 블록 분해. -/
theorem T_mat_block_upperLeft (x y : Fin 4 → R) (i l : Fin 3) :
    T_mat x y i.castSucc l.castSucc =
      x 3 * M_x4 (fun k => y k.castSucc) i l + y 3 * M_y4 (fun k => x k.castSucc) i l := by
  fin_cases i <;> fin_cases l <;>
    simp [T_mat, M_x4, M_y4, Fin.sum_univ_four] <;> ring

theorem T_mat_block_lastCol (x y : Fin 4 → R) (i : Fin 3) :
    T_mat x y i.castSucc 3 = w_vec (fun k => x k.castSucc) (fun k => y k.castSucc) i := by
  fin_cases i <;> simp [T_mat, w_vec, Fin.sum_univ_four] <;> ring

theorem T_mat_block_bottomRight (x y : Fin 4 → R) :
    T_mat x y 3 3 = 0 := by
  simp [T_mat]

end CoreDefs

end Perm4TheoremC
