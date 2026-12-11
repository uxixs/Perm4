import Mathlib
import Perm4.S1.Core
import Perm4.S1.SwapAndSymmetry
import Perm4.S1.TheoremC

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PureXSetup

noncomputable section

variable {K : Type*} [Field K]

/-- Five-variable coordinate ring on `V₄ ∩ H`:
    `X 0, X 1` are the two free `x`-variables; `X 2, X 3, X 4` are `y₁, y₂, y₃`. -/
abbrev R5 (K : Type*) [CommRing K] := MvPolynomial (Fin 5) K

def x5 (K : Type*) [CommRing K] (i : Fin 2) : R5 K := X ⟨i.val, by omega⟩
def y5 (K : Type*) [CommRing K] (j : Fin 3) : R5 K := X ⟨j.val + 2, by omega⟩

/-- The two pure-`x` normal-form branches on `V₄ ∩ H`:
    - `is3a = true`:  `x₂ = -x₁`, `x_full = (x₁, -x₁, x₃)` (where `x5 0 = x₁`, `x5 1 = x₃`).
    - `is3a = false`: `x₃ = -x₁ - x₂`, `x_full = (x₁, x₂, -x₁ - x₂)` (where `x5 0 = x₁`, `x5 1 = x₂`). -/
def xFull (K : Type*) [CommRing K] (is3a : Bool) : Fin 3 → R5 K :=
  if is3a then ![x5 K 0, -x5 K 0, x5 K 1]
  else ![x5 K 0, x5 K 1, -x5 K 0 - x5 K 1]

def w5 (K : Type*) [CommRing K] (is3a : Bool) : Fin 3 → R5 K :=
  w_vec (xFull K is3a) (y5 K)

def My5 (K : Type*) [CommRing K] (is3a : Bool) : Matrix (Fin 3) (Fin 2) (R5 K) :=
  if is3a then M_ya (y5 K) else M_yb (y5 K)

def eta5 (K : Type*) [CommRing K] (is3a : Bool) : Fin 3 → R5 K :=
  if is3a then eta_a (y5 K) else eta_b (y5 K)

def eH5 (K : Type*) [CommRing K] (is3a : Bool) : Fin 3 → K :=
  if is3a then ![1, 1, 0] else ![1, 1, 1]

def Mx4_5 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) (R5 K) :=
  M_x4 (y5 K)

def My4_5 (K : Type*) [CommRing K] (is3a : Bool) : Matrix (Fin 3) (Fin 3) (R5 K) :=
  M_y4 (xFull K is3a)

lemma w5_eq_My5_mulVec (is3a : Bool) :
    w5 K is3a = My5 K is3a *ᵥ x5 K := by
  funext i
  cases is3a <;> fin_cases i <;>
    simp [w5, w_vec, xFull, My5, M_ya, M_yb, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma eta5_vecMul_My5 (is3a : Bool) :
    eta5 K is3a ᵥ* My5 K is3a = 0 := by
  funext j
  cases is3a <;> fin_cases j <;>
    simp [eta5, eta_a, eta_b, My5, M_ya, M_yb, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

lemma eta5_dot_w5 (is3a : Bool) :
    eta5 K is3a ⬝ᵥ w5 K is3a = 0 := by
  rw [w5_eq_My5_mulVec, Matrix.dotProduct_mulVec, eta5_vecMul_My5, zero_dotProduct]

lemma eta5_vecMul_Mx4 (is3a : Bool) :
    eta5 K is3a ᵥ* Mx4_5 K =
      ((if is3a then (-2 : R5 K) else 2) * (y5 K 0 * y5 K 1 * y5 K 2)) •
        (fun i => C (eH5 K is3a i)) := by
  funext j
  cases is3a <;> fin_cases j <;>
    simp [eta5, eta_a, eta_b, Mx4_5, M_x4, eH5, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

lemma det_My4_5 (is3a : Bool) :
    (My4_5 K is3a).det =
      if is3a then -2 * x5 K 0 ^ 2 * x5 K 1
      else -2 * x5 K 0 * x5 K 1 * (x5 K 0 + x5 K 1) := by
  cases is3a <;>
    simp [My4_5, M_y4, xFull, Matrix.det_fin_three] <;> ring

lemma det_My4_5_ne_zero (h2 : (2 : K) ≠ 0) (is3a : Bool) :
    (My4_5 K is3a).det ≠ 0 := by
  rw [det_My4_5]
  cases is3a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 0, 0] : Fin 5 → K)) h
    simp [x5] at hev
    rcases hev with h20 | h20
    · exact h2 h20
    · exact h2 (by linear_combination h20)
  · simp only [↓reduceIte]
    intro h
    have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 0, 0] : Fin 5 → K)) h
    simp [x5] at hev
    exact h2 hev

lemma det_Mx4_5 (K : Type*) [CommRing K] :
    (Mx4_5 K).det = 2 * y5 K 0 * y5 K 1 * y5 K 2 := by
  simp [Mx4_5, M_x4, Matrix.det_fin_three]; ring

lemma det_Mx4_5_ne_zero (h2 : (2 : K) ≠ 0) :
    (Mx4_5 K).det ≠ 0 := by
  rw [det_Mx4_5]
  intro h
  have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 1, 1] : Fin 5 → K)) h
  simp [y5] at hev
  exact h2 hev

/-- A pure-`x` linear form in `x5 0, x5 1`. -/
def linX (c : Fin 2 → K) : R5 K := C (c 0) * x5 K 0 + C (c 1) * x5 K 1

/-- A pure-`y` linear form in `y5 0, y5 1, y5 2`. -/
def linY (c : Fin 3 → K) : R5 K := C (c 0) * y5 K 0 + C (c 1) * y5 K 1 + C (c 2) * y5 K 2

/-- The extracted data on `V₄ ∩ H` plus first-order `(s, y₄)` lifts from a
    `Width5Factorization` in Case 3a (`is3a = true`) or Cases 3b/3c (`is3a = false`). -/
structure PureXData (K : Type*) [Field K] (is3a : Bool) where
  P0x : Matrix (Fin 3) (Fin 5) (Fin 2 → K)
  P0y : Matrix (Fin 3) (Fin 5) (Fin 3 → K)
  Q0x : Matrix (Fin 5) (Fin 3) (Fin 2 → K)
  Q0y : Matrix (Fin 5) (Fin 3) (Fin 3 → K)
  α0x : Fin 5 → (Fin 2 → K)
  α0y : Fin 5 → (Fin 3 → K)
  β0x : Fin 5 → (Fin 2 → K)
  β0y : Fin 5 → (Fin 3 → K)
  Ps  : Matrix (Fin 3) (Fin 5) K
  Py4 : Matrix (Fin 3) (Fin 5) K
  Qs  : Matrix (Fin 5) (Fin 3) K
  Qy4 : Matrix (Fin 5) (Fin 3) K
  hPQ : (P0x.map linX + P0y.map linY) * (Q0x.map linX + Q0y.map linY) = 0
  hPβ : (P0x.map linX + P0y.map linY) *ᵥ (fun r => linX (β0x r) + linY (β0y r)) = w5 K is3a
  hαQ : (fun r => linX (α0x r) + linY (α0y r)) ᵥ* (Q0x.map linX + Q0y.map linY) = w5 K is3a
  hLy4 : (P0x.map linX + P0y.map linY) * Qy4.map (C : K → R5 K) +
         Py4.map (C : K → R5 K) * (Q0x.map linX + Q0y.map linY) = My4_5 K is3a
  hLs  : (P0x.map linX + P0y.map linY) * Qs.map (C : K → R5 K) +
         Ps.map (C : K → R5 K) * (Q0x.map linX + Q0y.map linY) = Mx4_5 K

namespace PureXData

variable {is3a : Bool} (D : PureXData K is3a)

def P0Mat : Matrix (Fin 3) (Fin 5) (R5 K) := D.P0x.map linX + D.P0y.map linY
def Q0Mat : Matrix (Fin 5) (Fin 3) (R5 K) := D.Q0x.map linX + D.Q0y.map linY
def α0Vec : Fin 5 → R5 K := fun r => linX (D.α0x r) + linY (D.α0y r)
def β0Vec : Fin 5 → R5 K := fun r => linX (D.β0x r) + linY (D.β0y r)

/-- Transposing a `PureXData` swaps `(P0, α0, Ps, Py4)` with `(Q0ᵀ, β0, Qsᵀ, Qy4ᵀ)`. -/
def transpose (D : PureXData K is3a) : PureXData K is3a where
  P0x := D.Q0xᵀ
  P0y := D.Q0yᵀ
  Q0x := D.P0xᵀ
  Q0y := D.P0yᵀ
  α0x := D.β0x
  α0y := D.β0y
  β0x := D.α0x
  β0y := D.α0y
  Ps  := D.Qsᵀ
  Py4 := D.Qy4ᵀ
  Qs  := D.Psᵀ
  Qy4 := D.Py4ᵀ
  hPQ := by
    have h := congrArg Matrix.transpose D.hPQ
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_map] using h
  hPβ := by
    have h := D.hαQ
    rw [← Matrix.mulVec_transpose] at h
    simpa [Matrix.transpose_add, Matrix.transpose_map] using h
  hαQ := by
    have h := D.hPβ
    rw [← Matrix.vecMul_transpose] at h
    simpa [Matrix.transpose_add, Matrix.transpose_map] using h
  hLy4 := by
    apply Matrix.ext; intro i j
    have h := congrArg (fun M => M j i) D.hLy4
    have hsym : My4_5 K is3a j i = My4_5 K is3a i j := by
      cases is3a <;> fin_cases i <;> fin_cases j <;> simp [My4_5, M_y4]
    rw [hsym] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h ⊢
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.transpose_apply] at h ⊢
    rw [← h, add_comm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  hLs := by
    apply Matrix.ext; intro i j
    have h := congrArg (fun M => M j i) D.hLs
    have hsym : Mx4_5 K j i = Mx4_5 K i j := by
      fin_cases i <;> fin_cases j <;> simp [Mx4_5, M_x4]
    rw [hsym] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h ⊢
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.transpose_apply] at h ⊢
    rw [← h, add_comm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      (Finset.sum_congr rfl fun k _ => mul_comm _ _)

end PureXData

/-! ### Extraction of `PureXData` from `Width5Factorization` in Cases 3a, 3b, 3c -/

private lemma coeff_X_mul_C {R : Type*} [CommRing R] (i : Fin 2) (a : R) (d : Fin 2 →₀ ℕ) :
    (X i * C a : MvPolynomial (Fin 2) R).coeff d = a * (X i : MvPolynomial (Fin 2) R).coeff d := by
  rw [mul_comm, MvPolynomial.coeff_C_mul]

private lemma coeff_neg_C_mul {R : Type*} [CommRing R] (a : R) (p : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    (-C a * p).coeff d = -(a * p.coeff d) := by
  rw [neg_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul]

private lemma coeff_zero_lin2 {R : Type*} [CommRing R] (a b c d e f : R) :
    ((C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2)) *
     (C d + C e * X (0 : Fin 2) + C f * X (1 : Fin 2))).coeff 0 = a * d := by
  rw [← MvPolynomial.constantCoeff_eq]
  simp

private lemma coeff_XX_single {R : Type*} [CommRing R] (i j k : Fin 2) :
    (X i * X j : MvPolynomial (Fin 2) R).coeff (Finsupp.single k 1) = 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  rw [if_neg]
  intro h
  have h01 := congrArg (fun f : Fin 2 →₀ ℕ => f 0 + f 1) h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h01

private lemma coeff_x0_lin2 {R : Type*} [CommRing R] (a b c d e f : R) :
    ((C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2)) *
     (C d + C e * X (0 : Fin 2) + C f * X (1 : Fin 2))).coeff (Finsupp.single 0 1) =
    a * e + b * d := by
  have hexp :
      (C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2)) *
      (C d + C e * X (0 : Fin 2) + C f * X (1 : Fin 2)) =
      C (a * d) + C (a * e + b * d) * X 0 + C (a * f + c * d) * X 1 +
      C (b * e) * (X 0 * X 0) + C (b * f + c * e) * (X 0 * X 1) + C (c * f) * (X 1 * X 1) := by
    simp only [map_add, map_mul]; ring
  rw [hexp]
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) = 0 := by
    rw [MvPolynomial.coeff_X]; simp [Finsupp.single_eq_single_iff]
  have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) = 1 := by
    rw [MvPolynomial.coeff_X]; simp
  have hc : (C (a * d) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 1) = 0 := by
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_XX_single, h1, h0, hc,
    mul_zero, mul_one, add_zero, zero_add]

private lemma coeff_x1_lin2 {R : Type*} [CommRing R] (a b c d e f : R) :
    ((C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2)) *
     (C d + C e * X (0 : Fin 2) + C f * X (1 : Fin 2))).coeff (Finsupp.single 1 1) =
    a * f + c * d := by
  have hexp :
      (C a + C b * X (0 : Fin 2) + C c * X (1 : Fin 2)) *
      (C d + C e * X (0 : Fin 2) + C f * X (1 : Fin 2)) =
      C (a * d) + C (a * e + b * d) * X 0 + C (a * f + c * d) * X 1 +
      C (b * e) * (X 0 * X 0) + C (b * f + c * e) * (X 0 * X 1) + C (c * f) * (X 1 * X 1) := by
    simp only [map_add, map_mul]; ring
  rw [hexp]
  have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 1 1) = 0 := by
    rw [MvPolynomial.coeff_X]; simp [Finsupp.single_eq_single_iff]
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 1 1) = 1 := by
    rw [MvPolynomial.coeff_X]; simp
  have hc : (C (a * d) : MvPolynomial (Fin 2) R).coeff (Finsupp.single 1 1) = 0 := by
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, coeff_XX_single, h0, h1, hc,
    mul_zero, mul_one, add_zero, zero_add]

set_option maxHeartbeats 400000 in
/-- Helper: restrict a `LinearForm8` to the 7 free variables on `H_a`, `H_b`, or `H_c`
    and read off its `x`, `y`, `s = x₄`, and `y₄` parts. -/
def extract_3a (F : Width5Factorization K ⟨![1, 1, 0, 0], 0⟩) : PureXData K true := by
  let P0x : Matrix (Fin 3) (Fin 5) (Fin 2 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).α 0 - (F.A i.castSucc r).α 1, (F.A i.castSucc r).α 2]
  let P0y : Matrix (Fin 3) (Fin 5) (Fin 3 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).β 0, (F.A i.castSucc r).β 1, (F.A i.castSucc r).β 2]
  let Q0x : Matrix (Fin 5) (Fin 3) (Fin 2 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).α 0 - (F.B r l.castSucc).α 1, (F.B r l.castSucc).α 2]
  let Q0y : Matrix (Fin 5) (Fin 3) (Fin 3 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).β 0, (F.B r l.castSucc).β 1, (F.B r l.castSucc).β 2]
  let α0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.A 3 r).α 0 - (F.A 3 r).α 1, (F.A 3 r).α 2]
  let α0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.A 3 r).β 0, (F.A 3 r).β 1, (F.A 3 r).β 2]
  let β0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.B r 3).α 0 - (F.B r 3).α 1, (F.B r 3).α 2]
  let β0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.B r 3).β 0, (F.B r 3).β 1, (F.B r 3).β 2]
  let Ps  : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).α 3
  let Py4 : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).β 3
  let Qs  : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).α 3
  let Qy4 : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).β 3
  let ev7 : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 2) (R5 K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* R5 K))
      ![C (x5 K 0), -C (x5 K 0), C (x5 K 1), X 0, C (y5 K 0), C (y5 K 1), C (y5 K 2), X 1]
  have hev_ell : ev7 (LinearForm8.mk ![1, 1, 0, 0] 0).toPoly = 0 := by
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four]
  have hev_lin : ∀ (ℓ : LinearForm8 K),
      ev7 ℓ.toPoly = C (linX ![ℓ.α 0 - ℓ.α 1, ℓ.α 2] + linY ![ℓ.β 0, ℓ.β 1, ℓ.β 2]) +
        C (C (ℓ.α 3)) * X 0 + C (C (ℓ.β 3)) * X 1 := by
    intro ℓ
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four, linX, linY]; ring
  have hev_rel : ∀ i l : Fin 4,
      ev7 (T_mat (X8 K) (Y8 K) i l) = ∑ r : Fin 5, ev7 (F.A i r).toPoly * ev7 (F.B r l).toPoly := by
    intro i l
    rcases F.factor_mod_ell i l with ⟨q, hq⟩
    have h := congrArg ev7 hq
    simp only [map_sub, map_sum, map_mul, hev_ell, zero_mul] at h
    exact sub_eq_zero.mp h
  refine ⟨P0x, P0y, Q0x, Q0y, α0x, α0y, β0x, β0y, Ps, Py4, Qs, Qy4, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc l.castSucc)
    have hT0 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four]
    rw [hT0] at h
    rw [MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_zero_lin2] at h
    simpa [Matrix.mul_apply, P0x, P0y, Q0x, Q0y] using h.symm
  · funext i
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc 3)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc 3)).coeff 0 = w5 K true i := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw] at h
    rw [MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.map_apply, P0x, P0y, β0x, β0y, Matrix.of_apply] using h.symm
  · funext l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel 3 l.castSucc)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) 3 l.castSucc)).coeff 0 = w5 K true l := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw] at h
    rw [MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.vecMul, dotProduct, Matrix.add_apply,
      Matrix.map_apply, Q0x, Q0y, α0x, α0y, Matrix.of_apply] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 1 1))
      (hev_rel i.castSucc l.castSucc)
    have hTy4 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 1 1) =
        My4_5 K true i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, My4_5, M_y4, xFull,
          coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
    rw [hTy4, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x1_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Py4, Qy4] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 0 1))
      (hev_rel i.castSucc l.castSucc)
    have hTs : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 0 1) =
        Mx4_5 K i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, Mx4_5, M_x4,
          coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
    rw [hTs, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x0_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Ps, Qs] using h.symm

set_option maxHeartbeats 400000 in
/-- Extract `PureXData K false` from Case 3b (`ℓ_b = x₁ + x₂ + x₃`, i.e., `x₃ = -x₁ - x₂`). -/
def extract_3b (F : Width5Factorization K ⟨![1, 1, 1, 0], 0⟩) : PureXData K false := by
  let P0x : Matrix (Fin 3) (Fin 5) (Fin 2 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).α 0 - (F.A i.castSucc r).α 2,
                           (F.A i.castSucc r).α 1 - (F.A i.castSucc r).α 2]
  let P0y : Matrix (Fin 3) (Fin 5) (Fin 3 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).β 0, (F.A i.castSucc r).β 1, (F.A i.castSucc r).β 2]
  let Q0x : Matrix (Fin 5) (Fin 3) (Fin 2 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).α 0 - (F.B r l.castSucc).α 2,
                           (F.B r l.castSucc).α 1 - (F.B r l.castSucc).α 2]
  let Q0y : Matrix (Fin 5) (Fin 3) (Fin 3 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).β 0, (F.B r l.castSucc).β 1, (F.B r l.castSucc).β 2]
  let α0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.A 3 r).α 0 - (F.A 3 r).α 2, (F.A 3 r).α 1 - (F.A 3 r).α 2]
  let α0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.A 3 r).β 0, (F.A 3 r).β 1, (F.A 3 r).β 2]
  let β0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.B r 3).α 0 - (F.B r 3).α 2, (F.B r 3).α 1 - (F.B r 3).α 2]
  let β0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.B r 3).β 0, (F.B r 3).β 1, (F.B r 3).β 2]
  let Ps  : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).α 3
  let Py4 : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).β 3
  let Qs  : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).α 3
  let Qy4 : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).β 3
  let ev7 : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 2) (R5 K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* R5 K))
      ![C (x5 K 0), C (x5 K 1), -C (x5 K 0) - C (x5 K 1), X 0, C (y5 K 0), C (y5 K 1), C (y5 K 2), X 1]
  have hev_ell : ev7 (LinearForm8.mk ![1, 1, 1, 0] 0).toPoly = 0 := by
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four]
  have hev_lin : ∀ (ℓ : LinearForm8 K),
      ev7 ℓ.toPoly = C (linX ![ℓ.α 0 - ℓ.α 2, ℓ.α 1 - ℓ.α 2] + linY ![ℓ.β 0, ℓ.β 1, ℓ.β 2]) +
        C (C (ℓ.α 3)) * X 0 + C (C (ℓ.β 3)) * X 1 := by
    intro ℓ
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four, linX, linY]; ring
  have hev_rel : ∀ i l : Fin 4,
      ev7 (T_mat (X8 K) (Y8 K) i l) = ∑ r : Fin 5, ev7 (F.A i r).toPoly * ev7 (F.B r l).toPoly := by
    intro i l
    rcases F.factor_mod_ell i l with ⟨q, hq⟩
    have h := congrArg ev7 hq
    simp only [map_sub, map_sum, map_mul, hev_ell, zero_mul] at h
    exact sub_eq_zero.mp h
  refine ⟨P0x, P0y, Q0x, Q0y, α0x, α0y, β0x, β0y, Ps, Py4, Qs, Qy4, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc l.castSucc)
    have hT0 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four]
    rw [hT0, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_zero_lin2] at h
    simpa [Matrix.mul_apply, P0x, P0y, Q0x, Q0y] using h.symm
  · funext i
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc 3)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc 3)).coeff 0 = w5 K false i := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw, MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.map_apply, P0x, P0y, β0x, β0y, Matrix.of_apply] using h.symm
  · funext l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel 3 l.castSucc)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) 3 l.castSucc)).coeff 0 = w5 K false l := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw, MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.vecMul, dotProduct, Matrix.add_apply,
      Matrix.map_apply, Q0x, Q0y, α0x, α0y, Matrix.of_apply] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 1 1))
      (hev_rel i.castSucc l.castSucc)
    have hTy4 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 1 1) =
        My4_5 K false i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, My4_5, M_y4, xFull,
          sub_mul, coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff]
    rw [hTy4, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x1_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Py4, Qy4] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 0 1))
      (hev_rel i.castSucc l.castSucc)
    have hTs : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 0 1) =
        Mx4_5 K i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, Mx4_5, M_x4,
          sub_mul, coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff]
    rw [hTs, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x0_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Ps, Qs] using h.symm

set_option maxHeartbeats 400000 in
/-- Extract `PureXData K false` from Case 3c (`ℓ_c = x₁ + x₂ + x₃ + x₄`, i.e., `x₃ = -x₁ - x₂ - x₄`). -/
def extract_3c (F : Width5Factorization K ⟨![1, 1, 1, 1], 0⟩) : PureXData K false := by
  let P0x : Matrix (Fin 3) (Fin 5) (Fin 2 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).α 0 - (F.A i.castSucc r).α 2,
                           (F.A i.castSucc r).α 1 - (F.A i.castSucc r).α 2]
  let P0y : Matrix (Fin 3) (Fin 5) (Fin 3 → K) :=
    Matrix.of fun i r => ![(F.A i.castSucc r).β 0, (F.A i.castSucc r).β 1, (F.A i.castSucc r).β 2]
  let Q0x : Matrix (Fin 5) (Fin 3) (Fin 2 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).α 0 - (F.B r l.castSucc).α 2,
                           (F.B r l.castSucc).α 1 - (F.B r l.castSucc).α 2]
  let Q0y : Matrix (Fin 5) (Fin 3) (Fin 3 → K) :=
    Matrix.of fun r l => ![(F.B r l.castSucc).β 0, (F.B r l.castSucc).β 1, (F.B r l.castSucc).β 2]
  let α0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.A 3 r).α 0 - (F.A 3 r).α 2, (F.A 3 r).α 1 - (F.A 3 r).α 2]
  let α0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.A 3 r).β 0, (F.A 3 r).β 1, (F.A 3 r).β 2]
  let β0x : Fin 5 → (Fin 2 → K) := fun r => ![(F.B r 3).α 0 - (F.B r 3).α 2, (F.B r 3).α 1 - (F.B r 3).α 2]
  let β0y : Fin 5 → (Fin 3 → K) := fun r => ![(F.B r 3).β 0, (F.B r 3).β 1, (F.B r 3).β 2]
  let Ps  : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).α 3 - (F.A i.castSucc r).α 2
  let Py4 : Matrix (Fin 3) (Fin 5) K := Matrix.of fun i r => (F.A i.castSucc r).β 3
  let Qs  : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).α 3 - (F.B r l.castSucc).α 2
  let Qy4 : Matrix (Fin 5) (Fin 3) K := Matrix.of fun r l => (F.B r l.castSucc).β 3
  let ev7 : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 2) (R5 K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* R5 K))
      ![C (x5 K 0), C (x5 K 1), -C (x5 K 0) - C (x5 K 1) - X 0, X 0, C (y5 K 0), C (y5 K 1), C (y5 K 2), X 1]
  have hev_ell : ev7 (LinearForm8.mk ![1, 1, 1, 1] 0).toPoly = 0 := by
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four]; ring
  have hev_lin : ∀ (ℓ : LinearForm8 K),
      ev7 ℓ.toPoly = C (linX ![ℓ.α 0 - ℓ.α 2, ℓ.α 1 - ℓ.α 2] + linY ![ℓ.β 0, ℓ.β 1, ℓ.β 2]) +
        C (C (ℓ.α 3 - ℓ.α 2)) * X 0 + C (C (ℓ.β 3)) * X 1 := by
    intro ℓ
    simp [ev7, LinearForm8.toPoly, X8, Y8, idxX, idxY, Fin.sum_univ_four, linX, linY]; ring
  have hev_rel : ∀ i l : Fin 4,
      ev7 (T_mat (X8 K) (Y8 K) i l) = ∑ r : Fin 5, ev7 (F.A i r).toPoly * ev7 (F.B r l).toPoly := by
    intro i l
    rcases F.factor_mod_ell i l with ⟨q, hq⟩
    have h := congrArg ev7 hq
    simp only [map_sub, map_sum, map_mul, hev_ell, zero_mul] at h
    exact sub_eq_zero.mp h
  refine ⟨P0x, P0y, Q0x, Q0y, α0x, α0y, β0x, β0y, Ps, Py4, Qs, Qy4, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc l.castSucc)
    have hT0 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four]
    rw [hT0, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_zero_lin2] at h
    simpa [Matrix.mul_apply, P0x, P0y, Q0x, Q0y] using h.symm
  · funext i
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel i.castSucc 3)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc 3)).coeff 0 = w5 K false i := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases i <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw, MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.map_apply, P0x, P0y, β0x, β0y, Matrix.of_apply] using h.symm
  · funext l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff 0) (hev_rel 3 l.castSucc)
    have hTw : (ev7 (T_mat (X8 K) (Y8 K) 3 l.castSucc)).coeff 0 = w5 K false l := by
      rw [← MvPolynomial.constantCoeff_eq]
      fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, w5, w_vec, xFull] <;> ring
    rw [hTw, MvPolynomial.coeff_sum] at h
    simpa only [hev_lin, coeff_zero_lin2, Matrix.vecMul, dotProduct, Matrix.add_apply,
      Matrix.map_apply, Q0x, Q0y, α0x, α0y, Matrix.of_apply] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 1 1))
      (hev_rel i.castSucc l.castSucc)
    have hTy4 : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 1 1) =
        My4_5 K false i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, My4_5, M_y4, xFull,
          sub_mul, coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff, coeff_XX_single]
    rw [hTy4, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x1_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Py4, Qy4] using h.symm
  · apply Matrix.ext; intro i l
    have h := congrArg (fun p : MvPolynomial (Fin 2) (R5 K) => p.coeff (Finsupp.single 0 1))
      (hev_rel i.castSucc l.castSucc)
    have hTs : (ev7 (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc)).coeff (Finsupp.single 0 1) =
        Mx4_5 K i l := by
      fin_cases i <;> fin_cases l <;>
        simp [ev7, T_mat, X8, Y8, idxX, idxY, Fin.sum_univ_four, Mx4_5, M_x4,
          sub_mul, coeff_neg_C_mul, coeff_X_mul_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          Finsupp.single_eq_single_iff, coeff_XX_single]
    rw [hTs, MvPolynomial.coeff_sum] at h
    simp only [hev_lin, coeff_x0_lin2] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa [Finset.sum_add_distrib, P0x, P0y, Q0x, Q0y, Ps, Qs] using h.symm

/-! ### Step 3: Syzygy Structure of `w5` on `V₄ ∩ H` -/

/-- Embed `K[x₀, x₁]` into `R5 K`. -/
def embedX : MvPolynomial (Fin 2) K →ₐ[K] R5 K :=
  MvPolynomial.aeval (x5 K)

/-- Embed `K[y₀, y₁, y₂]` into `R5 K`. -/
def embedY : MvPolynomial (Fin 3) K →ₐ[K] R5 K :=
  MvPolynomial.aeval (y5 K)

lemma embedX_injective : Function.Injective (embedX (K := K)) := by
  let proj : R5 K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun m => if h : m.val < 2 then X ⟨m.val, h⟩ else 0
  have hleft : ∀ p, proj (embedX p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [proj, embedX]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases m <;> simp [proj, embedX, x5]
  exact Function.LeftInverse.injective hleft

lemma embedY_injective : Function.Injective (embedY (K := K)) := by
  let proj : R5 K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval fun m => if h : 2 ≤ m.val then X ⟨m.val - 2, by omega⟩ else 0
  have hleft : ∀ p, proj (embedY p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [proj, embedY]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases m <;> simp [proj, embedY, y5]
  exact Function.LeftInverse.injective hleft

/-- Extract the coefficient of `y5 j` in `f * y5 0 + g * y5 1 + h * y5 2 = 0`
    when `f, g, h` are pure-`x` polynomials. -/
lemma pureX_linear_in_y_eq_zero {f g h : MvPolynomial (Fin 2) K}
    (heq : embedX f * y5 K 0 + embedX g * y5 K 1 + embedX h * y5 K 2 = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 := by
  let ev (j : Fin 3) : R5 K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval fun m =>
      if hm : m.val < 2 then X ⟨m.val, hm⟩
      else if m.val = j.val + 2 then 1 else 0
  have hkill : ∀ (j : Fin 3) (p : MvPolynomial (Fin 2) K), ev j (embedX p) = p := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev, embedX]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases m <;> simp [ev, embedX, x5]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrArg (ev 0) heq
    simp only [map_add, map_mul, map_zero, hkill 0] at h0
    simpa [ev, y5] using h0
  · have h1 := congrArg (ev 1) heq
    simp only [map_add, map_mul, map_zero, hkill 1] at h1
    simpa [ev, y5] using h1
  · have h2 := congrArg (ev 2) heq
    simp only [map_add, map_mul, map_zero, hkill 2] at h2
    simpa [ev, y5] using h2

/-- `w5` has NO nonzero pure-`x` syzygy of any degree (requires `2 ≠ 0` in Cases 3b/3c). -/
theorem w5_no_pureX_syz (h2 : (2 : K) ≠ 0) (is3a : Bool)
    (c : Fin 3 → MvPolynomial (Fin 2) K)
    (hsyz : (fun i => embedX (c i)) ⬝ᵥ w5 K is3a = 0) : c = 0 := by
  cases is3a
  · -- Cases 3b/3c: w = (-x0 y1 + x1 (y2 - y1), x0 (y2 - y0) - x1 y0, x0 y1 + x1 y0)
    have hlin : embedX (-(c 1 * X 0) - c 1 * X 1 + c 2 * X 1) * y5 K 0 +
        embedX (-(c 0 * X 0) - c 0 * X 1 + c 2 * X 0) * y5 K 1 +
        embedX (c 0 * X 1 + c 1 * X 0) * y5 K 2 = 0 := by
      rw [← hsyz]
      simp only [dotProduct, Fin.sum_univ_three, w5, w_vec, xFull, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, embedX, MvPolynomial.aeval_X]
      ring
    obtain ⟨hy0, hy1, hy2⟩ := pureX_linear_in_y_eq_zero hlin
    -- From `hy2`: `c 0 * X 1 + c 1 * X 0 = 0`, and from `hy0, hy1`:
    -- `X 0 * hy0 - X 1 * hy1` eliminates `c 2`!
    -- Even simpler: compute `2 * X 0 * (X 0 + X 1) * c 0`:
    -- Actually `c 2 * X 1 = c 1 * (X 0 + X 1)` and `c 2 * X 0 = c 0 * (X 0 + X 1)`!
    -- Multiply `hy2` by `(X 0 + X 1)`: `c 0 * (X 0 + X 1) * X 1 + c 1 * (X 0 + X 1) * X 0 = 0`
    -- = `c 2 * X 0 * X 1 + c 2 * X 1 * X 0 = 2 * X 0 * X 1 * c 2 = 0`!
    have hc2_mul : C (2 : K) * X 0 * X 1 * c 2 = 0 := by
      have h2eq : C (2 : K) = (2 : MvPolynomial (Fin 2) K) := map_ofNat C 2
      rw [h2eq]
      linear_combination (X 0 + X 1) * hy2 + X 0 * hy0 + X 1 * hy1
    have h2X0X1 : (C (2 : K) * X 0 * X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using (MvPolynomial.C_injective (Fin 2) K).ne h2)
        (MvPolynomial.X_ne_zero 0)) (MvPolynomial.X_ne_zero 1)
    have hc2 : c 2 = 0 := (mul_eq_zero.mp hc2_mul).resolve_left h2X0X1
    rw [hc2, zero_mul, add_zero] at hy0 hy1
    have hX01 : (X 0 + X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) h
      simp at this
    have hc0 : c 0 = 0 := by
      have h : (X 0 + X 1) * c 0 = 0 := by linear_combination -hy1
      exact (mul_eq_zero.mp h).resolve_left hX01
    have hc1 : c 1 = 0 := by
      have h : (X 0 + X 1) * c 1 = 0 := by linear_combination -hy0
      exact (mul_eq_zero.mp h).resolve_left hX01
    funext i; fin_cases i <;> assumption
  · -- Case 3a: w = (-x0 y2 + x1 y1, x0 y2 + x1 y0, x0 (y1 - y0))
    have hlin : embedX (c 1 * X 1 - c 2 * X 0) * y5 K 0 +
        embedX (c 0 * X 1 + c 2 * X 0) * y5 K 1 +
        embedX ((-c 0 + c 1) * X 0) * y5 K 2 = 0 := by
      rw [← hsyz]
      simp only [dotProduct, Fin.sum_univ_three, w5, w_vec, xFull, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, embedX, MvPolynomial.aeval_X]
      ring
    obtain ⟨hy0, hy1, hy2⟩ := pureX_linear_in_y_eq_zero hlin
    have hc01 : c 0 = c 1 := by
      have h : -c 0 + c 1 = 0 := (mul_eq_zero.mp hy2).resolve_right (MvPolynomial.X_ne_zero 0)
      linear_combination -h
    have hc1_mul : C (2 : K) * X 1 * c 1 = 0 := by
      have h2eq : C (2 : K) = (2 : MvPolynomial (Fin 2) K) := map_ofNat C 2
      rw [h2eq]
      rw [hc01] at hy1
      linear_combination hy0 + hy1
    have h2X1 : (C (2 : K) * X 1 : MvPolynomial (Fin 2) K) ≠ 0 :=
      mul_ne_zero (by simpa using (MvPolynomial.C_injective (Fin 2) K).ne h2) (MvPolynomial.X_ne_zero 1)
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1_mul).resolve_left h2X1
    have hc0 : c 0 = 0 := hc01.trans hc1
    rw [hc1, zero_mul, zero_sub, neg_eq_zero] at hy0
    have hc2 : c 2 = 0 := (mul_eq_zero.mp hy0).resolve_right (MvPolynomial.X_ne_zero 0)
    funext i; fin_cases i <;> assumption

/-- Extract the coefficient of `x5 0` and `x5 1` in `embedY f * x5 0 + embedY g * x5 1 = 0`. -/
lemma pureY_linear_in_x_eq_zero {f g : MvPolynomial (Fin 3) K}
    (heq : embedY f * x5 K 0 + embedY g * x5 K 1 = 0) : f = 0 ∧ g = 0 := by
  let ev (j : Fin 2) : R5 K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval fun m =>
      if hm : 2 ≤ m.val then X ⟨m.val - 2, by omega⟩
      else if m.val = j.val then 1 else 0
  have hkill : ∀ (j : Fin 2) (p : MvPolynomial (Fin 3) K), ev j (embedY p) = p := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev, embedY]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases m <;> simp [ev, embedY, y5]
  constructor
  · have h0 := congrArg (ev 0) heq
    simp only [map_add, map_mul, map_zero, hkill 0] at h0
    simpa [ev, x5] using h0
  · have h1 := congrArg (ev 1) heq
    simp only [map_add, map_mul, map_zero, hkill 1] at h1
    simpa [ev, x5] using h1

/-- `w5` has no nonzero degree-1 pure-`y` syzygy (for both Case 3a and Cases 3b/3c). -/
theorem w5_pureY_syz_deg1_zero (h2 : (2 : K) ≠ 0) (is3a : Bool)
    (a : Fin 3 → Fin 3 → K)
    (hsyz : (fun i => linY (a i)) ⬝ᵥ w5 K is3a = 0) : a = 0 := by
  let c : Fin 3 → MvPolynomial (Fin 3) K := fun i => lin3 (a i)
  have hlinY : ∀ i, linY (a i) = embedY (c i) := fun i => by
    simp [linY, c, lin3, embedY]
  have hdot : (fun i => embedY (c i)) ⬝ᵥ (My5 K is3a *ᵥ x5 K) = 0 := by
    rw [← w5_eq_My5_mulVec]
    simpa [hlinY] using hsyz
  cases is3a
  · -- Cases 3b/3c: My5 false = M_yb (y5 K)
    have hxlin : embedY (c 0 * (-X 1) + c 1 * (X 2 - X 0) + c 2 * X 1) * x5 K 0 +
        embedY (c 0 * (X 2 - X 1) + c 1 * (-X 0) + c 2 * X 0) * x5 K 1 = 0 := by
      rw [← hdot]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, My5, M_yb, embedY]
      ring
    obtain ⟨hx0, hx1⟩ := pureY_linear_in_x_eq_zero hxlin
    have h0exp :
        monomial (deg3 2 0 0) (-a 1 0) +
        monomial (deg3 0 2 0) (a 2 1 - a 0 1) +
        monomial (deg3 0 0 2) (a 1 2) +
        monomial (deg3 1 1 0) (-a 0 0 - a 1 1 + a 2 0) +
        monomial (deg3 1 0 1) (a 1 0 - a 1 2) +
        monomial (deg3 0 1 1) (-a 0 2 + a 1 1 + a 2 2) = 0 := by
      rw [← hx0]; simp [c, lin3, monomial_deg3]; ring
    have h1exp :
        monomial (deg3 2 0 0) (a 2 0 - a 1 0) +
        monomial (deg3 0 2 0) (-a 0 1) +
        monomial (deg3 0 0 2) (a 0 2) +
        monomial (deg3 1 1 0) (-a 0 0 - a 1 1 + a 2 1) +
        monomial (deg3 1 0 1) (a 0 0 - a 1 2 + a 2 2) +
        monomial (deg3 0 1 1) (a 0 1 - a 0 2) = 0 := by
      rw [← hx1]; simp [c, lin3, monomial_deg3]; ring
    have ha10 : a 1 0 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h0exp)
    have ha12 : a 1 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 2)) h0exp
    have ha01 : a 0 1 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h1exp)
    have ha02 : a 0 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 2)) h1exp
    have ha21 : a 2 1 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 0 2 0)) h0exp
      simpa [deg3_eq_iff, ha01] using h
    have ha20 : a 2 0 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 2 0 0)) h1exp
      simpa [deg3_eq_iff, ha10] using h
    have heq1 : -a 0 0 - a 1 1 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 1 1 0)) h0exp
      simpa [deg3_eq_iff, ha20] using h
    have heq2 : a 1 1 + a 2 2 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 0 1 1)) h0exp
      simpa [deg3_eq_iff, ha02] using h
    have heq3 : a 0 0 + a 2 2 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 1 0 1)) h1exp
      simpa [deg3_eq_iff, ha12] using h
    have h2a22 : (2 : K) * a 2 2 = 0 := by linear_combination heq1 + heq2 + heq3
    have ha22 : a 2 2 = 0 := (mul_eq_zero.mp h2a22).resolve_left h2
    have ha11 : a 1 1 = 0 := by linear_combination heq2 - ha22
    have ha00 : a 0 0 = 0 := by linear_combination heq3 - ha22
    funext i j; fin_cases i <;> fin_cases j <;> assumption
  · -- Case 3a: My5 true = M_ya (y5 K)
    have hxlin : embedY (c 0 * (-X 2) + c 1 * X 2 + c 2 * (X 1 - X 0)) * x5 K 0 +
        embedY (c 0 * X 1 + c 1 * X 0) * x5 K 1 = 0 := by
      rw [← hdot]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, My5, M_ya, embedY]
      ring
    obtain ⟨hx0, hx1⟩ := pureY_linear_in_x_eq_zero hxlin
    have h0exp :
        monomial (deg3 2 0 0) (-a 2 0) +
        monomial (deg3 0 2 0) (a 2 1) +
        monomial (deg3 0 0 2) (a 1 2 - a 0 2) +
        monomial (deg3 1 1 0) (a 2 0 - a 2 1) +
        monomial (deg3 1 0 1) (-a 0 0 + a 1 0 - a 2 2) +
        monomial (deg3 0 1 1) (-a 0 1 + a 1 1 + a 2 2) = 0 := by
      rw [← hx0]; simp [c, lin3, monomial_deg3]; ring
    have h1exp :
        monomial (deg3 2 0 0) (a 1 0) +
        monomial (deg3 0 2 0) (a 0 1) +
        monomial (deg3 1 1 0) (a 0 0 + a 1 1) +
        monomial (deg3 1 0 1) (a 1 2) +
        monomial (deg3 0 1 1) (a 0 2) = 0 := by
      rw [← hx1]; simp [c, lin3, monomial_deg3]; ring
    have ha20 : a 2 0 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h0exp)
    have ha21 : a 2 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h0exp
    have ha10 : a 1 0 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 0)) h1exp
    have ha01 : a 0 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 0)) h1exp
    have ha12 : a 1 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 0 1)) h1exp
    have ha02 : a 0 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 1 1)) h1exp
    have heq1 : a 0 0 + a 1 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 0)) h1exp
    have heq2 : -a 0 0 - a 2 2 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 1 0 1)) h0exp
      simpa [deg3_eq_iff, ha10] using h
    have heq3 : a 1 1 + a 2 2 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 0 1 1)) h0exp
      simpa [deg3_eq_iff, ha01] using h
    have h2a11 : (2 : K) * a 1 1 = 0 := by linear_combination heq1 + heq2 + heq3
    have ha11 : a 1 1 = 0 := (mul_eq_zero.mp h2a11).resolve_left h2
    have ha00 : a 0 0 = 0 := by linear_combination heq1 - ha11
    have ha22 : a 2 2 = 0 := by linear_combination heq3 - ha11
    funext i j; fin_cases i <;> fin_cases j <;> assumption

/-- A homogeneous degree-2 polynomial in `K[y₀, y₁, y₂]` given by its 6 coefficients:
    `(y₀², y₁², y₂², y₀y₁, y₀y₂, y₁y₂)`. -/
def quad3 (q : Fin 6 → K) : MvPolynomial (Fin 3) K :=
  C (q 0) * X 0 ^ 2 + C (q 1) * X 1 ^ 2 + C (q 2) * X 2 ^ 2 +
  C (q 3) * X 0 * X 1 + C (q 4) * X 0 * X 2 + C (q 5) * X 1 * X 2

set_option maxHeartbeats 800000 in
/-- Every homogeneous degree-2 pure-`y` syzygy of `w5` is a scalar multiple of `eta5`. -/
theorem w5_pureY_syz_deg2_span (h2 : (2 : K) ≠ 0) (is3a : Bool)
    (q : Fin 3 → Fin 6 → K)
    (hsyz : (fun i => embedY (quad3 (q i))) ⬝ᵥ w5 K is3a = 0) :
    ∃ lam : K, ∀ i : Fin 3, embedY (quad3 (q i)) = C lam * eta5 K is3a i := by
  let c : Fin 3 → MvPolynomial (Fin 3) K := fun i => quad3 (q i)
  have hdot : (fun i => embedY (c i)) ⬝ᵥ (My5 K is3a *ᵥ x5 K) = 0 := by
    rw [← w5_eq_My5_mulVec]; exact hsyz
  cases is3a
  · -- Cases 3b/3c: `eta_b = ![y0 (y2 - y0 + y1), y1 (y0 + y2 - y1), y2 (y0 + y1 - y2)]`
    have hxlin : embedY (c 0 * (-X 1) + c 1 * (X 2 - X 0) + c 2 * X 1) * x5 K 0 +
        embedY (c 0 * (X 2 - X 1) + c 1 * (-X 0) + c 2 * X 0) * x5 K 1 = 0 := by
      rw [← hdot]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, My5, M_yb, embedY]
      ring
    obtain ⟨hx0, hx1⟩ := pureY_linear_in_x_eq_zero hxlin
    have h0exp :
        monomial (deg3 3 0 0) (-q 1 0) +
        monomial (deg3 0 3 0) (q 2 1 - q 0 1) +
        monomial (deg3 0 0 3) (q 1 2) +
        monomial (deg3 2 1 0) (-q 0 0 - q 1 3 + q 2 0) +
        monomial (deg3 1 2 0) (-q 0 3 - q 1 1 + q 2 3) +
        monomial (deg3 2 0 1) (q 1 0 - q 1 4) +
        monomial (deg3 1 0 2) (q 1 4 - q 1 2) +
        monomial (deg3 0 2 1) (-q 0 5 + q 1 1 + q 2 5) +
        monomial (deg3 0 1 2) (-q 0 2 + q 1 5 + q 2 2) +
        monomial (deg3 1 1 1) (-q 0 4 + q 1 3 - q 1 5 + q 2 4) = 0 := by
      rw [← hx0]; simp [c, quad3, monomial_deg3]; ring
    have h1exp :
        monomial (deg3 3 0 0) (q 2 0 - q 1 0) +
        monomial (deg3 0 3 0) (-q 0 1) +
        monomial (deg3 0 0 3) (q 0 2) +
        monomial (deg3 2 1 0) (-q 0 0 - q 1 3 + q 2 3) +
        monomial (deg3 1 2 0) (-q 0 3 - q 1 1 + q 2 1) +
        monomial (deg3 2 0 1) (q 0 0 - q 1 4 + q 2 4) +
        monomial (deg3 1 0 2) (q 0 4 - q 1 2 + q 2 2) +
        monomial (deg3 0 2 1) (q 0 1 - q 0 5) +
        monomial (deg3 0 1 2) (q 0 5 - q 0 2) +
        monomial (deg3 1 1 1) (q 0 3 - q 0 4 - q 1 5 + q 2 5) = 0 := by
      rw [← hx1]; simp [c, quad3, monomial_deg3]; ring
    have hq10 : q 1 0 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 3 0 0)) h0exp)
    have hq12 : q 1 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 3)) h0exp
    have hq01 : q 0 1 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 3 0)) h1exp)
    have hq02 : q 0 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 0 3)) h1exp
    have hq21 : q 2 1 = 0 := by simpa [deg3_eq_iff, hq01] using congrArg (fun p => p.coeff (deg3 0 3 0)) h0exp
    have hq20 : q 2 0 = 0 := by simpa [deg3_eq_iff, hq10] using congrArg (fun p => p.coeff (deg3 3 0 0)) h1exp
    have hq14 : q 1 4 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 2 0 1)) h0exp
      simpa [deg3_eq_iff, hq10] using h
    have hq05 : q 0 5 = 0 := by
      have h := congrArg (fun p => p.coeff (deg3 0 2 1)) h1exp
      simpa [deg3_eq_iff, hq01] using h
    have e210_0 : -q 0 0 - q 1 3 = 0 := by simpa [deg3_eq_iff, hq20] using congrArg (fun p => p.coeff (deg3 2 1 0)) h0exp
    have e120_1 : -q 0 3 - q 1 1 = 0 := by simpa [deg3_eq_iff, hq21] using congrArg (fun p => p.coeff (deg3 1 2 0)) h1exp
    have e210_1 : -q 0 0 - q 1 3 + q 2 3 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 1 0)) h1exp
    have hq23 : q 2 3 = 0 := by linear_combination e210_1 - e210_0
    have e120_0 : -q 0 3 - q 1 1 = 0 := by simpa [deg3_eq_iff, hq23] using congrArg (fun p => p.coeff (deg3 1 2 0)) h0exp
    have e201_1 : q 0 0 + q 2 4 = 0 := by simpa [deg3_eq_iff, hq14] using congrArg (fun p => p.coeff (deg3 2 0 1)) h1exp
    have e102_1 : q 0 4 + q 2 2 = 0 := by simpa [deg3_eq_iff, hq12] using congrArg (fun p => p.coeff (deg3 1 0 2)) h1exp
    have e021_0 : q 1 1 + q 2 5 = 0 := by simpa [deg3_eq_iff, hq05] using congrArg (fun p => p.coeff (deg3 0 2 1)) h0exp
    have e012_0 : q 1 5 + q 2 2 = 0 := by simpa [deg3_eq_iff, hq02] using congrArg (fun p => p.coeff (deg3 0 1 2)) h0exp
    have e111_0 : -q 0 4 + q 1 3 - q 1 5 + q 2 4 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 1)) h0exp
    have e111_1 : q 0 3 - q 0 4 - q 1 5 + q 2 5 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 1)) h1exp
    -- Now let `lam := -q 2 2`:
    -- From `e102_1`: `q 0 4 = lam`, from `e012_0`: `q 1 5 = lam`.
    -- From `e111_0 + e210_0 + e201_1`: `q 1 3 = -q 0 0 = q 2 4`, so `e111_0` gives `2 * q 2 4 = 2 * lam` → `q 2 4 = lam`!
    -- From `e111_1 + e120_1 + e021_0`: `q 0 3 = -q 1 1 = q 2 5`, so `e111_1` gives `2 * q 2 5 = 2 * lam` → `q 2 5 = lam`!
    set lam : K := -q 2 2
    have hq22 : q 2 2 = -lam := by ring
    have hq04 : q 0 4 = lam := by linear_combination e102_1
    have hq15 : q 1 5 = lam := by linear_combination e012_0
    have hq24 : q 2 4 = lam := by
      have h : (2 : K) * (q 2 4 - lam) = 0 := by linear_combination e111_0 + e210_0 + e201_1 + e102_1 + e012_0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
    have hq00 : q 0 0 = -lam := by linear_combination e201_1 - hq24
    have hq13 : q 1 3 = lam := by linear_combination -e210_0 - hq00
    have hq25 : q 2 5 = lam := by
      have h : (2 : K) * (q 2 5 - lam) = 0 := by linear_combination e111_1 + e120_1 + e021_0 + e102_1 + e012_0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
    have hq11 : q 1 1 = -lam := by linear_combination e021_0 - hq25
    have hq03 : q 0 3 = lam := by linear_combination -e120_1 - hq11
    refine ⟨lam, fun i => ?_⟩
    fin_cases i
    · simp [quad3, eta5, eta_b, embedY, hq00, hq01, hq02, hq03, hq04, hq05]; ring
    · simp [quad3, eta5, eta_b, embedY, hq10, hq11, hq12, hq13, hq14, hq15]; ring
    · simp [quad3, eta5, eta_b, embedY, hq20, hq21, hq22, hq23, hq24, hq25]; ring
  · -- Case 3a: `eta_a = ![y0 (y0 - y1), y1 (y1 - y0), -y2 (y0 + y1)]`
    have hxlin : embedY (c 0 * (-X 2) + c 1 * X 2 + c 2 * (X 1 - X 0)) * x5 K 0 +
        embedY (c 0 * X 1 + c 1 * X 0) * x5 K 1 = 0 := by
      rw [← hdot]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, My5, M_ya, embedY]
      ring
    obtain ⟨hx0, hx1⟩ := pureY_linear_in_x_eq_zero hxlin
    have h0exp :
        monomial (deg3 3 0 0) (-q 2 0) +
        monomial (deg3 0 3 0) (q 2 1) +
        monomial (deg3 0 0 3) (q 1 2 - q 0 2) +
        monomial (deg3 2 1 0) (q 2 0 - q 2 3) +
        monomial (deg3 1 2 0) (q 2 3 - q 2 1) +
        monomial (deg3 2 0 1) (-q 0 0 + q 1 0 - q 2 4) +
        monomial (deg3 1 0 2) (-q 0 4 + q 1 4 - q 2 2) +
        monomial (deg3 0 2 1) (-q 0 1 + q 1 1 + q 2 5) +
        monomial (deg3 0 1 2) (-q 0 5 + q 1 5 + q 2 2) +
        monomial (deg3 1 1 1) (-q 0 3 + q 1 3 + q 2 4 - q 2 5) = 0 := by
      rw [← hx0]; simp [c, quad3, monomial_deg3]; ring
    have h1exp :
        monomial (deg3 3 0 0) (q 1 0) +
        monomial (deg3 0 3 0) (q 0 1) +
        monomial (deg3 2 1 0) (q 0 0 + q 1 3) +
        monomial (deg3 1 2 0) (q 0 3 + q 1 1) +
        monomial (deg3 2 0 1) (q 1 4) +
        monomial (deg3 1 0 2) (q 1 2) +
        monomial (deg3 0 2 1) (q 0 5) +
        monomial (deg3 0 1 2) (q 0 2) +
        monomial (deg3 1 1 1) (q 0 4 + q 1 5) = 0 := by
      rw [← hx1]; simp [c, quad3, monomial_deg3]; ring
    have hq20 : q 2 0 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 3 0 0)) h0exp)
    have hq21 : q 2 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 3 0)) h0exp
    have hq23 : q 2 3 = 0 := neg_eq_zero.mp (by simpa [deg3_eq_iff, hq20] using congrArg (fun p => p.coeff (deg3 2 1 0)) h0exp)
    have hq10 : q 1 0 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 3 0 0)) h1exp
    have hq01 : q 0 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 3 0)) h1exp
    have hq14 : q 1 4 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 0 1)) h1exp
    have hq12 : q 1 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 0 2)) h1exp
    have hq05 : q 0 5 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 2 1)) h1exp
    have hq02 : q 0 2 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 0 1 2)) h1exp
    have e102 : -q 0 4 - q 2 2 = 0 := by simpa [deg3_eq_iff, hq14] using congrArg (fun p => p.coeff (deg3 1 0 2)) h0exp
    have e012 : q 1 5 + q 2 2 = 0 := by simpa [deg3_eq_iff, hq05] using congrArg (fun p => p.coeff (deg3 0 1 2)) h0exp
    have e111_1 : q 0 4 + q 1 5 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 1)) h1exp
    have hq22 : q 2 2 = 0 := by
      have h : (2 : K) * q 2 2 = 0 := by linear_combination e012 - e102 - e111_1
      exact (mul_eq_zero.mp h).resolve_left h2
    have hq04 : q 0 4 = 0 := by linear_combination -e102 - hq22
    have hq15 : q 1 5 = 0 := by linear_combination e012 - hq22
    have e201 : -q 0 0 - q 2 4 = 0 := by simpa [deg3_eq_iff, hq10] using congrArg (fun p => p.coeff (deg3 2 0 1)) h0exp
    have e021 : q 1 1 + q 2 5 = 0 := by simpa [deg3_eq_iff, hq01] using congrArg (fun p => p.coeff (deg3 0 2 1)) h0exp
    have e210 : q 0 0 + q 1 3 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 2 1 0)) h1exp
    have e120 : q 0 3 + q 1 1 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 2 0)) h1exp
    have e111_0 : -q 0 3 + q 1 3 + q 2 4 - q 2 5 = 0 := by simpa [deg3_eq_iff] using congrArg (fun p => p.coeff (deg3 1 1 1)) h0exp
    -- `q 2 4 = -q 0 0 = q 1 3`, `q 2 5 = -q 1 1 = q 0 3`, so `e111_0` gives `2*(q 1 3 - q 0 3) = 0` → `q 1 3 = q 0 3`!
    set lam : K := q 0 0
    have hq24 : q 2 4 = -lam := by linear_combination -e201
    have hq13 : q 1 3 = -lam := by linear_combination e210
    have hq03 : q 0 3 = -lam := by
      have h : (2 : K) * (q 0 3 + lam) = 0 := by linear_combination -e111_0 + hq13 + hq24 - e021 + e120
      linear_combination (mul_eq_zero.mp h).resolve_left h2
    have hq11 : q 1 1 = lam := by linear_combination e120 - hq03
    have hq25 : q 2 5 = -lam := by linear_combination e021 - hq11
    refine ⟨lam, fun i => ?_⟩
    fin_cases i
    · simp [quad3, eta5, eta_a, embedY, hq01, hq02, hq03, hq04, hq05]; ring
    · simp [quad3, eta5, eta_a, embedY, hq10, hq11, hq12, hq13, hq14, hq15]; ring
    · simp [quad3, eta5, eta_a, embedY, hq20, hq21, hq22, hq23, hq24, hq25]; ring

/-- Split a polynomial identity `f_21 + f_12 = 0` where `f_21` has bidegree `(2, 1)` and
    `f_12` has bidegree `(1, 2)` in `(x5; y5)` into `f_21 = 0 ∧ f_12 = 0`. -/
lemma bideg_21_12_split {ax : Fin 3 → Fin 2 → K} {ay : Fin 3 → Fin 3 → K} {is3a : Bool}
    (h : (fun i => linX (ax i) + linY (ay i)) ⬝ᵥ w5 K is3a = 0) :
    (fun i => linX (ax i)) ⬝ᵥ w5 K is3a = 0 ∧ (fun i => linY (ay i)) ⬝ᵥ w5 K is3a = 0 := by
  let sc : R5 K →+* Polynomial (R5 K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : K →+* R5 K)) (fun m : Fin 5 =>
      if m.val < 2 then Polynomial.C (X m) * Polynomial.X else Polynomial.C (X m))
  have hsc_linX : ∀ a : Fin 2 → K, sc (linX a) = Polynomial.C (linX a) * Polynomial.X := fun a => by
    simp [sc, linX, x5]; ring
  have hsc_linY : ∀ b : Fin 3 → K, sc (linY b) = Polynomial.C (linY b) := fun b => by
    simp [sc, linY, y5]
  have hsc_w5 : ∀ i : Fin 3, sc (w5 K is3a i) = Polynomial.C (w5 K is3a i) * Polynomial.X := fun i => by
    cases is3a <;> fin_cases i <;>
      simp [sc, w5, w_vec, xFull, x5, y5] <;> ring
  have hsc := congrArg sc h
  have hexp : sc ((fun i => linX (ax i) + linY (ay i)) ⬝ᵥ w5 K is3a) =
      Polynomial.C ((fun i => linX (ax i)) ⬝ᵥ w5 K is3a) * Polynomial.X ^ 2 +
      Polynomial.C ((fun i => linY (ay i)) ⬝ᵥ w5 K is3a) * Polynomial.X := by
    simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, hsc_linX, hsc_linY, hsc_w5]
    ring
  rw [hexp, map_zero] at hsc
  constructor
  · have hc2 := congrArg (fun p : Polynomial (R5 K) => p.coeff 2) hsc
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X] using hc2
  · have hc1 := congrArg (fun p : Polynomial (R5 K) => p.coeff 1) hsc
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X] using hc1

/-- `w5` has NO nonzero degree-1 syzygy (for both Case 3a and Cases 3b/3c). -/
theorem w5_no_deg1_syz (h2 : (2 : K) ≠ 0) (is3a : Bool)
    (ax : Fin 3 → Fin 2 → K) (ay : Fin 3 → Fin 3 → K)
    (hsyz : (fun i => linX (ax i) + linY (ay i)) ⬝ᵥ w5 K is3a = 0) :
    ax = 0 ∧ ay = 0 := by
  obtain ⟨hx, hy⟩ := bideg_21_12_split hsyz
  have hax : ax = 0 := by
    let cx : Fin 3 → MvPolynomial (Fin 2) K := fun i => C (ax i 0) * X 0 + C (ax i 1) * X 1
    have hcx : (fun i => embedX (cx i)) ⬝ᵥ w5 K is3a = 0 := by
      simpa [cx, embedX, linX] using hx
    have hcx0 := w5_no_pureX_syz h2 is3a cx hcx
    funext i j
    have hi := congrFun hcx0 i
    fin_cases j
    · have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 0 1)) hi
      simpa [cx, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] using this
    · have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 1 1)) hi
      simpa [cx, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] using this
  exact ⟨hax, w5_pureY_syz_deg1_zero h2 is3a ay hy⟩

end

end PureXSetup

end Perm4TheoremC
