import Mathlib
import Perm4.S1.PartB_PureX_Setup

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PureXRank

noncomputable section

variable {K : Type*} [Field K]

/-! ### Bidegree Splitting for `PureXData` -/

/-- Ring hom scaling `x5 0, x5 1` by `Polynomial.X` and leaving `y5 0, y5 1, y5 2` fixed. -/
def scaleX (K : Type*) [CommRing K] : R5 K →+* Polynomial (R5 K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : K →+* R5 K)) (fun m : Fin 5 =>
    if m.val < 2 then Polynomial.C (X m) * Polynomial.X else Polynomial.C (X m))

lemma scaleX_C (c : K) : scaleX K (C c) = Polynomial.C (C c) := by
  simp [scaleX]

lemma scaleX_linX (a : Fin 2 → K) : scaleX K (linX a) = Polynomial.C (linX a) * Polynomial.X := by
  simp [scaleX, linX, x5]; ring

lemma scaleX_linY (b : Fin 3 → K) : scaleX K (linY b) = Polynomial.C (linY b) := by
  simp [scaleX, linY, y5]

lemma scaleX_w5 (is3a : Bool) (i : Fin 3) :
    scaleX K (w5 K is3a i) = Polynomial.C (w5 K is3a i) * Polynomial.X := by
  cases is3a <;> fin_cases i <;> simp [scaleX, w5, w_vec, xFull, x5, y5] <;> ring

lemma scaleX_My4 (is3a : Bool) (i j : Fin 3) :
    scaleX K (My4_5 K is3a i j) = Polynomial.C (My4_5 K is3a i j) * Polynomial.X := by
  cases is3a <;> fin_cases i <;> fin_cases j <;>
    simp [scaleX, My4_5, M_y4, xFull, x5] <;> ring

lemma scaleX_Mx4 (i j : Fin 3) :
    scaleX K (Mx4_5 K i j) = Polynomial.C (Mx4_5 K i j) := by
  fin_cases i <;> fin_cases j <;> simp [scaleX, Mx4_5, M_x4, y5]

lemma scaleX_embedX (p : MvPolynomial (Fin 2) K) :
    (∀ d, (scaleX K (embedX p)).coeff d =
      if d = 0 then (MvPolynomial.constantCoeff p |> C) else (scaleX K (embedX p)).coeff d) := by
  intro d; split_ifs with h
  · subst h
    induction p using MvPolynomial.induction_on with
    | C a => simp [scaleX, embedX]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [scaleX, embedX, x5, map_mul, Polynomial.coeff_mul_X]
  · rfl

lemma linX_eq_zero_iff (a : Fin 2 → K) : linX a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i; fin_cases i
    · have := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0] : Fin 5 → K)) h
      simpa [linX, x5] using this
    · have := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 0] : Fin 5 → K)) h
      simpa [linX, x5] using this
  · rintro rfl; simp [linX]

lemma linY_eq_zero_iff (b : Fin 3 → K) : linY b = 0 ↔ b = 0 := by
  constructor
  · intro h
    funext i; fin_cases i
    · have := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 0] : Fin 5 → K)) h
      simpa [linY, y5] using this
    · have := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 0] : Fin 5 → K)) h
      simpa [linY, y5] using this
    · have := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1] : Fin 5 → K)) h
      simpa [linY, y5] using this
  · rintro rfl; simp [linY]

lemma bideg_10_01_split {a : Fin 2 → K} {b : Fin 3 → K}
    (h : linX a + linY b = 0) : linX a = 0 ∧ linY b = 0 := by
  have hs := congrArg (scaleX K) h
  rw [map_add, scaleX_linX, scaleX_linY, map_zero] at hs
  constructor
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 1) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] using this
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 0) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] using this

lemma bideg_20_11_02_split {f20 f11 f02 : R5 K}
    (h20 : scaleX K f20 = Polynomial.C f20 * Polynomial.X ^ 2)
    (h11 : scaleX K f11 = Polynomial.C f11 * Polynomial.X)
    (h02 : scaleX K f02 = Polynomial.C f02)
    (hsum : f20 + f11 + f02 = 0) :
    f20 = 0 ∧ f11 = 0 ∧ f02 = 0 := by
  have hs := congrArg (scaleX K) hsum
  rw [map_add, map_add, h20, h11, h02, map_zero] at hs
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 2) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 1) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 0) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using this

lemma bideg_10_01_split_poly {f10 f01 : R5 K}
    (h10 : scaleX K f10 = Polynomial.C f10 * Polynomial.X)
    (h01 : scaleX K f01 = Polynomial.C f01)
    (hsum : f10 + f01 = 0) :
    f10 = 0 ∧ f01 = 0 := by
  have hs := congrArg (scaleX K) hsum
  rw [map_add, h10, h01, map_zero] at hs
  constructor
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 1) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] using this
  · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 0) hs
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X] using this

namespace PureXData

variable {is3a : Bool} (D : PureXData K is3a)

def P0xMat : Matrix (Fin 3) (Fin 5) (R5 K) := D.P0x.map linX
def P0yMat : Matrix (Fin 3) (Fin 5) (R5 K) := D.P0y.map linY
def Q0xMat : Matrix (Fin 5) (Fin 3) (R5 K) := D.Q0x.map linX
def Q0yMat : Matrix (Fin 5) (Fin 3) (R5 K) := D.Q0y.map linY
def α0xVec : Fin 5 → R5 K := fun r => linX (D.α0x r)
def α0yVec : Fin 5 → R5 K := fun r => linY (D.α0y r)
def β0xVec : Fin 5 → R5 K := fun r => linX (D.β0x r)
def β0yVec : Fin 5 → R5 K := fun r => linY (D.β0y r)

lemma P0Mat_eq : D.P0Mat = D.P0xMat + D.P0yMat := rfl
lemma Q0Mat_eq : D.Q0Mat = D.Q0xMat + D.Q0yMat := rfl

lemma hPQ_split :
    D.P0xMat * D.Q0xMat = 0 ∧
    D.P0xMat * D.Q0yMat + D.P0yMat * D.Q0xMat = 0 ∧
    D.P0yMat * D.Q0yMat = 0 := by
  have hentry : ∀ i j : Fin 3,
      (D.P0xMat * D.Q0xMat) i j = 0 ∧
      (D.P0xMat * D.Q0yMat + D.P0yMat * D.Q0xMat) i j = 0 ∧
      (D.P0yMat * D.Q0yMat) i j = 0 := by
    intro i j
    have hij : (D.P0xMat * D.Q0xMat) i j +
        (D.P0xMat * D.Q0yMat + D.P0yMat * D.Q0xMat) i j +
        (D.P0yMat * D.Q0yMat) i j = 0 := by
      have h := congrFun (congrFun D.hPQ i) j
      rw [Matrix.mul_apply] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, P0xMat, P0yMat, Q0xMat, Q0yMat] at h ⊢
      rw [← h]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine bideg_20_11_02_split ?_ ?_ ?_ hij
    · simp only [Matrix.mul_apply, P0xMat, Q0xMat, Matrix.map_apply, map_sum, map_mul, scaleX_linX]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [Matrix.add_apply, Matrix.mul_apply, P0xMat, P0yMat, Q0xMat, Q0yMat,
        Matrix.map_apply, map_add, map_sum, map_mul, scaleX_linX, scaleX_linY]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ => by ring)
        (Finset.sum_congr rfl fun k _ => by ring)
    · simp only [Matrix.mul_apply, P0yMat, Q0yMat, Matrix.map_apply, map_sum, map_mul, scaleX_linY]
  exact ⟨Matrix.ext fun i j => (hentry i j).1,
         Matrix.ext fun i j => (hentry i j).2.1,
         Matrix.ext fun i j => (hentry i j).2.2⟩

lemma hPβ_split :
    D.P0xMat *ᵥ D.β0xVec = 0 ∧
    D.P0xMat *ᵥ D.β0yVec + D.P0yMat *ᵥ D.β0xVec = w5 K is3a ∧
    D.P0yMat *ᵥ D.β0yVec = 0 := by
  have hentry : ∀ i : Fin 3,
      (D.P0xMat *ᵥ D.β0xVec) i = 0 ∧
      (D.P0xMat *ᵥ D.β0yVec + D.P0yMat *ᵥ D.β0xVec) i - w5 K is3a i = 0 ∧
      (D.P0yMat *ᵥ D.β0yVec) i = 0 := by
    intro i
    have hi : (D.P0xMat *ᵥ D.β0xVec) i +
        ((D.P0xMat *ᵥ D.β0yVec + D.P0yMat *ᵥ D.β0xVec) i - w5 K is3a i) +
        (D.P0yMat *ᵥ D.β0yVec) i = 0 := by
      have h := congrFun D.hPβ i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply, P0xMat, P0yMat,
        β0xVec, β0yVec] at h ⊢
      rw [← h]
      have : (∑ k : Fin 5, (D.P0x.map linX i k + D.P0y.map linY i k) * (linX (D.β0x k) + linY (D.β0y k))) =
          (∑ k : Fin 5, D.P0x.map linX i k * linX (D.β0x k)) +
          ((∑ k : Fin 5, D.P0x.map linX i k * linY (D.β0y k)) +
           (∑ k : Fin 5, D.P0y.map linY i k * linX (D.β0x k))) +
          (∑ k : Fin 5, D.P0y.map linY i k * linY (D.β0y k)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination -this
    refine bideg_20_11_02_split ?_ ?_ ?_ hi
    · simp only [Matrix.mulVec, dotProduct, P0xMat, β0xVec, Matrix.map_apply, map_sum, map_mul, scaleX_linX]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P0xMat, P0yMat, β0xVec, β0yVec,
        Matrix.map_apply, map_sub, map_add, map_sum, map_mul, scaleX_linX, scaleX_linY, scaleX_w5]
      rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ => by ring)
          (Finset.sum_congr rfl fun k _ => by ring))
        rfl
    · simp only [Matrix.mulVec, dotProduct, P0yMat, β0yVec, Matrix.map_apply, map_sum, map_mul, scaleX_linY]
  exact ⟨funext fun i => (hentry i).1,
         funext fun i => sub_eq_zero.mp (hentry i).2.1,
         funext fun i => (hentry i).2.2⟩

lemma hαQ_split :
    D.α0xVec ᵥ* D.Q0xMat = 0 ∧
    D.α0xVec ᵥ* D.Q0yMat + D.α0yVec ᵥ* D.Q0xMat = w5 K is3a ∧
    D.α0yVec ᵥ* D.Q0yMat = 0 := by
  have hentry : ∀ j : Fin 3,
      (D.α0xVec ᵥ* D.Q0xMat) j = 0 ∧
      (D.α0xVec ᵥ* D.Q0yMat + D.α0yVec ᵥ* D.Q0xMat) j - w5 K is3a j = 0 ∧
      (D.α0yVec ᵥ* D.Q0yMat) j = 0 := by
    intro j
    have hj : (D.α0xVec ᵥ* D.Q0xMat) j +
        ((D.α0xVec ᵥ* D.Q0yMat + D.α0yVec ᵥ* D.Q0xMat) j - w5 K is3a j) +
        (D.α0yVec ᵥ* D.Q0yMat) j = 0 := by
      have h := congrFun D.hαQ j
      simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.add_apply, Q0xMat, Q0yMat,
        α0xVec, α0yVec] at h ⊢
      rw [← h]
      have : (∑ k : Fin 5, (linX (D.α0x k) + linY (D.α0y k)) * (D.Q0x.map linX k j + D.Q0y.map linY k j)) =
          (∑ k : Fin 5, linX (D.α0x k) * D.Q0x.map linX k j) +
          ((∑ k : Fin 5, linX (D.α0x k) * D.Q0y.map linY k j) +
           (∑ k : Fin 5, linY (D.α0y k) * D.Q0x.map linX k j)) +
          (∑ k : Fin 5, linY (D.α0y k) * D.Q0y.map linY k j) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination -this
    refine bideg_20_11_02_split ?_ ?_ ?_ hj
    · simp only [Matrix.vecMul, dotProduct, Q0xMat, α0xVec, Matrix.map_apply, map_sum, map_mul, scaleX_linX]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Q0xMat, Q0yMat, α0xVec, α0yVec,
        Matrix.map_apply, map_sub, map_add, map_sum, map_mul, scaleX_linX, scaleX_linY, scaleX_w5]
      rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ => by ring)
          (Finset.sum_congr rfl fun k _ => by ring))
        rfl
    · simp only [Matrix.vecMul, dotProduct, Q0yMat, α0yVec, Matrix.map_apply, map_sum, map_mul, scaleX_linY]
  exact ⟨funext fun j => (hentry j).1,
         funext fun j => sub_eq_zero.mp (hentry j).2.1,
         funext fun j => (hentry j).2.2⟩

lemma hLy4_split :
    D.P0xMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0xMat = My4_5 K is3a ∧
    D.P0yMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0yMat = 0 := by
  have hentry : ∀ i j : Fin 3,
      (D.P0xMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0xMat) i j - My4_5 K is3a i j = 0 ∧
      (D.P0yMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0yMat) i j = 0 := by
    intro i j
    have hij : ((D.P0xMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0xMat) i j - My4_5 K is3a i j) +
        (D.P0yMat * D.Qy4.map (C : K → R5 K) + D.Py4.map (C : K → R5 K) * D.Q0yMat) i j = 0 := by
      have h := congrFun (congrFun D.hLy4 i) j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, P0xMat, P0yMat, Q0xMat, Q0yMat] at h ⊢
      have : ((∑ k : Fin 5, (D.P0x.map linX i k + D.P0y.map linY i k) * D.Qy4.map (C : K → R5 K) k j) +
              (∑ k : Fin 5, D.Py4.map (C : K → R5 K) i k * (D.Q0x.map linX k j + D.Q0y.map linY k j))) =
          ((∑ k : Fin 5, D.P0x.map linX i k * D.Qy4.map (C : K → R5 K) k j) +
           (∑ k : Fin 5, D.Py4.map (C : K → R5 K) i k * D.Q0x.map linX k j)) +
          ((∑ k : Fin 5, D.P0y.map linY i k * D.Qy4.map (C : K → R5 K) k j) +
           (∑ k : Fin 5, D.Py4.map (C : K → R5 K) i k * D.Q0y.map linY k j)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination h - this
    refine bideg_10_01_split_poly ?_ ?_ hij
    · simp only [Matrix.add_apply, Matrix.mul_apply, P0xMat, Q0xMat, Matrix.map_apply,
        map_sub, map_add, map_sum, map_mul, scaleX_linX, scaleX_C, scaleX_My4]
      rw [sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· - ·)
        (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun k _ => by ring)
          (Finset.sum_congr rfl fun k _ => by ring))
        rfl
    · simp only [Matrix.add_apply, Matrix.mul_apply, P0yMat, Q0yMat, Matrix.map_apply,
        map_add, map_sum, map_mul, scaleX_linY, scaleX_C]
  exact ⟨Matrix.ext fun i j => sub_eq_zero.mp (hentry i j).1,
         Matrix.ext fun i j => (hentry i j).2⟩

lemma hLs_split :
    D.P0xMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0xMat = 0 ∧
    D.P0yMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0yMat = Mx4_5 K := by
  have hentry : ∀ i j : Fin 3,
      (D.P0xMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0xMat) i j = 0 ∧
      (D.P0yMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0yMat) i j - Mx4_5 K i j = 0 := by
    intro i j
    have hij : (D.P0xMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0xMat) i j +
        ((D.P0yMat * D.Qs.map (C : K → R5 K) + D.Ps.map (C : K → R5 K) * D.Q0yMat) i j - Mx4_5 K i j) = 0 := by
      have h := congrFun (congrFun D.hLs i) j
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, P0xMat, P0yMat, Q0xMat, Q0yMat] at h ⊢
      have : ((∑ k : Fin 5, (D.P0x.map linX i k + D.P0y.map linY i k) * D.Qs.map (C : K → R5 K) k j) +
              (∑ k : Fin 5, D.Ps.map (C : K → R5 K) i k * (D.Q0x.map linX k j + D.Q0y.map linY k j))) =
          ((∑ k : Fin 5, D.P0x.map linX i k * D.Qs.map (C : K → R5 K) k j) +
           (∑ k : Fin 5, D.Ps.map (C : K → R5 K) i k * D.Q0x.map linX k j)) +
          ((∑ k : Fin 5, D.P0y.map linY i k * D.Qs.map (C : K → R5 K) k j) +
           (∑ k : Fin 5, D.Ps.map (C : K → R5 K) i k * D.Q0y.map linY k j)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linear_combination h - this
    refine bideg_10_01_split_poly ?_ ?_ hij
    · simp only [Matrix.add_apply, Matrix.mul_apply, P0xMat, Q0xMat, Matrix.map_apply,
        map_add, map_sum, map_mul, scaleX_linX, scaleX_C]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ => by ring)
        (Finset.sum_congr rfl fun k _ => by ring)
    · simp only [Matrix.add_apply, Matrix.mul_apply, P0yMat, Q0yMat, Matrix.map_apply,
        map_sub, map_add, map_sum, map_mul, scaleX_linY, scaleX_C, scaleX_Mx4]
  exact ⟨Matrix.ext fun i j => (hentry i j).1,
         Matrix.ext fun i j => sub_eq_zero.mp (hentry i j).2⟩

/-- `GL₅(K)` basis change `P ↦ P * G`, `Q ↦ Ginv * Q` on `PureXData`. -/
def changeBasis (G Ginv : Matrix (Fin 5) (Fin 5) K)
    (hG : G * Ginv = 1) : PureXData K is3a where
  P0x := Matrix.of fun i r m => ∑ k : Fin 5, D.P0x i k m * G k r
  P0y := Matrix.of fun i r m => ∑ k : Fin 5, D.P0y i k m * G k r
  Q0x := Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0x k l m
  Q0y := Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0y k l m
  α0x := fun r m => ∑ k : Fin 5, D.α0x k m * G k r
  α0y := fun r m => ∑ k : Fin 5, D.α0y k m * G k r
  β0x := fun r m => ∑ k : Fin 5, Ginv r k * D.β0x k m
  β0y := fun r m => ∑ k : Fin 5, Ginv r k * D.β0y k m
  Ps  := D.Ps * G
  Py4 := D.Py4 * G
  Qs  := Ginv * D.Qs
  Qy4 := Ginv * D.Qy4
  hPQ := by
    have hP : (Matrix.of fun i r m => ∑ k : Fin 5, D.P0x i k m * G k r).map linX +
              (Matrix.of fun i r m => ∑ k : Fin 5, D.P0y i k m * G k r).map linY =
              (D.P0x.map linX + D.P0y.map linY) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ : (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0x k l m).map linX +
              (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0y k l m).map linY =
              Ginv.map (C : K → R5 K) * (D.Q0x.map linX + D.Q0y.map linY) := by
      apply Matrix.ext; intro r l
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hGG : G.map (C : K → R5 K) * Ginv.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun hG i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hP, hQ, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map _), hGG, Matrix.one_mul, D.hPQ]
  hPβ := by
    have hP : (Matrix.of fun i r m => ∑ k : Fin 5, D.P0x i k m * G k r).map linX +
              (Matrix.of fun i r m => ∑ k : Fin 5, D.P0y i k m * G k r).map linY =
              (D.P0x.map linX + D.P0y.map linY) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hβ : (fun r => linX (fun m => ∑ k : Fin 5, Ginv r k * D.β0x k m) +
                        linY (fun m => ∑ k : Fin 5, Ginv r k * D.β0y k m)) =
              Ginv.map (C : K → R5 K) *ᵥ (fun r => linX (D.β0x r) + linY (D.β0y r)) := by
      funext r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hGG : G.map (C : K → R5 K) * Ginv.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun hG i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hP, hβ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hGG, Matrix.mul_one, D.hPβ]
  hαQ := by
    have hQ : (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0x k l m).map linX +
              (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0y k l m).map linY =
              Ginv.map (C : K → R5 K) * (D.Q0x.map linX + D.Q0y.map linY) := by
      apply Matrix.ext; intro r l
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hα : (fun r => linX (fun m => ∑ k : Fin 5, D.α0x k m * G k r) +
                        linY (fun m => ∑ k : Fin 5, D.α0y k m * G k r)) =
              (fun r => linX (D.α0x r) + linY (D.α0y r)) ᵥ* G.map (C : K → R5 K) := by
      funext r
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hGG : G.map (C : K → R5 K) * Ginv.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun hG i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hα, hQ, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hGG, Matrix.one_mul, D.hαQ]
  hLy4 := by
    have hP : (Matrix.of fun i r m => ∑ k : Fin 5, D.P0x i k m * G k r).map linX +
              (Matrix.of fun i r m => ∑ k : Fin 5, D.P0y i k m * G k r).map linY =
              (D.P0x.map linX + D.P0y.map linY) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ : (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0x k l m).map linX +
              (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0y k l m).map linY =
              Ginv.map (C : K → R5 K) * (D.Q0x.map linX + D.Q0y.map linY) := by
      apply Matrix.ext; intro r l
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hGG : G.map (C : K → R5 K) * Ginv.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun hG i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hQy : (Ginv * D.Qy4).map (C : K → R5 K) = Ginv.map (C : K → R5 K) * D.Qy4.map (C : K → R5 K) := by
      apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp [Matrix.mul_apply, map_sum, map_mul]
    have hPy : (D.Py4 * G).map (C : K → R5 K) = D.Py4.map (C : K → R5 K) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hP, hQ, hQy, hPy, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map _), hGG, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (G.map _), hGG, Matrix.one_mul, D.hLy4]
  hLs := by
    have hP : (Matrix.of fun i r m => ∑ k : Fin 5, D.P0x i k m * G k r).map linX +
              (Matrix.of fun i r m => ∑ k : Fin 5, D.P0y i k m * G k r).map linY =
              (D.P0x.map linX + D.P0y.map linY) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i r
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hQ : (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0x k l m).map linX +
              (Matrix.of fun r l m => ∑ k : Fin 5, Ginv r k * D.Q0y k l m).map linY =
              Ginv.map (C : K → R5 K) * (D.Q0x.map linX + D.Q0y.map linY) := by
      apply Matrix.ext; intro r l
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, linX, linY,
        map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hGG : G.map (C : K → R5 K) * Ginv.map (C : K → R5 K) = 1 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Matrix.map_apply, ← map_mul, ← map_sum]
      have h1 := congrFun (congrFun hG i) j
      rw [Matrix.mul_apply] at h1; rw [h1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hQs : (Ginv * D.Qs).map (C : K → R5 K) = Ginv.map (C : K → R5 K) * D.Qs.map (C : K → R5 K) := by
      apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp [Matrix.mul_apply, map_sum, map_mul]
    have hPs : (D.Ps * G).map (C : K → R5 K) = D.Ps.map (C : K → R5 K) * G.map (C : K → R5 K) := by
      apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hP, hQ, hQs, hPs, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map _), hGG, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (G.map _), hGG, Matrix.one_mul, D.hLs]

end PureXData

/-! ### Key Algebraic Identities for `eta5`, `My5`, and `My4_5` -/

lemma eta5_linIndep (is3a : Bool) (u : Fin 3 → K)
    (h : (fun i => C (u i)) ⬝ᵥ eta5 K is3a = 0) : u = 0 := by
  have he : embedY (dotProduct (if is3a then eta_a_id (yVar K) else eta_b_id (yVar K)) (fun i => C (u i))) = 0 := by
    rw [← h]
    cases is3a <;>
      simp [embedY, dotProduct, eta5, eta_a, eta_b, eta_a_id, eta_b_id, yVar, Fin.sum_univ_three] <;> ring
  have h0 : dotProduct (if is3a then eta_a_id (yVar K) else eta_b_id (yVar K)) (fun i => C (u i)) = 0 :=
    embedY_injective (by simpa using he)
  by_contra hu
  cases is3a
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have := (eta_b_u_not_target_monomial u hu 0).1
    simp only [map_zero, zero_mul] at this
    exact this h0
  · simp only [↓reduceIte] at h0
    have := (eta_a_u_not_target_monomial u hu 0).1
    simp only [map_zero, zero_mul] at this
    exact this h0

/-- `(y5 K ᵥ* My5 K is3a)` has `K`-linearly independent entries (requires `2 ≠ 0`). -/
lemma yVec_vecMul_My5_linIndep (h2 : (2 : K) ≠ 0) (is3a : Bool) (c : Fin 2 → K)
    (h : C (c 0) * ((y5 K ᵥ* My5 K is3a) 0) + C (c 1) * ((y5 K ᵥ* My5 K is3a) 1) = 0) :
    c = 0 := by
  cases is3a
  · -- Cases 3b/3c: (2 y1 (y2 - y0), 2 y0 (y2 - y1))
    have hc0 : c 0 = 0 := by
      have hev := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1] : Fin 5 → K)) h
      simp [My5, M_yb, Matrix.vecMul, dotProduct, Fin.sum_univ_three, y5] at hev
      rcases hev with h0 | h0
      · exact h0
      · exact absurd (by linear_combination h0 : (2 : K) = 0) h2
    have hc1 : c 1 = 0 := by
      have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 0, 1] : Fin 5 → K)) h
      simp [My5, M_yb, Matrix.vecMul, dotProduct, Fin.sum_univ_three, y5] at hev
      rcases hev with h0 | h0
      · exact h0
      · exact absurd (by linear_combination h0 : (2 : K) = 0) h2
    funext i; fin_cases i <;> assumption
  · -- Case 3a: (2 y2 (y1 - y0), 2 y0 y1)
    have hc0 : c 0 = 0 := by
      have hev := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1] : Fin 5 → K)) h
      simp [My5, M_ya, Matrix.vecMul, dotProduct, Fin.sum_univ_three, y5] at hev
      rcases hev with h0 | h0
      · exact h0
      · exact absurd (by linear_combination h0 : (2 : K) = 0) h2
    have hc1 : c 1 = 0 := by
      have hev := congrArg (MvPolynomial.eval (![0, 0, 1, 1, 0] : Fin 5 → K)) h
      simp [My5, M_ya, Matrix.vecMul, dotProduct, Fin.sum_univ_three, y5] at hev
      rcases hev with h0 | h0
      · exact h0
      · exact absurd (by linear_combination h0 : (2 : K) = 0) h2
    funext i; fin_cases i <;> assumption

/-- `(eta5 · u) * linY a` can never equal `C c * (y5 0 * y5 1 * y5 2)` when `u ≠ 0` and `c ≠ 0`. -/
lemma eta5_dot_C_mul_linY_ne_y012 (is3a : Bool) (u : Fin 3 → K) (hu : u ≠ 0)
    (a : Fin 3 → K) (c : K) (hc : c ≠ 0) :
    ((fun i => C (u i)) ⬝ᵥ eta5 K is3a) * linY a ≠ C c * (y5 K 0 * y5 K 1 * y5 K 2) := by
  intro heq
  let ηu : MvPolynomial (Fin 3) K :=
    dotProduct (if is3a then eta_a_id (yVar K) else eta_b_id (yVar K)) (fun i => C (u i))
  have hemb : embedY (ηu * lin3 a) = embedY (C c * (X 0 * X 1 * X 2)) := by
    have h1 : embedY ηu = (fun i => C (u i)) ⬝ᵥ eta5 K is3a := by
      cases is3a <;>
        simp [ηu, embedY, dotProduct, eta5, eta_a, eta_b, eta_a_id, eta_b_id, yVar, Fin.sum_univ_three] <;> ring
    have h2 : embedY (lin3 a) = linY a := by simp [lin3, linY, embedY]
    rw [map_mul, h1, h2, heq]
    simp [embedY]
  have hmul : ηu * lin3 a = C c * (X 0 * X 1 * X 2) := embedY_injective hemb
  -- Evaluate at `X 0 = 0`, `X 1 = 0`, `X 2 = 0`: `lin3 a` must be a scalar multiple of one `X k`!
  -- Because `X 0`, `X 1`, `X 2` are prime in `MvPolynomial (Fin 3) K`, `lin3 a` divides `X 0 * X 1 * X 2`
  -- and has total degree 1, so `lin3 a` must have at least two zero coefficients!
  have ha_ne : lin3 a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul
    have := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → K)) hmul
    simp at this; exact hc this.symm
  -- If `a i ≠ 0` and `a j ≠ 0` for `i ≠ j`, then `lin3 a` is irreducible and does not divide `X 0`, `X 1`, or `X 2`:
  have hsingle : (a 1 = 0 ∧ a 2 = 0) ∨ (a 0 = 0 ∧ a 2 = 0) ∨ (a 0 = 0 ∧ a 1 = 0) := by
    -- Suppose not: then at least two of `a 0, a 1, a 2` are nonzero.
    -- In fact, `X k` is prime (`MvPolynomial.prime_X`), and `lin3 a ∣ X 0 * X 1 * X 2`!
    -- Even more elementary: evaluate `ηu * lin3 a = C c * X 0 * X 1 * X 2` on the 3 lines
    -- `X 0 = 0`, `X 1 = 0`, `X 2 = 0`! On `X 0 = 0`, RHS = 0, so either `X 0 ∣ ηu` or `X 0 ∣ lin3 a`!
    have hdvd_X : ∀ k : Fin 3, (X k : MvPolynomial (Fin 3) K) ∣ ηu ∨ (X k : MvPolynomial (Fin 3) K) ∣ lin3 a := by
      intro k
      have hdiv : (X k : MvPolynomial (Fin 3) K) ∣ ηu * lin3 a := by
        rw [hmul]
        fin_cases k
        · exact ⟨C c * X 1 * X 2, by change C c * (X 0 * X 1 * X 2) = X 0 * (C c * X 1 * X 2); ring⟩
        · exact ⟨C c * X 0 * X 2, by change C c * (X 0 * X 1 * X 2) = X 1 * (C c * X 0 * X 2); ring⟩
        · exact ⟨C c * X 0 * X 1, by change C c * (X 0 * X 1 * X 2) = X 2 * (C c * X 0 * X 1); ring⟩
      exact MvPolynomial.prime_X.dvd_or_dvd hdiv
    -- If `X k ∣ lin3 a`, then `a m = 0` for all `m ≠ k`!
    have hlin_dvd : ∀ k : Fin 3, (X k : MvPolynomial (Fin 3) K) ∣ lin3 a → ∀ m : Fin 3, m ≠ k → a m = 0 := by
      rintro k ⟨q, hq⟩ m hmk
      have hev := congrArg (MvPolynomial.eval (fun j : Fin 3 => if j = m then (1 : K) else 0)) hq
      fin_cases m <;> fin_cases k <;> simp [lin3] at hev hmk ⊢ <;> exact hev
    -- Can `X k ∣ ηu` for ALL `k : Fin 3`? If so, `X 0 * X 1 * X 2 ∣ ηu`, impossible since `deg ηu ≤ 2` and `ηu ≠ 0`!
    by_cases h0 : (X 0 : MvPolynomial (Fin 3) K) ∣ lin3 a
    · left; exact ⟨hlin_dvd 0 h0 1 (by decide), hlin_dvd 0 h0 2 (by decide)⟩
    · by_cases h1 : (X 1 : MvPolynomial (Fin 3) K) ∣ lin3 a
      · right; left; exact ⟨hlin_dvd 1 h1 0 (by decide), hlin_dvd 1 h1 2 (by decide)⟩
      · by_cases h2 : (X 2 : MvPolynomial (Fin 3) K) ∣ lin3 a
        · right; right; exact ⟨hlin_dvd 2 h2 0 (by decide), hlin_dvd 2 h2 1 (by decide)⟩
        · exfalso
          have d0 := (hdvd_X 0).resolve_right h0
          have d1 := (hdvd_X 1).resolve_right h1
          have d2 := (hdvd_X 2).resolve_right h2
          -- `X 0 ∣ ηu` means `ηu` vanishes at `X 0 = 0`, etc.
          -- For `ηu` (degree 2 in `y0, y1, y2`), vanishing on `y0 = 0`, `y1 = 0`, `y2 = 0` forces `ηu = 0`!
          have hη0 : ηu = 0 := by
            rcases d0 with ⟨q0, hq0⟩
            rcases d1 with ⟨q1, hq1⟩
            rcases d2 with ⟨q2, hq2⟩
            -- Evaluate at `(0, 1, 0)`, `(1, 0, 0)`, `(0, 0, 1)`, `(0, 1, 1)`, `(1, 0, 1)`, `(1, 1, 0)`:
            have ev0 : ∀ b c : K, MvPolynomial.eval ![0, b, c] ηu = 0 := fun b c => by
              rw [hq0]; simp
            have ev1 : ∀ a c : K, MvPolynomial.eval ![a, 0, c] ηu = 0 := fun a c => by
              rw [hq1]; simp
            have ev2 : ∀ a b : K, MvPolynomial.eval ![a, b, 0] ηu = 0 := fun a b => by
              rw [hq2]; simp
            cases is3a
            · -- eta_b: u0 y0(y2-y0+y1) + u1 y1(y0+y2-y1) + u2 y2(y0+y1-y2)
              have hu0 : u 0 = 0 := by
                have := ev1 1 0; simp [ηu, dotProduct, eta_b_id, yVar, Fin.sum_univ_three] at this; exact this
              have hu1 : u 1 = 0 := by
                have := ev0 1 0; simp [ηu, dotProduct, eta_b_id, yVar, Fin.sum_univ_three] at this; exact this
              have hu2 : u 2 = 0 := by
                have := ev0 0 1; simp [ηu, dotProduct, eta_b_id, yVar, Fin.sum_univ_three] at this; exact this
              simp [ηu, dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
            · -- eta_a: u0 y0(y0-y1) + u1 y1(y1-y0) - u2 y2(y0+y1)
              have hu0 : u 0 = 0 := by
                have := ev1 1 0; simp [ηu, dotProduct, eta_a_id, yVar, Fin.sum_univ_three] at this; exact this
              have hu1 : u 1 = 0 := by
                have := ev0 1 0; simp [ηu, dotProduct, eta_a_id, yVar, Fin.sum_univ_three] at this; exact this
              have hu2 : u 2 = 0 := by
                have := ev0 1 1; simp [ηu, dotProduct, eta_a_id, yVar, Fin.sum_univ_three, hu0, hu1] at this; exact this
              simp [ηu, dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
          rw [hη0, zero_mul] at hmul
          have := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → K)) hmul
          simp at this; exact hc this.symm
  -- Now `lin3 a = C (a k) * X k` with `a k ≠ 0`, so dividing `hmul` by `X k` gives `ηu = C (c / a k) * X i * X j`,
  -- contradicting `eta_a_u_not_target_monomial` / `eta_b_u_not_target_monomial`!
  rcases hsingle with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · have ha0 : a 0 ≠ 0 := fun h0 => ha_ne (by simp [lin3, h0, h1, h2])
    have hmul' : (ηu - C (c / a 0) * X 1 * X 2) * (C (a 0) * X 0) = 0 := by
      have : lin3 a = C (a 0) * X 0 := by simp [lin3, h1, h2]
      rw [this] at hmul
      have hca : (C (c / a 0) * C (a 0) : MvPolynomial (Fin 3) K) = C c := by rw [← map_mul, div_mul_cancel₀ _ ha0]
      linear_combination hmul - X 0 * X 1 * X 2 * hca
    have hηeq : ηu = C (c / a 0) * X 1 * X 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right
        (mul_ne_zero (by simpa using (MvPolynomial.C_injective (Fin 3) K).ne ha0) (MvPolynomial.X_ne_zero 0)))
    cases is3a
    · exact (eta_b_u_not_target_monomial u hu (c / a 0)).2.2 hηeq
    · exact (eta_a_u_not_target_monomial u hu (c / a 0)).2.2 hηeq
  · have ha1 : a 1 ≠ 0 := fun h1 => ha_ne (by simp [lin3, h0, h1, h2])
    have hmul' : (ηu - C (c / a 1) * X 0 * X 2) * (C (a 1) * X 1) = 0 := by
      have : lin3 a = C (a 1) * X 1 := by simp [lin3, h0, h2]
      rw [this] at hmul
      have hca : (C (c / a 1) * C (a 1) : MvPolynomial (Fin 3) K) = C c := by rw [← map_mul, div_mul_cancel₀ _ ha1]
      linear_combination hmul - X 0 * X 1 * X 2 * hca
    have hηeq : ηu = C (c / a 1) * X 0 * X 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right
        (mul_ne_zero (by simpa using (MvPolynomial.C_injective (Fin 3) K).ne ha1) (MvPolynomial.X_ne_zero 1)))
    cases is3a
    · exact (eta_b_u_not_target_monomial u hu (c / a 1)).2.1 hηeq
    · exact (eta_a_u_not_target_monomial u hu (c / a 1)).2.1 hηeq
  · have ha2 : a 2 ≠ 0 := fun h2 => ha_ne (by simp [lin3, h0, h1, h2])
    have hmul' : (ηu - C (c / a 2) * X 0 * X 1) * (C (a 2) * X 2) = 0 := by
      have : lin3 a = C (a 2) * X 2 := by simp [lin3, h0, h1]
      rw [this] at hmul
      have hca : (C (c / a 2) * C (a 2) : MvPolynomial (Fin 3) K) = C c := by rw [← map_mul, div_mul_cancel₀ _ ha2]
      linear_combination hmul - X 0 * X 1 * X 2 * hca
    have hηeq : ηu = C (c / a 2) * X 0 * X 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right
        (mul_ne_zero (by simpa using (MvPolynomial.C_injective (Fin 3) K).ne ha2) (MvPolynomial.X_ne_zero 2)))
    cases is3a
    · exact (eta_b_u_not_target_monomial u hu (c / a 2)).1 hηeq
    · exact (eta_a_u_not_target_monomial u hu (c / a 2)).1 hηeq

/-! ### Step 3: Rank Bounds (`rk P0 ≥ 2`, `rk Q0 ≥ 2`, WLOG `rk P0 = 2`) -/

lemma w5_ne_zero (is3a : Bool) : w5 K is3a ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  cases is3a
  · have := congrArg (MvPolynomial.eval (![1, 0, 0, 1, 0] : Fin 5 → K)) h2
    simp [w5, w_vec, xFull, x5, y5] at this
  · have := congrArg (MvPolynomial.eval (![1, 0, 0, 1, 0] : Fin 5 → K)) h2
    simp [w5, w_vec, xFull, x5, y5] at this

/-- `D.P0Mat` has at least one nonzero `2 × 2` minor (since otherwise `w5` has a nonzero deg-1 syzygy). -/
theorem P0_has_nonzero_2x2_minor (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a) :
    ∃ (i₁ i₂ : Fin 3) (k₁ k₂ : Fin 5),
      D.P0Mat i₁ k₁ * D.P0Mat i₂ k₂ - D.P0Mat i₁ k₂ * D.P0Mat i₂ k₁ ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Since `P0Mat *ᵥ β0Vec = w5 ≠ 0`, pick `(i0, k0)` with `P0Mat i0 k0 ≠ 0`.
  have hP0_ne : ∃ (i0 : Fin 3) (k0 : Fin 5), D.P0Mat i0 k0 ≠ 0 := by
    by_contra h0; push Not at h0
    apply w5_ne_zero (K := K) is3a
    rw [← D.hPβ]; funext i
    simp [Matrix.mulVec, dotProduct, PureXData.P0Mat] at h0 ⊢
    exact Finset.sum_eq_zero fun k _ => by rw [h0 i k, zero_mul]
  rcases hP0_ne with ⟨i0, k0, hik⟩
  -- Pick `j0 ≠ i0` and form the degree-1 syzygy `c` with `c j0 = P0Mat i0 k0`, `c i0 = -P0Mat j0 k0`.
  let j0 : Fin 3 := if i0 = 0 then 1 else 0
  have hji : j0 ≠ i0 := by fin_cases i0 <;> simp [j0]
  have hsyz_ij : D.P0Mat i0 k0 * w5 K is3a j0 - D.P0Mat j0 k0 * w5 K is3a i0 = 0 := by
    have hw_i : w5 K is3a i0 = ∑ l : Fin 5, D.P0Mat i0 l * D.β0Vec l := by
      simpa [Matrix.mulVec, dotProduct, PureXData.P0Mat, PureXData.β0Vec] using (congrFun D.hPβ i0).symm
    have hw_j : w5 K is3a j0 = ∑ l : Fin 5, D.P0Mat j0 l * D.β0Vec l := by
      simpa [Matrix.mulVec, dotProduct, PureXData.P0Mat, PureXData.β0Vec] using (congrFun D.hPβ j0).symm
    rw [hw_i, hw_j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hmin := hall i0 j0 k0 l
    linear_combination D.β0Vec l * hmin
  let ax : Fin 3 → Fin 2 → K := fun i =>
    if i = j0 then D.P0x i0 k0 else if i = i0 then -D.P0x j0 k0 else 0
  let ay : Fin 3 → Fin 3 → K := fun i =>
    if i = j0 then D.P0y i0 k0 else if i = i0 then -D.P0y j0 k0 else 0
  have hsyz : (fun i => linX (ax i) + linY (ay i)) ⬝ᵥ w5 K is3a = 0 := by
    have h1 : ∀ i : Fin 3, linX (ax i) + linY (ay i) =
        if i = j0 then D.P0Mat i0 k0 else if i = i0 then -D.P0Mat j0 k0 else 0 := by
      intro i
      by_cases hij : i = j0
      · subst hij; simp [ax, ay, PureXData.P0Mat]
      · by_cases hii : i = i0
        · subst hii; simp [ax, ay, hij, PureXData.P0Mat, linX, linY]; ring
        · simp [ax, ay, hij, hii, linX, linY]
    simp only [dotProduct, h1]
    fin_cases i0 <;> simp [j0, Fin.sum_univ_three] at hsyz_ij ⊢ <;> linear_combination hsyz_ij
  obtain ⟨hax0, hay0⟩ := w5_no_deg1_syz h2 is3a ax ay hsyz
  have hxj : D.P0x i0 k0 = 0 := by
    have := congrFun hax0 j0; simpa [ax] using this
  have hyj : D.P0y i0 k0 = 0 := by
    have := congrFun hay0 j0; simpa [ay] using this
  apply hik
  simp [PureXData.P0Mat, hxj, hyj, linX, linY]

/-- Over `F5 := FractionRing (R5 K)`, `P0 * Q0 = 0` forces either all `3×3` minors of `P0` to vanish
    or all `3×3` minors of `Q0` to vanish (this is where **width 5** is used: `3 + 3 > 5`). -/
theorem exists_all_3x3_minors_zero_P0_or_Q0 {is3a : Bool} (D : PureXData K is3a) :
    (∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0) ∨
    (∀ (k₀ k₁ k₂ : Fin 5), (D.Q0Mat.submatrix ![k₀, k₁, k₂] id).det = 0) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨p0, p1, p2, hpdet⟩, ⟨q0, q1, q2, hqdet⟩⟩
  let F := FractionRing (R5 K)
  let ι : R5 K →+* F := algebraMap (R5 K) F
  have hι_inj : Function.Injective ι := IsFractionRing.injective (R5 K) F
  let PF : Matrix (Fin 3) (Fin 5) F := D.P0Mat.map ι
  let QF : Matrix (Fin 5) (Fin 3) F := D.Q0Mat.map ι
  have hPQF : PF * QF = 0 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    simp only [PF, QF, Matrix.map_apply, ← map_mul, ← map_sum, ← Matrix.mul_apply, Matrix.zero_apply]
    change ι ((D.P0Mat * D.Q0Mat) i j) = 0
    simp only [PureXData.P0Mat, PureXData.Q0Mat, D.hPQ, Matrix.zero_apply, map_zero]
  -- `PF` has a `3 × 3` submatrix of nonzero det, so `PF.mulVecLin : (Fin 5 → F) →ₗ[F] (Fin 3 → F)` is surjective!
  have hP_surj : Function.Surjective PF.mulVecLin := by
    let S : Matrix (Fin 3) (Fin 3) F := (D.P0Mat.submatrix id ![p0, p1, p2]).map ι
    have hSdet : S.det ≠ 0 := by
      have hmap : S.det = ι (D.P0Mat.submatrix id ![p0, p1, p2]).det := (RingHom.map_det ι _).symm
      rw [hmap]
      exact fun h => hpdet (hι_inj (by simpa using h))
    have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
    let Sinv : Matrix (Fin 3) (Fin 3) F := S⁻¹
    have hSSinv : S * Sinv = 1 := Matrix.mul_nonsing_inv S hSunit
    intro v
    let w : Fin 3 → F := Sinv *ᵥ v
    let x : Fin 5 → F := fun r =>
      (if r = p0 then w 0 else 0) + (if r = p1 then w 1 else 0) + (if r = p2 then w 2 else 0)
    refine ⟨x, ?_⟩
    funext i
    have hmul : (PF *ᵥ x) i = (S *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct, x, S, PF, Matrix.map_apply, Matrix.submatrix_apply,
        Fin.sum_univ_three, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    change (PF *ᵥ x) i = v i
    rw [hmul, show S *ᵥ w = (S * Sinv) *ᵥ v from by rw [Matrix.mulVec_mulVec], hSSinv,
      Matrix.one_mulVec]
  -- `QF` has a `3 × 3` submatrix of nonzero det, so `QF.mulVecLin : (Fin 3 → F) →ₗ[F] (Fin 5 → F)` is injective!
  have hQ_inj : Function.Injective QF.mulVecLin := by
    let T : Matrix (Fin 3) (Fin 3) F := (D.Q0Mat.submatrix ![q0, q1, q2] id).map ι
    have hTdet : T.det ≠ 0 := by
      have hmap : T.det = ι (D.Q0Mat.submatrix ![q0, q1, q2] id).det := (RingHom.map_det ι _).symm
      rw [hmap]
      exact fun h => hqdet (hι_inj (by simpa using h))
    have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet
    let Tinv : Matrix (Fin 3) (Fin 3) F := T⁻¹
    have hTinvT : Tinv * T = 1 := Matrix.nonsing_inv_mul T hTunit
    intro u₁ u₂ hu
    have hsub : T *ᵥ u₁ = T *ᵥ u₂ := by
      funext i
      have hi := congrFun hu (![q0, q1, q2] i)
      change (QF *ᵥ u₁) (![q0, q1, q2] i) = (QF *ᵥ u₂) (![q0, q1, q2] i) at hi
      simp only [T, QF, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq] at hi ⊢
      exact hi
    have h1 := congrArg (Tinv *ᵥ ·) hsub
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hTinvT, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  -- Now `range(QF.mulVecLin) ≤ ker(PF.mulVecLin)`:
  have hle : LinearMap.range QF.mulVecLin ≤ LinearMap.ker PF.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hPQF, Matrix.zero_mulVec]
  have hrQ : Module.finrank F (LinearMap.range QF.mulVecLin) = 3 := by
    rw [LinearMap.finrank_range_of_inj hQ_inj, Module.finrank_fin_fun]
  have hrP : Module.finrank F (LinearMap.range PF.mulVecLin) = 3 := by
    rw [LinearMap.range_eq_top.mpr hP_surj, finrank_top, Module.finrank_fin_fun]
  have hker_ge : 3 ≤ Module.finrank F (LinearMap.ker PF.mulVecLin) :=
    calc 3 = Module.finrank F (LinearMap.range QF.mulVecLin) := hrQ.symm
         _ ≤ Module.finrank F (LinearMap.ker PF.mulVecLin) := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker PF.mulVecLin
  rw [hrP, Module.finrank_fin_fun] at hrn
  omega

/-- Cramer's rule: if `P0` has a nonzero `2 × 2` minor and all `3 × 3` minors vanish,
    then there exists a nonzero left kernel vector `c = c₁₁ + C lam • eta5` with
    `c₁₁ ᵥ* P0x = 0`, `c₁₁ ᵥ* P0y + C lam • (eta5 ᵥ* P0x) = 0`, `C lam • (eta5 ᵥ* P0y) = 0`. -/
theorem exists_deg2_left_kernel (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hrk2 : ∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0) :
    ∃ (c11 : Fin 3 → R5 K) (lam : K),
      (∀ i, scaleX K (c11 i) = Polynomial.C (c11 i) * Polynomial.X) ∧
      (c11 ≠ 0 ∨ lam ≠ 0) ∧
      c11 ᵥ* D.P0xMat = 0 ∧
      c11 ᵥ* D.P0yMat + (C lam : R5 K) • (eta5 K is3a ᵥ* D.P0xMat) = 0 ∧
      (C lam : R5 K) • (eta5 K is3a ᵥ* D.P0yMat) = 0 := by
  obtain ⟨i₁, i₂, k₁, k₂, hmin⟩ := P0_has_nonzero_2x2_minor h2 D
  -- Define `c` as the vector of signed `2 × 2` minors of columns `(k₁, k₂)` of `D.P0Mat`:
  -- `c 0 = P0 1 k₁ * P0 2 k₂ - P0 1 k₂ * P0 2 k₁`,
  -- `c 1 = -(P0 0 k₁ * P0 2 k₂ - P0 0 k₂ * P0 2 k₁)`,
  -- `c 2 = P0 0 k₁ * P0 1 k₂ - P0 0 k₂ * P0 1 k₁`.
  let P := D.P0Mat
  let c : Fin 3 → R5 K :=
    ![P 1 k₁ * P 2 k₂ - P 1 k₂ * P 2 k₁,
      -(P 0 k₁ * P 2 k₂ - P 0 k₂ * P 2 k₁),
      P 0 k₁ * P 1 k₂ - P 0 k₂ * P 1 k₁]
  have hcP : c ᵥ* P = 0 := by
    funext k
    have hdet := hrk2 k₁ k₂ k
    rw [Matrix.det_fin_three] at hdet
    simp [c, P, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hdet ⊢
    linear_combination hdet
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h0 := congrFun hc0 0; have h1 := congrFun hc0 1; have h2' := congrFun hc0 2
    simp only [c, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_eq_zero] at h0 h1 h2'
    apply hmin
    change P i₁ k₁ * P i₂ k₂ - P i₁ k₂ * P i₂ k₁ = 0
    fin_cases i₁ <;> fin_cases i₂
    · ring
    · exact h2'
    · exact h1
    · change P 1 k₁ * P 0 k₂ - P 1 k₂ * P 0 k₁ = 0; linear_combination -h2'
    · ring
    · exact h0
    · change P 2 k₁ * P 0 k₂ - P 2 k₂ * P 0 k₁ = 0; linear_combination -h1
    · change P 2 k₁ * P 1 k₂ - P 2 k₂ * P 1 k₁ = 0; linear_combination -h0
    · ring
  -- Decompose each `c i = c20 i + c11 i + c02 i` by `x`-degree using `P = P0x + P0y`:
  let Px := D.P0xMat
  let Py := D.P0yMat
  let minor20 (a b : Fin 3) : R5 K := Px a k₁ * Px b k₂ - Px a k₂ * Px b k₁
  let minor11 (a b : Fin 3) : R5 K :=
    (Px a k₁ * Py b k₂ - Px a k₂ * Py b k₁) + (Py a k₁ * Px b k₂ - Py a k₂ * Px b k₁)
  let minor02 (a b : Fin 3) : R5 K := Py a k₁ * Py b k₂ - Py a k₂ * Py b k₁
  let c20 : Fin 3 → R5 K := ![minor20 1 2, -minor20 0 2, minor20 0 1]
  let c11 : Fin 3 → R5 K := ![minor11 1 2, -minor11 0 2, minor11 0 1]
  let c02 : Fin 3 → R5 K := ![minor02 1 2, -minor02 0 2, minor02 0 1]
  have hc_sum : ∀ i, c i = c20 i + c11 i + c02 i := fun i => by
    fin_cases i <;>
      simp [c, c20, c11, c02, minor20, minor11, minor02, P, Px, Py, PureXData.P0Mat,
        PureXData.P0xMat, PureXData.P0yMat] <;> ring
  have hsc20 : ∀ i, scaleX K (c20 i) = Polynomial.C (c20 i) * Polynomial.X ^ 2 := fun i => by
    fin_cases i <;>
      simp [c20, minor20, Px, PureXData.P0xMat, scaleX_linX] <;> ring
  have hsc11 : ∀ i, scaleX K (c11 i) = Polynomial.C (c11 i) * Polynomial.X := fun i => by
    fin_cases i <;>
      simp [c11, minor11, Px, Py, PureXData.P0xMat, PureXData.P0yMat, scaleX_linX, scaleX_linY] <;> ring
  have hsc02 : ∀ i, scaleX K (c02 i) = Polynomial.C (c02 i) := fun i => by
    fin_cases i <;>
      simp [c02, minor02, Py, PureXData.P0yMat, scaleX_linY]
  -- `c ⬝ᵥ w5 = (c ᵥ* P) ⬝ᵥ β0 = 0`, split by `x`-degree (3, 2, 1):
  have hcw : c ⬝ᵥ w5 K is3a = 0 := by
    rw [← D.hPβ, Matrix.dotProduct_mulVec]
    change (c ᵥ* P) ⬝ᵥ D.β0Vec = 0
    rw [hcP, zero_dotProduct]
  have hcw_split : c20 ⬝ᵥ w5 K is3a = 0 ∧ c02 ⬝ᵥ w5 K is3a = 0 := by
    have hs := congrArg (scaleX K) hcw
    have hexp : scaleX K (c ⬝ᵥ w5 K is3a) =
        Polynomial.C (c20 ⬝ᵥ w5 K is3a) * Polynomial.X ^ 3 +
        Polynomial.C (c11 ⬝ᵥ w5 K is3a) * Polynomial.X ^ 2 +
        Polynomial.C (c02 ⬝ᵥ w5 K is3a) * Polynomial.X := by
      simp only [dotProduct, Fin.sum_univ_three, hc_sum, map_add, map_mul, hsc20, hsc11, hsc02, scaleX_w5]
      ring
    rw [hexp, map_zero] at hs
    constructor
    · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 3) hs
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
    · have := congrArg (fun p : Polynomial (R5 K) => p.coeff 1) hs
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] using this
  -- `c20 = 0` by `w5_no_pureX_syz`!
  have hc20 : c20 = 0 := by
    let linX2 (a : Fin 2 → K) : MvPolynomial (Fin 2) K := C (a 0) * X 0 + C (a 1) * X 1
    let m20 (a b : Fin 3) : MvPolynomial (Fin 2) K :=
      linX2 (D.P0x a k₁) * linX2 (D.P0x b k₂) - linX2 (D.P0x a k₂) * linX2 (D.P0x b k₁)
    let cx : Fin 3 → MvPolynomial (Fin 2) K := ![m20 1 2, -m20 0 2, m20 0 1]
    have hcx_emb : ∀ i, embedX (cx i) = c20 i := fun i => by
      fin_cases i <;> simp [cx, m20, linX2, c20, minor20, Px, PureXData.P0xMat, linX, embedX]
    have hcx0 := w5_no_pureX_syz h2 is3a cx (by simpa [dotProduct, hcx_emb] using hcw_split.1)
    funext i; rw [← hcx_emb i, hcx0]; simp
  -- `c02 = C lam • eta5` by `w5_pureY_syz_deg2_span`!
  have hc02_ex : ∃ lam : K, c02 = (C lam : R5 K) • eta5 K is3a := by
    let linY3 (a : Fin 3 → K) : MvPolynomial (Fin 3) K := C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2
    let m02 (a b : Fin 3) : MvPolynomial (Fin 3) K :=
      linY3 (D.P0y a k₁) * linY3 (D.P0y b k₂) - linY3 (D.P0y a k₂) * linY3 (D.P0y b k₁)
    let cy : Fin 3 → MvPolynomial (Fin 3) K := ![m02 1 2, -m02 0 2, m02 0 1]
    -- Every `cy i` is a homogeneous quadratic in `y0, y1, y2`, hence `quad3 (q i)`:
    let q : Fin 3 → Fin 6 → K := fun i =>
      ![(cy i).coeff (deg3 2 0 0), (cy i).coeff (deg3 0 2 0), (cy i).coeff (deg3 0 0 2),
        (cy i).coeff (deg3 1 1 0), (cy i).coeff (deg3 1 0 1), (cy i).coeff (deg3 0 1 1)]
    have hcy_quad : ∀ i, cy i = quad3 (q i) := by
      intro i
      -- Helper: any product `linY3 a * linY3 b - linY3 a' * linY3 b'` equals `quad3` of its coeffs
      have hlin_mul : ∀ (u v : Fin 3 → K),
          linY3 u * linY3 v =
            monomial (deg3 2 0 0) (u 0 * v 0) +
            monomial (deg3 0 2 0) (u 1 * v 1) +
            monomial (deg3 0 0 2) (u 2 * v 2) +
            monomial (deg3 1 1 0) (u 0 * v 1 + u 1 * v 0) +
            monomial (deg3 1 0 1) (u 0 * v 2 + u 2 * v 0) +
            monomial (deg3 0 1 1) (u 1 * v 2 + u 2 * v 1) := fun u v => by
        simp [linY3, monomial_deg3]; ring
      have hsub_quad : ∀ (a0 a1 a2 a3 a4 a5 : K),
          let p := monomial (deg3 2 0 0) a0 + monomial (deg3 0 2 0) a1 + monomial (deg3 0 0 2) a2 +
                   monomial (deg3 1 1 0) a3 + monomial (deg3 1 0 1) a4 + monomial (deg3 0 1 1) a5
          p = quad3 ![p.coeff (deg3 2 0 0), p.coeff (deg3 0 2 0), p.coeff (deg3 0 0 2),
                      p.coeff (deg3 1 1 0), p.coeff (deg3 1 0 1), p.coeff (deg3 0 1 1)] := by
        intro a0 a1 a2 a3 a4 a5 p
        have hc0 : p.coeff (deg3 2 0 0) = a0 := by simp [p, deg3_eq_iff]
        have hc1 : p.coeff (deg3 0 2 0) = a1 := by simp [p, deg3_eq_iff]
        have hc2 : p.coeff (deg3 0 0 2) = a2 := by simp [p, deg3_eq_iff]
        have hc3 : p.coeff (deg3 1 1 0) = a3 := by simp [p, deg3_eq_iff]
        have hc4 : p.coeff (deg3 1 0 1) = a4 := by simp [p, deg3_eq_iff]
        have hc5 : p.coeff (deg3 0 1 1) = a5 := by simp [p, deg3_eq_iff]
        rw [hc0, hc1, hc2, hc3, hc4, hc5]
        simp [p, quad3, monomial_deg3]
      fin_cases i
      · simp only [cy, q, m02, Matrix.cons_val_zero, hlin_mul]
        have heq : (monomial (deg3 2 0 0) (D.P0y 1 k₁ 0 * D.P0y 2 k₂ 0) +
            monomial (deg3 0 2 0) (D.P0y 1 k₁ 1 * D.P0y 2 k₂ 1) +
            monomial (deg3 0 0 2) (D.P0y 1 k₁ 2 * D.P0y 2 k₂ 2) +
            monomial (deg3 1 1 0) (D.P0y 1 k₁ 0 * D.P0y 2 k₂ 1 + D.P0y 1 k₁ 1 * D.P0y 2 k₂ 0) +
            monomial (deg3 1 0 1) (D.P0y 1 k₁ 0 * D.P0y 2 k₂ 2 + D.P0y 1 k₁ 2 * D.P0y 2 k₂ 0) +
            monomial (deg3 0 1 1) (D.P0y 1 k₁ 1 * D.P0y 2 k₂ 2 + D.P0y 1 k₁ 2 * D.P0y 2 k₂ 1)) -
           (monomial (deg3 2 0 0) (D.P0y 1 k₂ 0 * D.P0y 2 k₁ 0) +
            monomial (deg3 0 2 0) (D.P0y 1 k₂ 1 * D.P0y 2 k₁ 1) +
            monomial (deg3 0 0 2) (D.P0y 1 k₂ 2 * D.P0y 2 k₁ 2) +
            monomial (deg3 1 1 0) (D.P0y 1 k₂ 0 * D.P0y 2 k₁ 1 + D.P0y 1 k₂ 1 * D.P0y 2 k₁ 0) +
            monomial (deg3 1 0 1) (D.P0y 1 k₂ 0 * D.P0y 2 k₁ 2 + D.P0y 1 k₂ 2 * D.P0y 2 k₁ 0) +
            monomial (deg3 0 1 1) (D.P0y 1 k₂ 1 * D.P0y 2 k₁ 2 + D.P0y 1 k₂ 2 * D.P0y 2 k₁ 1)) =
            monomial (deg3 2 0 0) (D.P0y 1 k₁ 0 * D.P0y 2 k₂ 0 - D.P0y 1 k₂ 0 * D.P0y 2 k₁ 0) +
            monomial (deg3 0 2 0) (D.P0y 1 k₁ 1 * D.P0y 2 k₂ 1 - D.P0y 1 k₂ 1 * D.P0y 2 k₁ 1) +
            monomial (deg3 0 0 2) (D.P0y 1 k₁ 2 * D.P0y 2 k₂ 2 - D.P0y 1 k₂ 2 * D.P0y 2 k₁ 2) +
            monomial (deg3 1 1 0) ((D.P0y 1 k₁ 0 * D.P0y 2 k₂ 1 + D.P0y 1 k₁ 1 * D.P0y 2 k₂ 0) -
                                   (D.P0y 1 k₂ 0 * D.P0y 2 k₁ 1 + D.P0y 1 k₂ 1 * D.P0y 2 k₁ 0)) +
            monomial (deg3 1 0 1) ((D.P0y 1 k₁ 0 * D.P0y 2 k₂ 2 + D.P0y 1 k₁ 2 * D.P0y 2 k₂ 0) -
                                   (D.P0y 1 k₂ 0 * D.P0y 2 k₁ 2 + D.P0y 1 k₂ 2 * D.P0y 2 k₁ 0)) +
            monomial (deg3 0 1 1) ((D.P0y 1 k₁ 1 * D.P0y 2 k₂ 2 + D.P0y 1 k₁ 2 * D.P0y 2 k₂ 1) -
                                   (D.P0y 1 k₂ 1 * D.P0y 2 k₁ 2 + D.P0y 1 k₂ 2 * D.P0y 2 k₁ 1)) := by
          simp [monomial_deg3]; ring
        rw [heq]; exact hsub_quad _ _ _ _ _ _
      · simp only [cy, q, m02, Matrix.cons_val_one, Matrix.head_cons, hlin_mul]
        have heq : -((monomial (deg3 2 0 0) (D.P0y 0 k₁ 0 * D.P0y 2 k₂ 0) +
            monomial (deg3 0 2 0) (D.P0y 0 k₁ 1 * D.P0y 2 k₂ 1) +
            monomial (deg3 0 0 2) (D.P0y 0 k₁ 2 * D.P0y 2 k₂ 2) +
            monomial (deg3 1 1 0) (D.P0y 0 k₁ 0 * D.P0y 2 k₂ 1 + D.P0y 0 k₁ 1 * D.P0y 2 k₂ 0) +
            monomial (deg3 1 0 1) (D.P0y 0 k₁ 0 * D.P0y 2 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 2 k₂ 0) +
            monomial (deg3 0 1 1) (D.P0y 0 k₁ 1 * D.P0y 2 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 2 k₂ 1)) -
           (monomial (deg3 2 0 0) (D.P0y 0 k₂ 0 * D.P0y 2 k₁ 0) +
            monomial (deg3 0 2 0) (D.P0y 0 k₂ 1 * D.P0y 2 k₁ 1) +
            monomial (deg3 0 0 2) (D.P0y 0 k₂ 2 * D.P0y 2 k₁ 2) +
            monomial (deg3 1 1 0) (D.P0y 0 k₂ 0 * D.P0y 2 k₁ 1 + D.P0y 0 k₂ 1 * D.P0y 2 k₁ 0) +
            monomial (deg3 1 0 1) (D.P0y 0 k₂ 0 * D.P0y 2 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 2 k₁ 0) +
            monomial (deg3 0 1 1) (D.P0y 0 k₂ 1 * D.P0y 2 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 2 k₁ 1))) =
            monomial (deg3 2 0 0) (-(D.P0y 0 k₁ 0 * D.P0y 2 k₂ 0 - D.P0y 0 k₂ 0 * D.P0y 2 k₁ 0)) +
            monomial (deg3 0 2 0) (-(D.P0y 0 k₁ 1 * D.P0y 2 k₂ 1 - D.P0y 0 k₂ 1 * D.P0y 2 k₁ 1)) +
            monomial (deg3 0 0 2) (-(D.P0y 0 k₁ 2 * D.P0y 2 k₂ 2 - D.P0y 0 k₂ 2 * D.P0y 2 k₁ 2)) +
            monomial (deg3 1 1 0) (-((D.P0y 0 k₁ 0 * D.P0y 2 k₂ 1 + D.P0y 0 k₁ 1 * D.P0y 2 k₂ 0) -
                                     (D.P0y 0 k₂ 0 * D.P0y 2 k₁ 1 + D.P0y 0 k₂ 1 * D.P0y 2 k₁ 0))) +
            monomial (deg3 1 0 1) (-((D.P0y 0 k₁ 0 * D.P0y 2 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 2 k₂ 0) -
                                     (D.P0y 0 k₂ 0 * D.P0y 2 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 2 k₁ 0))) +
            monomial (deg3 0 1 1) (-((D.P0y 0 k₁ 1 * D.P0y 2 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 2 k₂ 1) -
                                     (D.P0y 0 k₂ 1 * D.P0y 2 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 2 k₁ 1))) := by
          simp [monomial_deg3]; ring
        rw [heq]; exact hsub_quad _ _ _ _ _ _
      · simp only [cy, q, m02, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hlin_mul]
        have heq : (monomial (deg3 2 0 0) (D.P0y 0 k₁ 0 * D.P0y 1 k₂ 0) +
            monomial (deg3 0 2 0) (D.P0y 0 k₁ 1 * D.P0y 1 k₂ 1) +
            monomial (deg3 0 0 2) (D.P0y 0 k₁ 2 * D.P0y 1 k₂ 2) +
            monomial (deg3 1 1 0) (D.P0y 0 k₁ 0 * D.P0y 1 k₂ 1 + D.P0y 0 k₁ 1 * D.P0y 1 k₂ 0) +
            monomial (deg3 1 0 1) (D.P0y 0 k₁ 0 * D.P0y 1 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 1 k₂ 0) +
            monomial (deg3 0 1 1) (D.P0y 0 k₁ 1 * D.P0y 1 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 1 k₂ 1)) -
           (monomial (deg3 2 0 0) (D.P0y 0 k₂ 0 * D.P0y 1 k₁ 0) +
            monomial (deg3 0 2 0) (D.P0y 0 k₂ 1 * D.P0y 1 k₁ 1) +
            monomial (deg3 0 0 2) (D.P0y 0 k₂ 2 * D.P0y 1 k₁ 2) +
            monomial (deg3 1 1 0) (D.P0y 0 k₂ 0 * D.P0y 1 k₁ 1 + D.P0y 0 k₂ 1 * D.P0y 1 k₁ 0) +
            monomial (deg3 1 0 1) (D.P0y 0 k₂ 0 * D.P0y 1 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 1 k₁ 0) +
            monomial (deg3 0 1 1) (D.P0y 0 k₂ 1 * D.P0y 1 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 1 k₁ 1)) =
            monomial (deg3 2 0 0) (D.P0y 0 k₁ 0 * D.P0y 1 k₂ 0 - D.P0y 0 k₂ 0 * D.P0y 1 k₁ 0) +
            monomial (deg3 0 2 0) (D.P0y 0 k₁ 1 * D.P0y 1 k₂ 1 - D.P0y 0 k₂ 1 * D.P0y 1 k₁ 1) +
            monomial (deg3 0 0 2) (D.P0y 0 k₁ 2 * D.P0y 1 k₂ 2 - D.P0y 0 k₂ 2 * D.P0y 1 k₁ 2) +
            monomial (deg3 1 1 0) ((D.P0y 0 k₁ 0 * D.P0y 1 k₂ 1 + D.P0y 0 k₁ 1 * D.P0y 1 k₂ 0) -
                                   (D.P0y 0 k₂ 0 * D.P0y 1 k₁ 1 + D.P0y 0 k₂ 1 * D.P0y 1 k₁ 0)) +
            monomial (deg3 1 0 1) ((D.P0y 0 k₁ 0 * D.P0y 1 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 1 k₂ 0) -
                                   (D.P0y 0 k₂ 0 * D.P0y 1 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 1 k₁ 0)) +
            monomial (deg3 0 1 1) ((D.P0y 0 k₁ 1 * D.P0y 1 k₂ 2 + D.P0y 0 k₁ 2 * D.P0y 1 k₂ 1) -
                                   (D.P0y 0 k₂ 1 * D.P0y 1 k₁ 2 + D.P0y 0 k₂ 2 * D.P0y 1 k₁ 1)) := by
          simp [monomial_deg3]; ring
        rw [heq]; exact hsub_quad _ _ _ _ _ _
    have hcy_emb : ∀ i, embedY (quad3 (q i)) = c02 i := fun i => by
      rw [← hcy_quad i]
      fin_cases i <;> simp [cy, m02, linY3, c02, minor02, Py, PureXData.P0yMat, linY, embedY]
    obtain ⟨lam, hlam⟩ := w5_pureY_syz_deg2_span h2 is3a q (by simpa [dotProduct, hcy_emb] using hcw_split.2)
    exact ⟨lam, funext fun i => by rw [← hcy_emb i, hlam i]; rfl⟩
  rcases hc02_ex with ⟨lam, hc02⟩
  -- Now `c = c11 + C lam • eta5`, and split `c ᵥ* (Px + Py) = 0` by `x`-degree (2, 1, 0):
  have hc_eq : c = c11 + (C lam : R5 K) • eta5 K is3a := funext fun i => by
    rw [hc_sum i, hc20, Pi.zero_apply, zero_add, hc02]; rfl
  have hne : c11 ≠ 0 ∨ lam ≠ 0 := by
    by_contra h0; push Not at h0
    apply hc_ne; rw [hc_eq, h0.1, h0.2, map_zero, zero_smul, add_zero]
  have hsplit : ∀ k : Fin 5,
      (c11 ᵥ* Px) k = 0 ∧
      (c11 ᵥ* Py + (C lam : R5 K) • (eta5 K is3a ᵥ* Px)) k = 0 ∧
      ((C lam : R5 K) • (eta5 K is3a ᵥ* Py)) k = 0 := by
    intro k
    have hk : (c11 ᵥ* Px) k + (c11 ᵥ* Py + (C lam : R5 K) • (eta5 K is3a ᵥ* Px)) k +
        ((C lam : R5 K) • (eta5 K is3a ᵥ* Py)) k = 0 := by
      have h := congrFun hcP k
      simp only [hc_eq, P, Px, Py, PureXData.P0Mat, PureXData.P0xMat, PureXData.P0yMat,
        Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.add_apply, Fin.sum_univ_three] at h ⊢
      linear_combination h
    refine bideg_20_11_02_split ?_ ?_ ?_ hk
    · simp only [Matrix.vecMul, dotProduct, Px, PureXData.P0xMat, Matrix.map_apply,
        Fin.sum_univ_three, map_add, map_mul, hsc11, scaleX_linX]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Px, Py, PureXData.P0xMat, PureXData.P0yMat, Matrix.map_apply, Fin.sum_univ_three,
        map_add, map_mul, hsc11, scaleX_linX, scaleX_linY, scaleX_C]
      have hsc_eta : ∀ i, scaleX K (eta5 K is3a i) = Polynomial.C (eta5 K is3a i) := fun i => by
        cases is3a <;> fin_cases i <;> simp [scaleX, eta5, eta_a, eta_b, y5]
      simp only [hsc_eta]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Py, PureXData.P0yMat,
        Matrix.map_apply, Fin.sum_univ_three, map_add, map_mul, scaleX_linY, scaleX_C]
      have hsc_eta : ∀ i, scaleX K (eta5 K is3a i) = Polynomial.C (eta5 K is3a i) := fun i => by
        cases is3a <;> fin_cases i <;> simp [scaleX, eta5, eta_a, eta_b, y5]
      simp only [hsc_eta]
  exact ⟨c11, lam, hsc11, hne,
         funext fun k => (hsplit k).1,
         funext fun k => (hsplit k).2.1,
         funext fun k => (hsplit k).2.2⟩

/-! ### Step 4: Elimination of `r_x = 2` (i.e., `P0xMat` has a nonzero `2 × 2` minor) -/

/-- Step 4: `D.P0xMat` cannot have a nonzero `2 × 2` minor when `rk(P0) = 2`. -/
theorem step4_rx_eq_2_impossible (h2 : (2 : K) ≠ 0) {is3a : Bool} (D : PureXData K is3a)
    (hrk2 : ∀ (k₀ k₁ k₂ : Fin 5), (D.P0Mat.submatrix id ![k₀, k₁, k₂]).det = 0)
    (i₁ i₂ : Fin 3) (k₁ k₂ : Fin 5)
    (hmin : D.P0xMat i₁ k₁ * D.P0xMat i₂ k₂ - D.P0xMat i₁ k₂ * D.P0xMat i₂ k₁ ≠ 0) :
    False := by
  obtain ⟨c11, lam, hsc11, hne, hc11x, hcross, hc02y⟩ := exists_deg2_left_kernel h2 D hrk2
  -- First show `c11 = 0`:
  -- Let `u : Fin 3 → MvPolynomial (Fin 2) K` be the Cramer pure-`x` left kernel of columns `(k₁, k₂)` of `P0x`.
  -- Actually `u` is nonzero, and since `c11 ᵥ* P0x = 0`, for EVERY `j : Fin 3`, `c11` is proportional to `u` over `R5 K`!
  -- Specifically, `M_det * c11 = (c11 i₃) • u` where `i₃` is the third row index!
  -- Wait: `i₁ ≠ i₂`, so let `i₃` be the remaining index in `Fin 3`, and let
  -- `u` be the signed 2×2 minors of columns `(k₁, k₂)` of `P0x`!
  have hi12 : i₁ ≠ i₂ := by rintro rfl; apply hmin; ring
  let linX2 (a : Fin 2 → K) : MvPolynomial (Fin 2) K := C (a 0) * X 0 + C (a 1) * X 1
  let ux (a b : Fin 3) : MvPolynomial (Fin 2) K :=
    linX2 (D.P0x a k₁) * linX2 (D.P0x b k₂) - linX2 (D.P0x a k₂) * linX2 (D.P0x b k₁)
  let u : Fin 3 → MvPolynomial (Fin 2) K := ![ux 1 2, -ux 0 2, ux 0 1]
  have hu_emb : ∀ i, embedX (u i) =
      (![D.P0xMat 1 k₁ * D.P0xMat 2 k₂ - D.P0xMat 1 k₂ * D.P0xMat 2 k₁,
         -(D.P0xMat 0 k₁ * D.P0xMat 2 k₂ - D.P0xMat 0 k₂ * D.P0xMat 2 k₁),
         D.P0xMat 0 k₁ * D.P0xMat 1 k₂ - D.P0xMat 0 k₂ * D.P0xMat 1 k₁] : Fin 3 → R5 K) i := fun i => by
    fin_cases i <;> simp [u, ux, linX2, PureXData.P0xMat, linX, embedX]
  -- Pick the third index `i₃` not in `{i₁, i₂}`: then `embedX (u i₃) = ± hmin ≠ 0`!
  have hu_ne : ∃ i₃ : Fin 3, embedX (u i₃) ≠ 0 := by
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hi12
    · exact ⟨2, by rw [hu_emb 2]; simpa using hmin⟩
    · exact ⟨1, by rw [hu_emb 1]; intro h; simp at h; apply hmin; change D.P0xMat 0 k₁ * D.P0xMat 2 k₂ - D.P0xMat 0 k₂ * D.P0xMat 2 k₁ = 0; linear_combination -h⟩
    · exact ⟨2, by rw [hu_emb 2]; intro h; simp at h; apply hmin; change D.P0xMat 1 k₁ * D.P0xMat 0 k₂ - D.P0xMat 1 k₂ * D.P0xMat 0 k₁ = 0; linear_combination -h⟩
    · exact absurd rfl hi12
    · exact ⟨0, by rw [hu_emb 0]; simpa using hmin⟩
    · exact ⟨1, by rw [hu_emb 1]; intro h; simp at h; apply hmin; change D.P0xMat 2 k₁ * D.P0xMat 0 k₂ - D.P0xMat 2 k₂ * D.P0xMat 0 k₁ = 0; linear_combination h⟩
    · exact ⟨0, by rw [hu_emb 0]; intro h; simp at h; apply hmin; change D.P0xMat 2 k₁ * D.P0xMat 1 k₂ - D.P0xMat 2 k₂ * D.P0xMat 1 k₁ = 0; linear_combination -h⟩
    · exact absurd rfl hi12
  rcases hu_ne with ⟨i₃, hui3⟩
  -- From `c11 ᵥ* P0x = 0` at columns `k₁, k₂`, Cramer's rule gives `embedX (u i₃) * c11 i = c11 i₃ * embedX (u i)` for all `i`!
  have hk1 : (c11 ᵥ* D.P0xMat) k₁ = 0 := congrFun hc11x k₁
  have hk2 : (c11 ᵥ* D.P0xMat) k₂ = 0 := congrFun hc11x k₂
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hk1 hk2
  have hprop : ∀ i : Fin 3, embedX (u i₃) * c11 i = c11 i₃ * embedX (u i) := by
    intro i
    fin_cases i₃ <;> fin_cases i <;> simp [hu_emb]
    · ring
    · linear_combination D.P0xMat 2 k₂ * hk1 - D.P0xMat 2 k₁ * hk2
    · linear_combination -D.P0xMat 1 k₂ * hk1 + D.P0xMat 1 k₁ * hk2
    · linear_combination -D.P0xMat 2 k₂ * hk1 + D.P0xMat 2 k₁ * hk2
    · ring
    · linear_combination D.P0xMat 0 k₂ * hk1 - D.P0xMat 0 k₁ * hk2
    · linear_combination D.P0xMat 1 k₂ * hk1 - D.P0xMat 1 k₁ * hk2
    · linear_combination -D.P0xMat 0 k₂ * hk1 + D.P0xMat 0 k₁ * hk2
    · ring
  -- Also `c11 ⬝ᵥ w5 = 0` (from `(c11 + C lam • eta5) ⬝ᵥ w5 = 0` and `eta5 ⬝ᵥ w5 = 0`, wait: `c11 ⬝ᵥ w5` has x-deg 2):
  -- Directly: `(c11 ᵥ* P0x) ⬝ᵥ β0y + (c11 ᵥ* P0y + C lam • (eta5 ᵥ* P0x)) ⬝ᵥ β0x = 0` gives `c11 ⬝ᵥ w5 = -C lam * ((eta5 ᵥ* P0x) ⬝ᵥ β0x) = -C lam * (eta5 ⬝ᵥ (P0x *ᵥ β0x)) = 0`!
  have hc11w : c11 ⬝ᵥ w5 K is3a = 0 := by
    have ⟨h20, h11, _⟩ := D.hPβ_split
    rw [← h11, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, hc11x,
      zero_dotProduct, zero_add]
    have h2 : (c11 ᵥ* D.P0yMat) ⬝ᵥ D.β0xVec = -C lam * ((eta5 K is3a ᵥ* D.P0xMat) ⬝ᵥ D.β0xVec) := by
      have := congrArg (fun v => v ⬝ᵥ D.β0xVec) hcross
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
      linear_combination this
    rw [h2, ← Matrix.dotProduct_mulVec, h20, dotProduct_zero, mul_zero]
  -- Multiply `hc11w` by `embedX (u i₃)` and substitute `hprop`:
  -- `c11 i₃ * ((fun i => embedX (u i)) ⬝ᵥ w5) = 0`!
  have hprod0 : c11 i₃ * ((fun i => embedX (u i)) ⬝ᵥ w5 K is3a) = 0 := by
    have h := congrArg (embedX (u i₃) * ·) hc11w
    simp only [mul_zero, dotProduct, Fin.sum_univ_three, mul_add] at h ⊢
    have h0 := hprop 0; have h1 := hprop 1; have h2' := hprop 2
    linear_combination h - w5 K is3a 0 * h0 - w5 K is3a 1 * h1 - w5 K is3a 2 * h2'
  -- Since `u ≠ 0`, `w5_no_pureX_syz` says `(fun i => embedX (u i)) ⬝ᵥ w5 ≠ 0`!
  have huw_ne : (fun i => embedX (u i)) ⬝ᵥ w5 K is3a ≠ 0 := by
    intro h0
    have hu0 := w5_no_pureX_syz h2 is3a u h0
    exact hui3 (by rw [hu0]; simp)
  have hc11_i3 : c11 i₃ = 0 := (mul_eq_zero.mp hprod0).resolve_right huw_ne
  have hc11_zero : c11 = 0 := by
    funext i
    have h := hprop i
    rw [hc11_i3, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hui3
  -- Hence `lam ≠ 0`, and `hcross` gives `eta5 ᵥ* P0x = 0`!
  have hlam : lam ≠ 0 := hne.resolve_left (not_not.mpr hc11_zero)
  rw [hc11_zero, Matrix.zero_vecMul, zero_add] at hcross
  have hetaPx : eta5 K is3a ᵥ* D.P0xMat = 0 := by
    funext k
    have hk := congrFun hcross k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    exact (mul_eq_zero.mp hk).resolve_left (by simpa using (MvPolynomial.C_injective (Fin 5) K).ne hlam)
  -- Since `eta5` is `K`-linearly independent and `P0x` is pure-`x`, `eta5 ᵥ* P0x = 0` forces `P0x = 0`!
  have hP0x0 : D.P0xMat = 0 := by
    apply Matrix.ext; intro i k
    have hk := congrFun hetaPx k
    -- Evaluate at `x5 0 = 1, x5 1 = 0` and `x5 0 = 0, x5 1 = 1` (keeping `y5` as variables!):
    -- Or simply extract the `x5 0` and `x5 1` coefficients using `evX`:
    have hev : ∀ (a b : K), (fun r => C (D.P0x r k 0 * a + D.P0x r k 1 * b)) ⬝ᵥ eta5 K is3a = 0 := by
      intro a b
      let ev : R5 K →ₐ[K] R5 K :=
        MvPolynomial.aeval ![C a, C b, y5 K 0, y5 K 1, y5 K 2]
      have h1 := congrArg ev hk
      have heta_ev : ∀ r, ev (eta5 K is3a r) = eta5 K is3a r := fun r => by
        cases is3a <;> fin_cases r <;> simp [ev, eta5, eta_a, eta_b, y5]
      have hpx_ev : ∀ r, ev (D.P0xMat r k) = C (D.P0x r k 0 * a + D.P0x r k 1 * b) := fun r => by
        simp [ev, PureXData.P0xMat, linX, x5, map_add, map_mul]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.zero_apply, map_add, map_mul,
        map_zero, heta_ev, hpx_ev] at h1 ⊢
      linear_combination h1
    have h0 := congrFun (eta5_linIndep is3a _ (by simpa using hev 1 0)) i
    have h1 := congrFun (eta5_linIndep is3a _ (by simpa using hev 0 1)) i
    simp [PureXData.P0xMat, linX, h0, h1]
  apply hmin; simp [hP0x0]

end

end PureXRank

end Perm4TheoremC
