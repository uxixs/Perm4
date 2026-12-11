import Mathlib
import Perm4.S2.Identities

open Matrix BigOperators

namespace Perm4.Bidegree

noncomputable section

variable {K : Type*} [CommRing K]

/-- 8-variable ring K[x₁,x₂,x₃,x₄,y₁,y₂,y₃,y₄] (matching Perm4S2.R8). -/
abbrev P8 (K : Type*) [CommRing K] := MvPolynomial (Fin 8) K

/-- 16-variable ring K[r₁, x, y, r₄] with row-major indexing 4*r + c. -/
abbrev P16 (K : Type*) [CommRing K] := MvPolynomial (Fin 16) K

def r1Var (i : Fin 4) : P16 K := MvPolynomial.X ⟨i.val, by omega⟩
def xVar (i : Fin 4) : P16 K := MvPolynomial.X ⟨4 + i.val, by omega⟩
def yVar (i : Fin 4) : P16 K := MvPolynomial.X ⟨8 + i.val, by omega⟩
def r4Var (i : Fin 4) : P16 K := MvPolynomial.X ⟨12 + i.val, by omega⟩

/-- Embed K[x, y] into K[r₁, x, y, r₄]. -/
def embed8 : P8 K →+* P16 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 8 => MvPolynomial.X ⟨4 + i.val, by omega⟩)

/-- A normalized width-5 homogeneous ABP (Prop 2.4):
    u = (r₁; ℓ₀ + c₄ᵀ r₄), v = (r₄; μ₀ + r₁ᵀ c₁),
    M₂ = (A; aᵀ), M₃ = (B | b),
    split into L(x,y)-, L(r₁)-, and L(r₄)-parts. -/
structure NormalForm5 (K : Type*) [CommRing K] where
  ℓ₀ : P8 K
  μ₀ : P8 K
  c₁ : Fin 4 → K
  c₄ : Fin 4 → K
  A₀ : Matrix (Fin 4) (Fin 5) (P8 K)
  A₁ : Fin 4 → Matrix (Fin 4) (Fin 5) K
  A₄ : Fin 4 → Matrix (Fin 4) (Fin 5) K
  a₀ : Fin 5 → P8 K
  At1 : Matrix (Fin 4) (Fin 5) K
  At4 : Matrix (Fin 5) (Fin 4) K
  B₀ : Matrix (Fin 5) (Fin 4) (P8 K)
  B₁ : Fin 4 → Matrix (Fin 5) (Fin 4) K
  B₄ : Fin 4 → Matrix (Fin 5) (Fin 4) K
  b₀ : Fin 5 → P8 K
  Bt1 : Matrix (Fin 4) (Fin 5) K
  Bt4 : Matrix (Fin 5) (Fin 4) K

namespace NormalForm5

variable {K : Type*} [Field K] (N : NormalForm5 K)

/-- Outer left vector u ∈ P16⁵. -/
def uVec : Fin 5 → P16 K := fun k =>
  if h : k.val < 4 then r1Var ⟨k.val, h⟩
  else embed8 N.ℓ₀ + ∑ j : Fin 4, MvPolynomial.C (N.c₄ j) * r4Var j

/-- Outer right vector v ∈ P16⁵. -/
def vVec : Fin 5 → P16 K := fun k =>
  if h : k.val < 4 then r4Var ⟨k.val, h⟩
  else embed8 N.μ₀ + ∑ i : Fin 4, MvPolynomial.C (N.c₁ i) * r1Var i

/-- Middle-left matrix M₂ = (A; aᵀ) ∈ P16⁵ˣ⁵. -/
def M2Mat : Matrix (Fin 5) (Fin 5) (P16 K) := fun r l =>
  if h : r.val < 4 then
    let i : Fin 4 := ⟨r.val, h⟩
    embed8 (N.A₀ i l) +
      (∑ p : Fin 4, MvPolynomial.C (N.A₁ p i l) * r1Var p) +
      (∑ q : Fin 4, MvPolynomial.C (N.A₄ q i l) * r4Var q)
  else
    embed8 (N.a₀ l) +
      (∑ p : Fin 4, MvPolynomial.C (N.At1 p l) * r1Var p) +
      (∑ q : Fin 4, MvPolynomial.C (N.At4 l q) * r4Var q)

/-- Middle-right matrix M₃ = (B | b) ∈ P16⁵ˣ⁵. -/
def M3Mat : Matrix (Fin 5) (Fin 5) (P16 K) := fun l s =>
  if h : s.val < 4 then
    let j : Fin 4 := ⟨s.val, h⟩
    embed8 (N.B₀ l j) +
      (∑ p : Fin 4, MvPolynomial.C (N.B₁ p l j) * r1Var p) +
      (∑ q : Fin 4, MvPolynomial.C (N.B₄ q l j) * r4Var q)
  else
    embed8 (N.b₀ l) +
      (∑ p : Fin 4, MvPolynomial.C (N.Bt1 p l) * r1Var p) +
      (∑ q : Fin 4, MvPolynomial.C (N.Bt4 l q) * r4Var q)

/-- Value of the normalized width-5 ABP: uᵀ M₂ M₃ v. -/
def abpPoly : P16 K :=
  N.uVec ⬝ᵥ (N.M2Mat *ᵥ (N.M3Mat *ᵥ N.vVec))

/-- The target polynomial r₁ᵀ T r₄ in P16 K. -/
def targetPerm4 (K : Type*) [CommRing K] : P16 K :=
  ∑ i : Fin 4, ∑ j : Fin 4, r1Var i * embed8 (Perm4S2.TMat K i j) * r4Var j

/-- Specialization map sending r₁ ↦ S · eᵢ, r₄ ↦ T · eⱼ, (x,y) ↦ C(x,y)
    into the 2-variable ring (P8 K)[S, T]. -/
def evalST (i j : Fin 4) : P16 K →+* MvPolynomial (Fin 2) (P8 K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* P8 K)) (fun m : Fin 16 =>
    if h1 : m.val < 4 then
      if (⟨m.val, h1⟩ : Fin 4) = i then MvPolynomial.X 0 else 0
    else if h2 : m.val < 12 then
      MvPolynomial.C (MvPolynomial.X ⟨m.val - 4, by omega⟩)
    else
      if (⟨m.val - 12, by omega⟩ : Fin 4) = j then MvPolynomial.X 1 else 0)

lemma evalST_C (i j : Fin 4) (a : K) :
    evalST i j (MvPolynomial.C a : P16 K) = MvPolynomial.C (MvPolynomial.C a) := by
  rw [evalST, MvPolynomial.eval₂Hom_C]; rfl

lemma evalST_embed8 (i j : Fin 4) (f : P8 K) :
    evalST i j (embed8 f) = MvPolynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [embed8, MvPolynomial.eval₂Hom_C]
    exact evalST_C i j a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    have hX : evalST i j (embed8 (MvPolynomial.X k : P8 K)) = MvPolynomial.C (MvPolynomial.X k) := by
      rw [embed8, MvPolynomial.eval₂Hom_X', evalST, MvPolynomial.eval₂Hom_X']
      have h1 : ¬ (4 + k.val < 4) := by omega
      have h2 : 4 + k.val < 12 := by omega
      simp [h1, h2]
    rw [map_mul, map_mul, hp, hX, map_mul]

lemma evalST_r1Var (i j p : Fin 4) :
    evalST i j (r1Var p : P16 K) = if p = i then MvPolynomial.X 0 else 0 := by
  simp [evalST, r1Var, p.isLt]

lemma evalST_r4Var (i j q : Fin 4) :
    evalST i j (r4Var q : P16 K) = if q = j then MvPolynomial.X 1 else 0 := by
  have h1 : ¬ (12 + q.val < 4) := by omega
  have h2 : ¬ (12 + q.val < 12) := by omega
  simp [evalST, r4Var, h1, h2]

lemma evalST_targetPerm4 (i j : Fin 4) :
    evalST i j (targetPerm4 K) =
      MvPolynomial.C (Perm4S2.TMat K i j) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp only [targetPerm4, map_sum, map_mul, evalST_r1Var, evalST_r4Var, evalST_embed8]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [mul_comm, mul_left_comm]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Coefficient of S^a T^b in a 2-variable polynomial over P8 K. -/
def stCoeff (a b : ℕ) (P : MvPolynomial (Fin 2) (P8 K)) : P8 K :=
  P.coeff (Finsupp.single 0 a + Finsupp.single 1 b)

lemma stCoeff_C (a b : ℕ) (f : P8 K) :
    stCoeff a b (MvPolynomial.C f) = if a = 0 ∧ b = 0 then f else 0 := by
  unfold stCoeff
  rw [MvPolynomial.coeff_C]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have h0 := congrArg (fun g => g 0) h1
    have h1' := congrArg (fun g => g 1) h1
    simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
  · exfalso; apply h1
    rcases h2 with ⟨rfl, rfl⟩; simp
  · rfl

lemma stCoeff_C_mul_S (a b : ℕ) (f : P8 K) :
    stCoeff a b (MvPolynomial.C f * MvPolynomial.X 0) = if a = 1 ∧ b = 0 then f else 0 := by
  unfold stCoeff
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2
    have h0 := congrArg (fun g => g 0) h1
    have h1' := congrArg (fun g => g 1) h1
    simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
  · exfalso; apply h1
    rcases h2 with ⟨rfl, rfl⟩; simp
  · simp

lemma stCoeff_C_mul_T (a b : ℕ) (f : P8 K) :
    stCoeff a b (MvPolynomial.C f * MvPolynomial.X 1) = if a = 0 ∧ b = 1 then f else 0 := by
  unfold stCoeff
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2
    have h0 := congrArg (fun g => g 0) h1
    have h1' := congrArg (fun g => g 1) h1
    simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
  · exfalso; apply h1
    rcases h2 with ⟨rfl, rfl⟩; simp
  · simp

lemma stCoeff_C_mul_ST (a b : ℕ) (f : P8 K) :
    stCoeff a b (MvPolynomial.C f * MvPolynomial.X 0 * MvPolynomial.X 1) =
      if a = 1 ∧ b = 1 then f else 0 := by
  unfold stCoeff
  rw [show MvPolynomial.C f * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) f by
        simp [MvPolynomial.C_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
      MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have h0 := congrArg (fun g => g 0) h1
    have h1' := congrArg (fun g => g 1) h1
    simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
  · exfalso; apply h1
    rcases h2 with ⟨rfl, rfl⟩; rfl
  · rfl

/-- Explicit expansion of (uᵀ M₂)_l under evalST i j. -/
def leftST (i j : Fin 4) (l : Fin 5) : MvPolynomial (Fin 2) (P8 K) :=
  MvPolynomial.C (N.ℓ₀ * N.a₀ l) +
  MvPolynomial.C (N.A₀ i l + N.ℓ₀ * MvPolynomial.C (N.At1 i l)) * MvPolynomial.X 0 +
  MvPolynomial.C (N.ℓ₀ * MvPolynomial.C (N.At4 l j) + MvPolynomial.C (N.c₄ j) * N.a₀ l) * MvPolynomial.X 1 +
  MvPolynomial.C (MvPolynomial.C (N.A₁ i i l)) * MvPolynomial.X 0 * MvPolynomial.X 0 +
  MvPolynomial.C (MvPolynomial.C (N.A₄ j i l) + MvPolynomial.C (N.c₄ j) * MvPolynomial.C (N.At1 i l)) *
    MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C (MvPolynomial.C (N.c₄ j) * MvPolynomial.C (N.At4 l j)) * MvPolynomial.X 1 * MvPolynomial.X 1

/-- Explicit expansion of (M₃ v)_l under evalST i j. -/
def rightST (i j : Fin 4) (l : Fin 5) : MvPolynomial (Fin 2) (P8 K) :=
  MvPolynomial.C (N.μ₀ * N.b₀ l) +
  MvPolynomial.C (N.μ₀ * MvPolynomial.C (N.Bt1 i l) + MvPolynomial.C (N.c₁ i) * N.b₀ l) * MvPolynomial.X 0 +
  MvPolynomial.C (N.B₀ l j + N.μ₀ * MvPolynomial.C (N.Bt4 l j)) * MvPolynomial.X 1 +
  MvPolynomial.C (MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.Bt1 i l)) * MvPolynomial.X 0 * MvPolynomial.X 0 +
  MvPolynomial.C (MvPolynomial.C (N.B₁ i l j) + MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.Bt4 l j)) *
    MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C (MvPolynomial.C (N.B₄ j l j)) * MvPolynomial.X 1 * MvPolynomial.X 1

lemma abpPoly_eq_sum :
    N.abpPoly = ∑ l : Fin 5,
      (∑ r : Fin 5, N.uVec r * N.M2Mat r l) * (∑ s : Fin 5, N.M3Mat l s * N.vVec s) := by
  simp only [abpPoly, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => by ring

lemma evalST_abpPoly (i j : Fin 4) :
    evalST i j N.abpPoly = ∑ l : Fin 5, N.leftST i j l * N.rightST i j l := by
  rw [N.abpPoly_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  congr 1
  · rw [map_sum, Fin.sum_univ_five]
    have hL : ∀ k : Fin 4, evalST i j (N.uVec ⟨k.val, by omega⟩ * N.M2Mat ⟨k.val, by omega⟩ l) =
        if k = i then
          MvPolynomial.X 0 *
            (MvPolynomial.C (N.A₀ k l) +
             MvPolynomial.C (MvPolynomial.C (N.A₁ i k l)) * MvPolynomial.X 0 +
             MvPolynomial.C (MvPolynomial.C (N.A₄ j k l)) * MvPolynomial.X 1)
        else 0 := by
      intro k
      simp only [uVec, M2Mat, k.isLt, ↓reduceDIte, map_mul, map_add, map_sum,
                 evalST_r1Var, evalST_r4Var, evalST_embed8, evalST_C]
      split_ifs with hki
      · congr 1
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
      · simp
    have h4 : evalST i j (N.uVec 4 * N.M2Mat 4 l) =
        (MvPolynomial.C N.ℓ₀ + MvPolynomial.C (MvPolynomial.C (N.c₄ j)) * MvPolynomial.X 1) *
        (MvPolynomial.C (N.a₀ l) +
         MvPolynomial.C (MvPolynomial.C (N.At1 i l)) * MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (N.At4 l j)) * MvPolynomial.X 1) := by
      simp only [uVec, M2Mat, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte,
                 map_mul, map_add, map_sum, evalST_r1Var, evalST_r4Var, evalST_embed8,
                 evalST_C,
                 mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum4 : evalST i j (N.uVec 0 * N.M2Mat 0 l) + evalST i j (N.uVec 1 * N.M2Mat 1 l) +
        evalST i j (N.uVec 2 * N.M2Mat 2 l) + evalST i j (N.uVec 3 * N.M2Mat 3 l) =
        MvPolynomial.X 0 *
          (MvPolynomial.C (N.A₀ i l) +
           MvPolynomial.C (MvPolynomial.C (N.A₁ i i l)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.A₄ j i l)) * MvPolynomial.X 1) := by
      have h0 : evalST i j (N.uVec 0 * N.M2Mat 0 l) = _ := hL 0
      have h1' : evalST i j (N.uVec 1 * N.M2Mat 1 l) = _ := hL 1
      have h2 : evalST i j (N.uVec 2 * N.M2Mat 2 l) = _ := hL 2
      have h3 : evalST i j (N.uVec 3 * N.M2Mat 3 l) = _ := hL 3
      rw [h0, h1', h2, h3]
      fin_cases i <;> simp
    simp only [map_add, h4]
    rw [show evalST i j (N.uVec 0 * N.M2Mat 0 l) + evalST i j (N.uVec 1 * N.M2Mat 1 l) +
          evalST i j (N.uVec 2 * N.M2Mat 2 l) + evalST i j (N.uVec 3 * N.M2Mat 3 l) +
          (MvPolynomial.C N.ℓ₀ + MvPolynomial.C (MvPolynomial.C (N.c₄ j)) * MvPolynomial.X 1) *
          (MvPolynomial.C (N.a₀ l) + MvPolynomial.C (MvPolynomial.C (N.At1 i l)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.At4 l j)) * MvPolynomial.X 1) =
        MvPolynomial.X 0 *
          (MvPolynomial.C (N.A₀ i l) +
           MvPolynomial.C (MvPolynomial.C (N.A₁ i i l)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.A₄ j i l)) * MvPolynomial.X 1) +
        (MvPolynomial.C N.ℓ₀ + MvPolynomial.C (MvPolynomial.C (N.c₄ j)) * MvPolynomial.X 1) *
          (MvPolynomial.C (N.a₀ l) + MvPolynomial.C (MvPolynomial.C (N.At1 i l)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.At4 l j)) * MvPolynomial.X 1) by rw [hsum4]]
    simp only [leftST, map_add, map_mul]
    ring
  · rw [map_sum, Fin.sum_univ_five]
    have hR : ∀ k : Fin 4, evalST i j (N.M3Mat l ⟨k.val, by omega⟩ * N.vVec ⟨k.val, by omega⟩) =
        if k = j then
          (MvPolynomial.C (N.B₀ l k) +
           MvPolynomial.C (MvPolynomial.C (N.B₁ i l k)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.B₄ j l k)) * MvPolynomial.X 1) * MvPolynomial.X 1
        else 0 := by
      intro k
      simp only [vVec, M3Mat, k.isLt, ↓reduceDIte, map_mul, map_add, map_sum,
                 evalST_r1Var, evalST_r4Var, evalST_embed8, evalST_C, Fin.eta]
      split_ifs with hkj
      · congr 1
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
      · simp
    have h4 : evalST i j (N.M3Mat l 4 * N.vVec 4) =
        (MvPolynomial.C (N.b₀ l) +
         MvPolynomial.C (MvPolynomial.C (N.Bt1 i l)) * MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (N.Bt4 l j)) * MvPolynomial.X 1) *
        (MvPolynomial.C N.μ₀ + MvPolynomial.C (MvPolynomial.C (N.c₁ i)) * MvPolynomial.X 0) := by
      simp only [vVec, M3Mat, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte,
                 map_mul, map_add, map_sum, evalST_r1Var, evalST_r4Var, evalST_embed8,
                 evalST_C,
                 mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum4 : evalST i j (N.M3Mat l 0 * N.vVec 0) + evalST i j (N.M3Mat l 1 * N.vVec 1) +
        evalST i j (N.M3Mat l 2 * N.vVec 2) + evalST i j (N.M3Mat l 3 * N.vVec 3) =
        (MvPolynomial.C (N.B₀ l j) +
         MvPolynomial.C (MvPolynomial.C (N.B₁ i l j)) * MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (N.B₄ j l j)) * MvPolynomial.X 1) * MvPolynomial.X 1 := by
      have h0 : evalST i j (N.M3Mat l 0 * N.vVec 0) = _ := hR 0
      have h1' : evalST i j (N.M3Mat l 1 * N.vVec 1) = _ := hR 1
      have h2 : evalST i j (N.M3Mat l 2 * N.vVec 2) = _ := hR 2
      have h3 : evalST i j (N.M3Mat l 3 * N.vVec 3) = _ := hR 3
      rw [h0, h1', h2, h3]
      fin_cases j <;> simp
    simp only [map_add, h4]
    rw [show evalST i j (N.M3Mat l 0 * N.vVec 0) + evalST i j (N.M3Mat l 1 * N.vVec 1) +
          evalST i j (N.M3Mat l 2 * N.vVec 2) + evalST i j (N.M3Mat l 3 * N.vVec 3) +
          (MvPolynomial.C (N.b₀ l) + MvPolynomial.C (MvPolynomial.C (N.Bt1 i l)) * MvPolynomial.X 0 +
           MvPolynomial.C (MvPolynomial.C (N.Bt4 l j)) * MvPolynomial.X 1) *
          (MvPolynomial.C N.μ₀ + MvPolynomial.C (MvPolynomial.C (N.c₁ i)) * MvPolynomial.X 0) =
        (MvPolynomial.C (N.B₀ l j) +
         MvPolynomial.C (MvPolynomial.C (N.B₁ i l j)) * MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (N.B₄ j l j)) * MvPolynomial.X 1) * MvPolynomial.X 1 +
        (MvPolynomial.C (N.b₀ l) + MvPolynomial.C (MvPolynomial.C (N.Bt1 i l)) * MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (N.Bt4 l j)) * MvPolynomial.X 1) *
        (MvPolynomial.C N.μ₀ + MvPolynomial.C (MvPolynomial.C (N.c₁ i)) * MvPolynomial.X 0) by rw [hsum4]]
    simp only [rightST, map_add, map_mul]
    ring

/-! ### Step 2: Bidegree Equations (0,0), (1,0), (0,1), (1,1) -/

private lemma stCoeff_add (a b : ℕ) (P Q : MvPolynomial (Fin 2) (P8 K)) :
    stCoeff a b (P + Q) = stCoeff a b P + stCoeff a b Q := by
  simp [stCoeff]

private lemma stCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (P8 K))
    (a b : ℕ) :
    stCoeff a b (∑ x ∈ s, f x) = ∑ x ∈ s, stCoeff a b (f x) := by
  simp [stCoeff, MvPolynomial.coeff_sum]

private lemma coeff_C_X0_pow_X1_pow (c : P8 K) (m n a b : ℕ) :
    stCoeff a b (MvPolynomial.C c * MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ n) =
      if a = m ∧ b = n then c else 0 := by
  unfold stCoeff
  rw [show MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ m * MvPolynomial.X 1 ^ n =
        MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) c by
        simp [MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.C_mul_monomial,
              MvPolynomial.monomial_mul_monomial],
      MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    have h0 := congrArg (fun g => g 0) h1
    have h1' := congrArg (fun g => g 1) h1
    simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
  · exfalso; apply h1
    rcases h2 with ⟨rfl, rfl⟩; rfl
  · rfl

private lemma quad_mul_expand (a00 a10 a01 a20 a11 a02 b00 b10 b01 b20 b11 b02 : P8 K) :
    ((MvPolynomial.C a00 + MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
        MvPolynomial.C a20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C a11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a02 * MvPolynomial.X 1 * MvPolynomial.X 1) *
       (MvPolynomial.C b00 + MvPolynomial.C b10 * MvPolynomial.X 0 + MvPolynomial.C b01 * MvPolynomial.X 1 +
        MvPolynomial.C b20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C b11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b02 * MvPolynomial.X 1 * MvPolynomial.X 1) : MvPolynomial (Fin 2) (P8 K)) =
      MvPolynomial.C (a00 * b00) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 +
      MvPolynomial.C (a00 * b10 + a10 * b00) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 +
      MvPolynomial.C (a00 * b01 + a01 * b00) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 +
      MvPolynomial.C (a00 * b20 + a10 * b10 + a20 * b00) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 +
      MvPolynomial.C (a00 * b11 + a10 * b01 + a01 * b10 + a11 * b00) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 +
      MvPolynomial.C (a00 * b02 + a01 * b01 + a02 * b00) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (a10 * b20 + a20 * b10) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 +
      MvPolynomial.C (a10 * b11 + a01 * b20 + a20 * b01 + a11 * b10) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 +
      MvPolynomial.C (a10 * b02 + a01 * b11 + a11 * b01 + a02 * b10) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (a01 * b02 + a02 * b01) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C (a20 * b20) * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0 +
      MvPolynomial.C (a20 * b11 + a11 * b20) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 1 +
      MvPolynomial.C (a20 * b02 + a11 * b11 + a02 * b20) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (a11 * b02 + a02 * b11) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C (a02 * b02) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4 := by
  simp only [map_add, map_mul]
  ring

private lemma stCoeff_quad_mul_00 (a00 a10 a01 a20 a11 a02 b00 b10 b01 b20 b11 b02 : P8 K) :
    stCoeff 0 0
      ((MvPolynomial.C a00 + MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
        MvPolynomial.C a20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C a11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a02 * MvPolynomial.X 1 * MvPolynomial.X 1) *
       (MvPolynomial.C b00 + MvPolynomial.C b10 * MvPolynomial.X 0 + MvPolynomial.C b01 * MvPolynomial.X 1 +
        MvPolynomial.C b20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C b11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b02 * MvPolynomial.X 1 * MvPolynomial.X 1)) =
      a00 * b00 := by
  rw [quad_mul_expand]
  simp only [stCoeff_add, coeff_C_X0_pow_X1_pow]
  simp

private lemma stCoeff_quad_mul_10 (a00 a10 a01 a20 a11 a02 b00 b10 b01 b20 b11 b02 : P8 K) :
    stCoeff 1 0
      ((MvPolynomial.C a00 + MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
        MvPolynomial.C a20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C a11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a02 * MvPolynomial.X 1 * MvPolynomial.X 1) *
       (MvPolynomial.C b00 + MvPolynomial.C b10 * MvPolynomial.X 0 + MvPolynomial.C b01 * MvPolynomial.X 1 +
        MvPolynomial.C b20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C b11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b02 * MvPolynomial.X 1 * MvPolynomial.X 1)) =
      a00 * b10 + a10 * b00 := by
  rw [quad_mul_expand]
  simp only [stCoeff_add, coeff_C_X0_pow_X1_pow]
  simp

private lemma stCoeff_quad_mul_01 (a00 a10 a01 a20 a11 a02 b00 b10 b01 b20 b11 b02 : P8 K) :
    stCoeff 0 1
      ((MvPolynomial.C a00 + MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
        MvPolynomial.C a20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C a11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a02 * MvPolynomial.X 1 * MvPolynomial.X 1) *
       (MvPolynomial.C b00 + MvPolynomial.C b10 * MvPolynomial.X 0 + MvPolynomial.C b01 * MvPolynomial.X 1 +
        MvPolynomial.C b20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C b11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b02 * MvPolynomial.X 1 * MvPolynomial.X 1)) =
      a00 * b01 + a01 * b00 := by
  rw [quad_mul_expand]
  simp only [stCoeff_add, coeff_C_X0_pow_X1_pow]
  simp

private lemma stCoeff_quad_mul_11 (a00 a10 a01 a20 a11 a02 b00 b10 b01 b20 b11 b02 : P8 K) :
    stCoeff 1 1
      ((MvPolynomial.C a00 + MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1 +
        MvPolynomial.C a20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C a11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C a02 * MvPolynomial.X 1 * MvPolynomial.X 1) *
       (MvPolynomial.C b00 + MvPolynomial.C b10 * MvPolynomial.X 0 + MvPolynomial.C b01 * MvPolynomial.X 1 +
        MvPolynomial.C b20 * MvPolynomial.X 0 * MvPolynomial.X 0 +
        MvPolynomial.C b11 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C b02 * MvPolynomial.X 1 * MvPolynomial.X 1)) =
      a00 * b11 + a10 * b01 + a01 * b10 + a11 * b00 := by
  rw [quad_mul_expand]
  simp only [stCoeff_add, coeff_C_X0_pow_X1_pow]
  simp

/-- Bidegree (0, 0) equation: ℓ₀ (a₀ᵀ b₀) μ₀ = 0. -/
theorem bideg_00 (h : N.abpPoly = targetPerm4 K) :
    N.ℓ₀ * (N.a₀ ⬝ᵥ N.b₀) * N.μ₀ = 0 := by
  have hst := congrArg (fun f => stCoeff 0 0 (evalST 0 0 f)) h
  rw [evalST_abpPoly, evalST_targetPerm4, stCoeff_C_mul_ST] at hst
  simp only [stCoeff_sum, leftST, rightST, stCoeff_quad_mul_00] at hst
  have hsum : (∑ l : Fin 5, N.ℓ₀ * N.a₀ l * (N.μ₀ * N.b₀ l)) = N.ℓ₀ * (N.a₀ ⬝ᵥ N.b₀) * N.μ₀ := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum] at hst
  simpa using hst

/-- Bidegree (1, 0) equation (vector form):
    μ₀ • (A₀ *ᵥ b₀) + ℓ₀ • (μ₀ • (At1 b₀ + Bt1 a₀) + (a₀ ⬝ᵥ b₀) • c₁) = 0. -/
theorem bideg_10 (h : N.abpPoly = targetPerm4 K) :
    N.μ₀ • (N.A₀ *ᵥ N.b₀) +
      N.ℓ₀ • (N.μ₀ • (N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ N.b₀ +
                      N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) +
              (N.a₀ ⬝ᵥ N.b₀) • ((MvPolynomial.C : K → P8 K) ∘ N.c₁)) = 0 := by
  funext i
  have hst := congrArg (fun f => stCoeff 1 0 (evalST i 0 f)) h
  rw [evalST_abpPoly, evalST_targetPerm4, stCoeff_C_mul_ST] at hst
  simp only [stCoeff_sum, leftST, rightST, stCoeff_quad_mul_10] at hst
  have hsum :
      (∑ l : Fin 5,
        (N.ℓ₀ * N.a₀ l * (N.μ₀ * MvPolynomial.C (N.Bt1 i l) + MvPolynomial.C (N.c₁ i) * N.b₀ l) +
         (N.A₀ i l + N.ℓ₀ * MvPolynomial.C (N.At1 i l)) * (N.μ₀ * N.b₀ l))) =
      N.μ₀ * (N.A₀ *ᵥ N.b₀) i +
        N.ℓ₀ * (N.μ₀ * ((N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ N.b₀) i +
                        (N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) i) +
                (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₁ i)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
               ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum] at hst
  rw [ite_eq_right_iff.mpr (by intro h'; exact absurd h'.2 (by decide))] at hst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
  linear_combination hst

/-- Bidegree (0, 1) equation (mirror vector form). -/
theorem bideg_01 (h : N.abpPoly = targetPerm4 K) :
    N.ℓ₀ • (N.a₀ ᵥ* N.B₀) +
      N.μ₀ • (N.ℓ₀ • (N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → P8 K) +
                      N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → P8 K)) +
              (N.a₀ ⬝ᵥ N.b₀) • ((MvPolynomial.C : K → P8 K) ∘ N.c₄)) = 0 := by
  funext j
  have hst := congrArg (fun f => stCoeff 0 1 (evalST 0 j f)) h
  rw [evalST_abpPoly, evalST_targetPerm4, stCoeff_C_mul_ST] at hst
  simp only [stCoeff_sum, leftST, rightST, stCoeff_quad_mul_01] at hst
  have hsum :
      (∑ l : Fin 5,
        (N.ℓ₀ * N.a₀ l * (N.B₀ l j + N.μ₀ * MvPolynomial.C (N.Bt4 l j)) +
         (N.ℓ₀ * MvPolynomial.C (N.At4 l j) + MvPolynomial.C (N.c₄ j) * N.a₀ l) * (N.μ₀ * N.b₀ l))) =
      N.ℓ₀ * (N.a₀ ᵥ* N.B₀) j +
        N.μ₀ * (N.ℓ₀ * ((N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → P8 K)) j +
                        (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → P8 K)) j) +
                (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₄ j)) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
               ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum] at hst
  rw [ite_eq_right_iff.mpr (by intro h'; exact absurd h'.1 (by decide))] at hst
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
  linear_combination hst

/-- Bidegree (1, 1) equation (entrywise eq. (2.3)): exact expression for TMat K i j. -/
theorem bideg_11 (h : N.abpPoly = targetPerm4 K) (i j : Fin 4) :
    (N.A₀ * N.B₀) i j +
      (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.c₄ j) +
      N.μ₀ * ((N.A₀ * N.Bt4.map (MvPolynomial.C : K → P8 K)) i j +
              (N.A₄ j).map (MvPolynomial.C : K → P8 K) i ⬝ᵥ N.b₀ +
              ((N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ N.b₀) i +
               (N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) i) * MvPolynomial.C (N.c₄ j)) +
      N.ℓ₀ * ((N.At1.map (MvPolynomial.C : K → P8 K) * N.B₀) i j +
              N.a₀ ⬝ᵥ ((N.B₁ i).map (MvPolynomial.C : K → P8 K) · j) +
              ((N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → P8 K)) j +
               (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → P8 K)) j) * MvPolynomial.C (N.c₁ i)) +
      N.ℓ₀ * N.μ₀ * ((N.At1.map (MvPolynomial.C : K → P8 K) * N.Bt4.map (MvPolynomial.C : K → P8 K)) i j +
                     (N.Bt1.map (MvPolynomial.C : K → P8 K) * N.At4.map (MvPolynomial.C : K → P8 K)) i j) =
      Perm4S2.TMat K i j := by
  have hst := congrArg (fun f => stCoeff 1 1 (evalST i j f)) h
  rw [evalST_abpPoly, evalST_targetPerm4, stCoeff_C_mul_ST] at hst
  simp only [stCoeff_sum, leftST, rightST, stCoeff_quad_mul_11, ↓reduceIte, and_self] at hst
  rw [← hst]
  simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply,
             Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- When ℓ₀ = μ₀ = 0, bidegree (2, 0) gives c₁ ≠ 0 → A₀ *ᵥ b₀ = 0. -/
theorem bideg_20_of_zero (h : N.abpPoly = targetPerm4 K)
    (hℓ : N.ℓ₀ = 0) (hμ : N.μ₀ = 0) (hc₁ : N.c₁ ≠ 0) :
    N.A₀ *ᵥ N.b₀ = 0 := by
  let evalR1 : P16 K →+* MvPolynomial (Fin 4) (P8 K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* P8 K)) (fun m : Fin 16 =>
      if h1 : m.val < 4 then MvPolynomial.X ⟨m.val, h1⟩
      else if h2 : m.val < 12 then MvPolynomial.C (MvPolynomial.X ⟨m.val - 4, by omega⟩)
      else 0)
  have hC : ∀ a : K, evalR1 (MvPolynomial.C a : P16 K) = MvPolynomial.C (MvPolynomial.C a) := fun a => by
    dsimp only [evalR1]; rw [MvPolynomial.eval₂Hom_C]; rfl
  have he8 : ∀ f : P8 K, evalR1 (embed8 f) = MvPolynomial.C f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [embed8, MvPolynomial.eval₂Hom_C]
      exact hC a
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      have hX : evalR1 (embed8 (MvPolynomial.X k)) = MvPolynomial.C (MvPolynomial.X k) := by
        rw [embed8, MvPolynomial.eval₂Hom_X']
        dsimp only [evalR1]; rw [MvPolynomial.eval₂Hom_X']
        have h1 : ¬ (4 + k.val < 4) := by omega
        have h2 : 4 + k.val < 12 := by omega
        simp [h1, h2]
      rw [map_mul, map_mul, hp, hX, map_mul]
  have hr1 : ∀ p : Fin 4, evalR1 (r1Var p : P16 K) = MvPolynomial.X p := fun p => by
    dsimp only [evalR1]; rw [r1Var, MvPolynomial.eval₂Hom_X']; simp [p.isLt]
  have hr4 : ∀ q : Fin 4, evalR1 (r4Var q : P16 K) = 0 := fun q => by
    have h1 : ¬ (12 + q.val < 4) := by omega
    have h2 : ¬ (12 + q.val < 12) := by omega
    dsimp only [evalR1]; rw [r4Var, MvPolynomial.eval₂Hom_X']; simp [h1, h2]
  have hzero : evalR1 N.abpPoly = 0 := by
    rw [h]
    simp only [targetPerm4, map_sum, map_mul, hr4, mul_zero, Finset.sum_const_zero]
  -- Extract degree-2 homogeneous part in r₁:
  let fA : MvPolynomial (Fin 4) (P8 K) := ∑ i : Fin 4, MvPolynomial.C ((N.A₀ *ᵥ N.b₀) i) * MvPolynomial.X i
  let fC : MvPolynomial (Fin 4) (P8 K) := ∑ i : Fin 4, MvPolynomial.C (MvPolynomial.C (N.c₁ i)) * MvPolynomial.X i
  have hdeg2 : fA * fC = 0 := by
    have hprod : evalR1 N.abpPoly =
        (∑ l : Fin 5,
          (∑ i : Fin 4, MvPolynomial.X i *
            (MvPolynomial.C (N.A₀ i l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p i l)) * MvPolynomial.X p)) *
          (MvPolynomial.C (N.b₀ l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.Bt1 p l)) * MvPolynomial.X p)) * fC := by
      rw [N.abpPoly_eq_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_assoc]
      apply congrArg₂ (· * ·)
      · rw [map_sum, Fin.sum_univ_five]
        have hu4 : evalR1 (N.uVec 4 * N.M2Mat 4 l) = 0 := by
          rw [map_mul]
          have h0 : evalR1 (N.uVec 4) = 0 := by
            simp only [uVec, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte, hℓ,
                       map_add, map_sum, map_mul, he8, map_zero, hr4, mul_zero,
                       Finset.sum_const_zero, add_zero]
          rw [h0, zero_mul]
        rw [hu4, add_zero, Fin.sum_univ_four]
        simp only [uVec, M2Mat, show (0 : Fin 5).val < 4 by decide,
                   show (1 : Fin 5).val < 4 by decide, show (2 : Fin 5).val < 4 by decide,
                   show (3 : Fin 5).val < 4 by decide, ↓reduceDIte,
                   map_add, map_mul, map_sum, hr1, hr4, he8, hC,
                   mul_zero, Finset.sum_const_zero, add_zero]
        rfl
      · rw [map_sum, Fin.sum_univ_five]
        have hv : ∀ k : Fin 4, evalR1 (N.M3Mat l ⟨k.val, by omega⟩ * N.vVec ⟨k.val, by omega⟩) = 0 := fun k => by
          rw [map_mul]
          have h0 : evalR1 (N.vVec ⟨k.val, by omega⟩) = 0 := by
            simp only [vVec, k.isLt, ↓reduceDIte, hr4]
          rw [h0, mul_zero]
        have hv0 : evalR1 (N.M3Mat l 0 * N.vVec 0) = 0 := hv 0
        have hv1 : evalR1 (N.M3Mat l 1 * N.vVec 1) = 0 := hv 1
        have hv2 : evalR1 (N.M3Mat l 2 * N.vVec 2) = 0 := hv 2
        have hv3 : evalR1 (N.M3Mat l 3 * N.vVec 3) = 0 := hv 3
        rw [hv0, hv1, hv2, hv3]
        simp only [zero_add, vVec, M3Mat, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte,
                   hμ, map_add, map_mul, map_sum, hr1, hr4, he8, hC,
                   mul_zero, Finset.sum_const_zero, add_zero,
                   map_zero, fC]
    rw [hprod] at hzero
    have hfC_ne : fC ≠ 0 := by
      intro hf0
      apply hc₁; funext i
      have := congrArg (fun p => p.coeff (Finsupp.single i 1)) hf0
      simp only [fC, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
                 AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      have hsingle : (∑ x : Fin 4, MvPolynomial.C (N.c₁ x) *
          if Finsupp.single x 1 = Finsupp.single i 1 then (1 : P8 K) else 0) = MvPolynomial.C (N.c₁ i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          have hne : Finsupp.single x 1 ≠ Finsupp.single i 1 := fun heq => hxi (by
            have := congrArg (fun g => g x) heq; simp [hxi] at this)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsingle] at this
      exact MvPolynomial.C_injective (Fin 8) K (by simpa using this)
    have hfactor : (∑ l : Fin 5,
        (∑ i : Fin 4, MvPolynomial.X i *
          (MvPolynomial.C (N.A₀ i l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p i l)) * MvPolynomial.X p)) *
        (MvPolynomial.C (N.b₀ l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.Bt1 p l)) * MvPolynomial.X p)) = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hfC_ne
    -- Take the degree-1 coefficient (Finsupp.single i 1) of hfactor:
    have hfA0 : fA = 0 := by
      -- Every degree-2 or degree-3 term has degree ≥ 2, so coeff at (single i 1) is (A₀ *ᵥ b₀) i!
      have hcoeff_i : ∀ i : Fin 4, (N.A₀ *ᵥ N.b₀) i = 0 := by
        intro i
        have hc := congrArg (fun p => p.coeff (Finsupp.single i 1)) hfactor
        have hlin : (∑ l : Fin 5,
            (∑ k : Fin 4, MvPolynomial.X k *
              (MvPolynomial.C (N.A₀ k l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p k l)) * MvPolynomial.X p)) *
            (MvPolynomial.C (N.b₀ l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.Bt1 p l)) * MvPolynomial.X p)).coeff
            (Finsupp.single i 1) = (N.A₀ *ᵥ N.b₀) i := by
          -- Split each factor into C(...) + X-terms of degree ≥ 1:
          have hdeg2_zero : ∀ (P Q : MvPolynomial (Fin 4) (P8 K)),
              (∀ m, m ∈ P.support → 1 ≤ m.degree) →
              (∀ m, m ∈ Q.support → 1 ≤ m.degree) →
              (P * Q).coeff (Finsupp.single i 1) = 0 := by
            intro P Q hP hQ
            rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
            by_cases h1 : x.1 ∈ P.support
            · by_cases h2 : x.2 ∈ Q.support
              · exfalso
                have hd1 := hP x.1 h1
                have hd2 := hQ x.2 h2
                have hsum : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree x.1 x.2
                rw [hx] at hsum
                have hsingle_deg : (Finsupp.single i 1).degree = 1 := by simp [Finsupp.degree_apply]
                omega
              · simp [MvPolynomial.notMem_support_iff.mp h2]
            · simp [MvPolynomial.notMem_support_iff.mp h1]
          have hX_deg1 : ∀ (k : Fin 4) (R : MvPolynomial (Fin 4) (P8 K)),
              ∀ m, m ∈ (MvPolynomial.X k * R).support → 1 ≤ m.degree := by
            intro k R m hm
            rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X'] at hm
            by_cases hk : k ∈ m.support
            · have hpos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
              have hle : m k ≤ m.degree := by
                rw [Finsupp.degree_apply]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
              omega
            · simp [hk] at hm
          have hsum_deg1 : ∀ (f : Fin 4 → MvPolynomial (Fin 4) (P8 K)),
              (∀ k m, m ∈ (f k).support → 1 ≤ m.degree) →
              ∀ m, m ∈ (∑ k : Fin 4, f k).support → 1 ≤ m.degree := by
            intro f hf m hm
            have hmem := Finset.mem_of_subset MvPolynomial.support_sum hm
            rw [Finset.mem_biUnion] at hmem
            rcases hmem with ⟨k, _, hk⟩
            exact hf k m hk
          rw [MvPolynomial.coeff_sum]
          have hterm : ∀ l : Fin 5,
              ((∑ k : Fin 4, MvPolynomial.X k *
                (MvPolynomial.C (N.A₀ k l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p k l)) * MvPolynomial.X p)) *
              (MvPolynomial.C (N.b₀ l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.Bt1 p l)) * MvPolynomial.X p)).coeff
              (Finsupp.single i 1) = N.A₀ i l * N.b₀ l := by
            intro l
            set L1 : MvPolynomial (Fin 4) (P8 K) := ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (N.A₀ k l)
            set L2 : MvPolynomial (Fin 4) (P8 K) :=
              ∑ k : Fin 4, MvPolynomial.X k * (∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p k l)) * MvPolynomial.X p)
            set R2 : MvPolynomial (Fin 4) (P8 K) := ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.Bt1 p l)) * MvPolynomial.X p
            have hsplit : (∑ k : Fin 4, MvPolynomial.X k *
                (MvPolynomial.C (N.A₀ k l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p k l)) * MvPolynomial.X p)) *
                (MvPolynomial.C (N.b₀ l) + R2) =
                L1 * MvPolynomial.C (N.b₀ l) + L2 * MvPolynomial.C (N.b₀ l) + (L1 + L2) * R2 := by
              have hL : (∑ k : Fin 4, MvPolynomial.X k *
                (MvPolynomial.C (N.A₀ k l) + ∑ p : Fin 4, MvPolynomial.C (MvPolynomial.C (N.A₁ p k l)) * MvPolynomial.X p)) = L1 + L2 := by
                simp only [L1, L2, mul_add, Finset.sum_add_distrib]
              rw [hL]; ring
            rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
            have hR2_deg : ∀ m, m ∈ R2.support → 1 ≤ m.degree :=
              hsum_deg1 _ fun p m hm => by
                rw [mul_comm] at hm; exact hX_deg1 p _ m hm
            have hL1_deg : ∀ m, m ∈ L1.support → 1 ≤ m.degree :=
              hsum_deg1 _ fun k => hX_deg1 k _
            have hL2_deg : ∀ m, m ∈ L2.support → 1 ≤ m.degree :=
              hsum_deg1 _ fun k => hX_deg1 k _
            have hL12_deg : ∀ m, m ∈ (L1 + L2).support → 1 ≤ m.degree := by
              intro m hm
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
              · exact hL1_deg m h1
              · exact hL2_deg m h2
            have h3 : ((L1 + L2) * R2).coeff (Finsupp.single i 1) = 0 :=
              hdeg2_zero _ _ hL12_deg hR2_deg
            have h2 : (L2 * MvPolynomial.C (N.b₀ l)).coeff (Finsupp.single i 1) = 0 := by
              rw [mul_comm, MvPolynomial.coeff_C_mul]
              have : L2.coeff (Finsupp.single i 1) = 0 := by
                simp only [L2, MvPolynomial.coeff_sum]
                refine Finset.sum_eq_zero fun k _ => ?_
                exact hdeg2_zero (MvPolynomial.X k) _
                  (fun m hm => by
                    rw [show MvPolynomial.X k = MvPolynomial.X k * 1 by ring] at hm
                    exact hX_deg1 k 1 m hm)
                  (hsum_deg1 _ fun p m hm => by rw [mul_comm] at hm; exact hX_deg1 p _ m hm)
              rw [this, mul_zero]
            have h1' : (L1 * MvPolynomial.C (N.b₀ l)).coeff (Finsupp.single i 1) = N.A₀ i l * N.b₀ l := by
              rw [mul_comm, MvPolynomial.coeff_C_mul]
              have : L1.coeff (Finsupp.single i 1) = N.A₀ i l := by
                simp only [L1, MvPolynomial.coeff_sum, mul_comm (MvPolynomial.X _),
                           MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki
                  have hne : Finsupp.single k 1 ≠ Finsupp.single i 1 := fun heq => hki (by
                    have := congrArg (fun g => g k) heq; simp [hki] at this)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [this, mul_comm]
            rw [h1', h2, h3, add_zero, add_zero]
          simp only [hterm, Matrix.mulVec, dotProduct]
        rw [hlin] at hc
        simpa using hc
      simp [fA, hcoeff_i]
    rw [hfA0, zero_mul]
  -- Now deduce A₀ *ᵥ b₀ = 0 from fA * fC = 0 and fC ≠ 0:
  have hfC_ne : fC ≠ 0 := by
    intro hf0
    apply hc₁; funext i
    have := congrArg (fun p => p.coeff (Finsupp.single i 1)) hf0
    simp only [fC, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
               AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    have hsingle : (∑ x : Fin 4, MvPolynomial.C (N.c₁ x) *
        if Finsupp.single x 1 = Finsupp.single i 1 then (1 : P8 K) else 0) = MvPolynomial.C (N.c₁ i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        have hne : Finsupp.single x 1 ≠ Finsupp.single i 1 := fun heq => hxi (by
          have := congrArg (fun g => g x) heq; simp [hxi] at this)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsingle] at this
    exact MvPolynomial.C_injective (Fin 8) K (by simpa using this)
  have hfA0 : fA = 0 := (mul_eq_zero.mp hdeg2).resolve_right hfC_ne
  funext i
  have := congrArg (fun p => p.coeff (Finsupp.single i 1)) hfA0
  simp only [fA, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
             AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  have hsingle : (∑ x : Fin 4, (N.A₀ *ᵥ N.b₀) x *
      if Finsupp.single x 1 = Finsupp.single i 1 then (1 : P8 K) else 0) = (N.A₀ *ᵥ N.b₀) i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      have hne : Finsupp.single x 1 ≠ Finsupp.single i 1 := fun heq => hxi (by
        have := congrArg (fun g => g x) heq; simp [hxi] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [hsingle] at this

/-- Mirror: when ℓ₀ = μ₀ = 0, bidegree (0, 2) gives c₄ ≠ 0 → a₀ ᵥ* B₀ = 0. -/
theorem bideg_02_of_zero (h : N.abpPoly = targetPerm4 K)
    (hℓ : N.ℓ₀ = 0) (hμ : N.μ₀ = 0) (hc₄ : N.c₄ ≠ 0) :
    N.a₀ ᵥ* N.B₀ = 0 := by
  let evalR4 : P16 K →+* MvPolynomial (Fin 4) (P8 K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* P8 K)) (fun m : Fin 16 =>
      if h1 : m.val < 4 then 0
      else if h2 : m.val < 12 then MvPolynomial.C (MvPolynomial.X ⟨m.val - 4, by omega⟩)
      else MvPolynomial.X ⟨m.val - 12, by omega⟩)
  have hC : ∀ a : K, evalR4 (MvPolynomial.C a : P16 K) = MvPolynomial.C (MvPolynomial.C a) := fun a => by
    dsimp only [evalR4]; rw [MvPolynomial.eval₂Hom_C]; rfl
  have he8 : ∀ f : P8 K, evalR4 (embed8 f) = MvPolynomial.C f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [embed8, MvPolynomial.eval₂Hom_C]
      exact hC a
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      have hX : evalR4 (embed8 (MvPolynomial.X k)) = MvPolynomial.C (MvPolynomial.X k) := by
        rw [embed8, MvPolynomial.eval₂Hom_X']
        dsimp only [evalR4]; rw [MvPolynomial.eval₂Hom_X']
        have h1 : ¬ (4 + k.val < 4) := by omega
        have h2 : 4 + k.val < 12 := by omega
        simp [h1, h2]
      rw [map_mul, map_mul, hp, hX, map_mul]
  have hr1 : ∀ p : Fin 4, evalR4 (r1Var p : P16 K) = 0 := fun p => by
    dsimp only [evalR4]; rw [r1Var, MvPolynomial.eval₂Hom_X']; simp [p.isLt]
  have hr4 : ∀ q : Fin 4, evalR4 (r4Var q : P16 K) = MvPolynomial.X q := fun q => by
    have h1 : ¬ (12 + q.val < 4) := by omega
    have h2 : ¬ (12 + q.val < 12) := by omega
    dsimp only [evalR4]; rw [r4Var, MvPolynomial.eval₂Hom_X']; simp [h1, h2]
  have hzero : evalR4 N.abpPoly = 0 := by
    rw [h]
    simp only [targetPerm4, map_sum, map_mul, hr1, zero_mul, Finset.sum_const_zero]
  let fC : MvPolynomial (Fin 4) (P8 K) := ∑ j : Fin 4, MvPolynomial.C (MvPolynomial.C (N.c₄ j)) * MvPolynomial.X j
  have hprod : evalR4 N.abpPoly =
      fC * (∑ l : Fin 5,
        (MvPolynomial.C (N.a₀ l) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.At4 l q)) * MvPolynomial.X q) *
        (∑ j : Fin 4,
          (MvPolynomial.C (N.B₀ l j) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l j)) * MvPolynomial.X q) *
          MvPolynomial.X j)) := by
    rw [N.abpPoly_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← mul_assoc]
    apply congrArg₂ (· * ·)
    · rw [map_sum, Fin.sum_univ_five]
      have hu : ∀ k : Fin 4, evalR4 (N.uVec ⟨k.val, by omega⟩ * N.M2Mat ⟨k.val, by omega⟩ l) = 0 := fun k => by
        rw [map_mul]
        have h0 : evalR4 (N.uVec ⟨k.val, by omega⟩) = 0 := by
          simp only [uVec, k.isLt, ↓reduceDIte, hr1]
        rw [h0, zero_mul]
      have hu0 : evalR4 (N.uVec 0 * N.M2Mat 0 l) = 0 := hu 0
      have hu1 : evalR4 (N.uVec 1 * N.M2Mat 1 l) = 0 := hu 1
      have hu2 : evalR4 (N.uVec 2 * N.M2Mat 2 l) = 0 := hu 2
      have hu3 : evalR4 (N.uVec 3 * N.M2Mat 3 l) = 0 := hu 3
      rw [hu0, hu1, hu2, hu3]
      simp only [zero_add, uVec, M2Mat, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte,
                 hℓ, map_add, map_mul, map_sum, hr1, hr4, he8, hC,
                 mul_zero, Finset.sum_const_zero, add_zero,
                 map_zero, fC]
    · rw [map_sum, Fin.sum_univ_five]
      have hv4 : evalR4 (N.M3Mat l 4 * N.vVec 4) = 0 := by
        rw [map_mul]
        have h0 : evalR4 (N.vVec 4) = 0 := by
          simp only [vVec, show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceDIte, hμ,
                     map_add, map_sum, map_mul, he8, map_zero, hr1, mul_zero,
                     Finset.sum_const_zero, add_zero]
        rw [h0, mul_zero]
      rw [hv4, add_zero, Fin.sum_univ_four]
      simp only [vVec, M3Mat, show (0 : Fin 5).val < 4 by decide,
                 show (1 : Fin 5).val < 4 by decide, show (2 : Fin 5).val < 4 by decide,
                 show (3 : Fin 5).val < 4 by decide, ↓reduceDIte,
                 map_add, map_mul, map_sum, hr1, hr4, he8, hC,
                 mul_zero, Finset.sum_const_zero, add_zero]
      rfl
  rw [hprod] at hzero
  have hfC_ne : fC ≠ 0 := by
    intro hf0
    apply hc₄; funext j
    have := congrArg (fun p => p.coeff (Finsupp.single j 1)) hf0
    simp only [fC, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
               AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    have hsingle : (∑ x : Fin 4, MvPolynomial.C (N.c₄ x) *
        if Finsupp.single x 1 = Finsupp.single j 1 then (1 : P8 K) else 0) = MvPolynomial.C (N.c₄ j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 := fun heq => hxj (by
          have := congrArg (fun g => g x) heq; simp [hxj] at this)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsingle] at this
    exact MvPolynomial.C_injective (Fin 8) K (by simpa using this)
  have hfactor := (mul_eq_zero.mp hzero).resolve_left hfC_ne
  funext j
  have hc := congrArg (fun p => p.coeff (Finsupp.single j 1)) hfactor
  have hdeg2_zero : ∀ (P Q : MvPolynomial (Fin 4) (P8 K)),
      (∀ m, m ∈ P.support → 1 ≤ m.degree) →
      (∀ m, m ∈ Q.support → 1 ≤ m.degree) →
      (P * Q).coeff (Finsupp.single j 1) = 0 := by
    intro P Q hP hQ
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : x.1 ∈ P.support
    · by_cases h2 : x.2 ∈ Q.support
      · exfalso
        have hd1 := hP x.1 h1
        have hd2 := hQ x.2 h2
        have hsum : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add Finsupp.degree x.1 x.2
        rw [hx] at hsum
        have hsingle_deg : (Finsupp.single j 1).degree = 1 := by simp [Finsupp.degree_apply]
        omega
      · simp [MvPolynomial.notMem_support_iff.mp h2]
    · simp [MvPolynomial.notMem_support_iff.mp h1]
  have hX_deg1 : ∀ (k : Fin 4) (R : MvPolynomial (Fin 4) (P8 K)),
      ∀ m, m ∈ (R * MvPolynomial.X k).support → 1 ≤ m.degree := by
    intro k R m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_X'] at hm
    by_cases hk : k ∈ m.support
    · have hpos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
      have hle : m k ≤ m.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      omega
    · simp [hk] at hm
  have hsum_deg1 : ∀ (f : Fin 4 → MvPolynomial (Fin 4) (P8 K)),
      (∀ k m, m ∈ (f k).support → 1 ≤ m.degree) →
      ∀ m, m ∈ (∑ k : Fin 4, f k).support → 1 ≤ m.degree := by
    intro f hf m hm
    have hmem := Finset.mem_of_subset MvPolynomial.support_sum hm
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨k, _, hk⟩
    exact hf k m hk
  have hlin : (∑ l : Fin 5,
      (MvPolynomial.C (N.a₀ l) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.At4 l q)) * MvPolynomial.X q) *
      (∑ k : Fin 4,
        (MvPolynomial.C (N.B₀ l k) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l k)) * MvPolynomial.X q) *
        MvPolynomial.X k)).coeff (Finsupp.single j 1) = (N.a₀ ᵥ* N.B₀) j := by
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ l : Fin 5,
        ((MvPolynomial.C (N.a₀ l) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.At4 l q)) * MvPolynomial.X q) *
        (∑ k : Fin 4,
          (MvPolynomial.C (N.B₀ l k) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l k)) * MvPolynomial.X q) *
          MvPolynomial.X k)).coeff (Finsupp.single j 1) = N.a₀ l * N.B₀ l j := by
      intro l
      set L2 : MvPolynomial (Fin 4) (P8 K) := ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.At4 l q)) * MvPolynomial.X q
      set R1 : MvPolynomial (Fin 4) (P8 K) := ∑ k : Fin 4, MvPolynomial.C (N.B₀ l k) * MvPolynomial.X k
      set R2 : MvPolynomial (Fin 4) (P8 K) :=
        ∑ k : Fin 4, (∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l k)) * MvPolynomial.X q) * MvPolynomial.X k
      have hsplit : (MvPolynomial.C (N.a₀ l) + L2) *
          (∑ k : Fin 4, (MvPolynomial.C (N.B₀ l k) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l k)) * MvPolynomial.X q) *
            MvPolynomial.X k) =
          MvPolynomial.C (N.a₀ l) * R1 + MvPolynomial.C (N.a₀ l) * R2 + L2 * (R1 + R2) := by
        have hR : (∑ k : Fin 4, (MvPolynomial.C (N.B₀ l k) + ∑ q : Fin 4, MvPolynomial.C (MvPolynomial.C (N.B₄ q l k)) * MvPolynomial.X q) *
            MvPolynomial.X k) = R1 + R2 := by
          simp only [R1, R2, add_mul, Finset.sum_add_distrib]
        rw [hR]; ring
      rw [hsplit, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
      have hL2_deg : ∀ m, m ∈ L2.support → 1 ≤ m.degree :=
        hsum_deg1 _ fun q => hX_deg1 q _
      have hR1_deg : ∀ m, m ∈ R1.support → 1 ≤ m.degree :=
        hsum_deg1 _ fun k => hX_deg1 k _
      have hR2_deg : ∀ m, m ∈ R2.support → 1 ≤ m.degree :=
        hsum_deg1 _ fun k => hX_deg1 k _
      have hR12_deg : ∀ m, m ∈ (R1 + R2).support → 1 ≤ m.degree := by
        intro m hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact hR1_deg m h1
        · exact hR2_deg m h2
      have h3 : (L2 * (R1 + R2)).coeff (Finsupp.single j 1) = 0 :=
        hdeg2_zero _ _ hL2_deg hR12_deg
      have h2 : (MvPolynomial.C (N.a₀ l) * R2).coeff (Finsupp.single j 1) = 0 := by
        rw [MvPolynomial.coeff_C_mul]
        have : R2.coeff (Finsupp.single j 1) = 0 := by
          simp only [R2, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          exact hdeg2_zero _ (MvPolynomial.X k)
            (hsum_deg1 _ fun q => hX_deg1 q _)
            (fun m hm => by
              rw [show MvPolynomial.X k = 1 * MvPolynomial.X k by ring] at hm
              exact hX_deg1 k 1 m hm)
        rw [this, mul_zero]
      have h1' : (MvPolynomial.C (N.a₀ l) * R1).coeff (Finsupp.single j 1) = N.a₀ l * N.B₀ l j := by
        rw [MvPolynomial.coeff_C_mul]
        have : R1.coeff (Finsupp.single j 1) = N.B₀ l j := by
          simp only [R1, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun heq => hkj (by
              have := congrArg (fun g => g k) heq; simp [hkj] at this)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [this]
      rw [h1', h2, h3, add_zero, add_zero]
    simp only [hterm, Matrix.vecMul, dotProduct]
  rw [hlin] at hc
  simpa using hc

/-! ### Step 3: Degenerate Cases (Corollary 3.2) & Absorption (Lemma 4.1) -/

/-- Corollary 3.2 (Case 1): if ℓ₀ = μ₀ = 0, then T admits a width-5 factorization
    over P8 K (contradicting Paper I Thm 6.9). -/
theorem cor32_both_zero (h : N.abpPoly = targetPerm4 K)
    (hℓ : N.ℓ₀ = 0) (hμ : N.μ₀ = 0) :
    ∃ (A' : Matrix (Fin 4) (Fin 5) (P8 K)) (B' : Matrix (Fin 5) (Fin 4) (P8 K)),
      A' * B' = Perm4S2.TMat K := by
  have h11 : ∀ i j, (N.A₀ * N.B₀) i j +
      (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.c₄ j) =
      Perm4S2.TMat K i j := by
    intro i j
    have := N.bideg_11 h i j
    simpa [hℓ, hμ] using this
  by_cases hc₁ : N.c₁ = 0
  · refine ⟨N.A₀, N.B₀, ?_⟩
    apply Matrix.ext; intro i j
    simpa [hc₁] using h11 i j
  · by_cases hc₄ : N.c₄ = 0
    · refine ⟨N.A₀, N.B₀, ?_⟩
      apply Matrix.ext; intro i j
      simpa [hc₄] using h11 i j
    · have hAb : N.A₀ *ᵥ N.b₀ = 0 := N.bideg_20_of_zero h hℓ hμ hc₁
      have haB : N.a₀ ᵥ* N.B₀ = 0 := N.bideg_02_of_zero h hℓ hμ hc₄
      refine ⟨N.A₀ + Matrix.vecMulVec ((MvPolynomial.C : K → P8 K) ∘ N.c₁) N.a₀,
              N.B₀ + Matrix.vecMulVec N.b₀ ((MvPolynomial.C : K → P8 K) ∘ N.c₄), ?_⟩
      apply Matrix.ext; intro i j
      have hAb_i : (∑ l : Fin 5, N.A₀ i l * N.b₀ l) = 0 := congrFun hAb i
      have haB_j : (∑ l : Fin 5, N.a₀ l * N.B₀ l j) = 0 := congrFun haB j
      rw [← h11 i j]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Function.comp_apply]
      have hexp :
          (∑ l : Fin 5, (N.A₀ i l + MvPolynomial.C (N.c₁ i) * N.a₀ l) *
            (N.B₀ l j + N.b₀ l * MvPolynomial.C (N.c₄ j))) =
          (∑ l : Fin 5, N.A₀ i l * N.B₀ l j) +
          (∑ l : Fin 5, N.A₀ i l * N.b₀ l) * MvPolynomial.C (N.c₄ j) +
          MvPolynomial.C (N.c₁ i) * (∑ l : Fin 5, N.a₀ l * N.B₀ l j) +
          (∑ l : Fin 5, N.a₀ l * N.b₀ l) * MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.c₄ j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hexp, hAb_i, haB_j]
      simp [Matrix.mul_apply, dotProduct]

/-- Corollary 3.2 (Case 2 & 3): if μ₀ = 0 and ℓ₀ ≠ 0, OR if μ₀ = C λ * ℓ₀ with λ ≠ 0,
    then on H = {ℓ₀ = 0} (any ring hom π killing ℓ₀), T|_H = (A₀|_H) * (B₀|_H)
    factors through width 5 (contradicting Theorem C). -/
theorem cor32_one_zero_or_prop {R : Type*} [CommRing R]
    (h : N.abpPoly = targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0)
    (hdep : N.μ₀ = 0 ∨ ∃ lam : K, lam ≠ 0 ∧ N.μ₀ = MvPolynomial.C lam * N.ℓ₀)
    (π : P8 K →+* R) (hπ : π N.ℓ₀ = 0) :
    N.A₀.map π * N.B₀.map π = (Perm4S2.TMat K).map π := by
  have hπμ : π N.μ₀ = 0 := by
    rcases hdep with hμ0 | ⟨lam, _, hμl⟩
    · simp [hμ0]
    · simp [hμl, hπ]
  have hab_c1 : ∀ i : Fin 4, (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₁ i) = 0 := by
    rcases hdep with hμ0 | ⟨lam, hlam, hμl⟩
    · intro i
      have h10 := congrFun (N.bideg_10 h) i
      simp only [hμ0, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
                 Pi.zero_apply] at h10
      exact (mul_eq_zero.mp h10).resolve_left hℓ
    · have h00 := N.bideg_00 h
      rw [hμl] at h00
      have hprod : (N.ℓ₀ * N.ℓ₀ * MvPolynomial.C lam) * (N.a₀ ⬝ᵥ N.b₀) = 0 := by
        linear_combination h00
      have hne : N.ℓ₀ * N.ℓ₀ * MvPolynomial.C lam ≠ 0 :=
        mul_ne_zero (mul_ne_zero hℓ hℓ) (by simpa using (MvPolynomial.C_injective (Fin 8) K).ne hlam)
      have hab0 : N.a₀ ⬝ᵥ N.b₀ = 0 := (mul_eq_zero.mp hprod).resolve_left hne
      intro i; simp [hab0]
  apply Matrix.ext; intro i j
  have h11 := congrArg π (N.bideg_11 h i j)
  have hmap_mul : π ((N.A₀ * N.B₀) i j) = (N.A₀.map π * N.B₀.map π) i j := by
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [map_add, map_add, map_add, map_add, hmap_mul] at h11
  simp only [map_mul, hπ, hπμ, zero_mul, add_zero] at h11
  have hab_ij : π (N.a₀ ⬝ᵥ N.b₀) * π (MvPolynomial.C (N.c₁ i)) * π (MvPolynomial.C (N.c₄ j)) = 0 := by
    have := congrArg π (hab_c1 i)
    rw [map_mul, map_zero] at this
    rw [this, zero_mul]
  rw [hab_ij, add_zero] at h11
  simpa using h11

/-- Lemma 4.1 (Absorption): if ℓ₀ ≠ 0, μ₀ ≠ 0, a₀ ⬝ᵥ b₀ = 0, and b₀ = ℓ₀ • w₁,
    then on H = {ℓ₀ = 0} (any ring hom π killing ℓ₀), T|_H factors through width 5
    (contradicting Theorem C). -/
theorem lemma41_absorption {R : Type*} [CommRing R]
    (h : N.abpPoly = targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (w₁ : Fin 5 → P8 K) (hb₀ : N.b₀ = N.ℓ₀ • w₁)
    (π : P8 K →+* R) (hπ : π N.ℓ₀ = 0) :
    ∃ (B' : Matrix (Fin 5) (Fin 4) R),
      N.A₀.map π * B' = (Perm4S2.TMat K).map π := by
  have hab0 : N.a₀ ⬝ᵥ N.b₀ = 0 := by
    have h00 := N.bideg_00 h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right hμ)).resolve_left hℓ
  have h10_mod : ∀ i : Fin 4,
      π ((N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) i) = - π ((N.A₀ *ᵥ w₁) i) := by
    intro i
    have h10 := congrFun (N.bideg_10 h) i
    simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               Pi.zero_apply] at h10
    have hfact : N.μ₀ * N.ℓ₀ *
        ((N.A₀ *ᵥ w₁) i + N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ w₁) i +
          (N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) i) = 0 := by
      have hAw : (N.A₀ *ᵥ N.b₀) i = N.ℓ₀ * (N.A₀ *ᵥ w₁) i := by
        simp [hb₀, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      have hA1w : (N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ N.b₀) i =
          N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ w₁) i := by
        simp [hb₀, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hAw, hA1w] at h10
      linear_combination h10
    have hsum0 : (N.A₀ *ᵥ w₁) i + N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ w₁) i +
        (N.Bt1.map (MvPolynomial.C : K → P8 K) *ᵥ N.a₀) i = 0 :=
      (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hμ hℓ)
    have hπ0 := congrArg π hsum0
    simp only [map_add, map_mul, hπ, zero_mul, add_zero, map_zero] at hπ0
    exact eq_neg_of_add_eq_zero_right hπ0
  let B' : Matrix (Fin 5) (Fin 4) R :=
    N.B₀.map π + π N.μ₀ •
      ((N.Bt4.map (MvPolynomial.C : K → P8 K)).map π -
       Matrix.vecMulVec (π ∘ w₁) (π ∘ (MvPolynomial.C : K → P8 K) ∘ N.c₄))
  refine ⟨B', ?_⟩
  apply Matrix.ext; intro i j
  have h11 := congrArg π (N.bideg_11 h i j)
  have hπb : ∀ l, π (N.b₀ l) = 0 := fun l => by simp [hb₀, hπ]
  have hA4b : π ((N.A₄ j).map (MvPolynomial.C : K → P8 K) i ⬝ᵥ N.b₀) = 0 := by
    simp [dotProduct, map_sum, map_mul, hπb]
  have hA1b : π ((N.At1.map (MvPolynomial.C : K → P8 K) *ᵥ N.b₀) i) = 0 := by
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul, hπb]
  simp only [hab0, zero_mul, add_zero, map_add, map_mul, hπ, hA4b, hA1b, h10_mod,
             zero_add, mul_zero] at h11
  rw [Matrix.map_apply, ← h11, Matrix.mul_apply]
  simp only [B', Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
             Matrix.sub_apply, Matrix.vecMulVec_apply, Function.comp_apply, smul_eq_mul,
             Matrix.mulVec, dotProduct, Fin.sum_univ_five, map_add, map_mul]
  ring

end NormalForm5

/-! ### Lemma 4.2: Orthogonal Kernel Vectors Force det(T) = 0 -/

/-- Lemma 4.2: Over any field F, if T = A * B (4×5 · 5×4) has nonzero kernel vectors
    A *ᵥ vR = 0 and vL ᵥ* B = 0 with vL ⬝ᵥ vR = 0, then det(T) = 0. -/
theorem lemma42_orth_kernel_det_zero {F : Type*} [Field F]
    (A : Matrix (Fin 4) (Fin 5) F) (B : Matrix (Fin 5) (Fin 4) F)
    (vR vL : Fin 5 → F)
    (hvR : vR ≠ 0) (hvL : vL ≠ 0)
    (hAvR : A *ᵥ vR = 0) (hvLB : vL ᵥ* B = 0)
    (horth : vL ⬝ᵥ vR = 0) :
    (A * B).det = 0 := by
  by_contra hdet
  -- Since (A * B).det ≠ 0, B.mulVecLin is injective:
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hABu : (A * B) *ᵥ u = 0 := by
      rw [← Matrix.mulVec_mulVec]; change A *ᵥ (B.mulVecLin u) = 0; rw [hu, Matrix.mulVec_zero]
    have hadj : (A * B).det • u = 0 := by
      calc (A * B).det • u = ((A * B).det • (1 : Matrix (Fin 4) (Fin 4) F)) *ᵥ u := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = ((A * B).adjugate * (A * B)) *ᵥ u := by rw [Matrix.adjugate_mul]
        _ = (A * B).adjugate *ᵥ ((A * B) *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hABu, Matrix.mulVec_zero]
    funext i
    exact (mul_eq_zero.mp (by simpa using congrFun hadj i)).resolve_left hdet
  -- Consider the linear functional φ(x) = vL ⬝ᵥ x : (Fin 5 → F) →ₗ[F] F.
  let φ : (Fin 5 → F) →ₗ[F] F :=
    { toFun := fun x => vL ⬝ᵥ x
      map_add' := fun x y => dotProduct_add vL x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change vL ⬝ᵥ (B *ᵥ u) = 0
    rw [Matrix.dotProduct_mulVec, hvLB, zero_dotProduct]
  have hφ_surj : Function.Surjective φ := by
    have ⟨k, hk⟩ : ∃ k, vL k ≠ 0 := by
      by_contra hall; push Not at hall; exact hvL (funext hall)
    intro y
    refine ⟨Pi.single k (y / vL k), ?_⟩
    change vL ⬝ᵥ Pi.single k (y / vL k) = y
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
               Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ y hk
  have hrank_B : Module.finrank F (LinearMap.range B.mulVecLin) = 4 := by
    rw [LinearMap.finrank_range_of_inj hB_inj]
    simp
  have hrank_ker : Module.finrank F (LinearMap.ker φ) = 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_φ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    rw [hrange_φ, finrank_top] at hrn
    have hdim5 : Module.finrank F (Fin 5 → F) = 5 := by simp
    have hdim1 : Module.finrank F F = 1 := Module.finrank_self F
    rw [hdim5, hdim1] at hrn
    omega
  have heq_sub : LinearMap.range B.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_B, hrank_ker])
  have hvR_mem : vR ∈ LinearMap.range B.mulVecLin := by
    rw [heq_sub, LinearMap.mem_ker]
    exact horth
  rcases hvR_mem with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := by
    intro hu0; subst hu0; apply hvR
    simpa using hu.symm
  have hABu : (A * B) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec]
    change A *ᵥ (B.mulVecLin u) = 0
    rw [hu, hAvR]
  have hadj : (A * B).det • u = 0 := by
    calc (A * B).det • u = ((A * B).det • (1 : Matrix (Fin 4) (Fin 4) F)) *ᵥ u := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((A * B).adjugate * (A * B)) *ᵥ u := by rw [Matrix.adjugate_mul]
      _ = (A * B).adjugate *ᵥ ((A * B) *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hABu, Matrix.mulVec_zero]
  apply hu_ne; funext i
  exact (mul_eq_zero.mp (by simpa using congrFun hadj i)).resolve_left hdet

end

end Perm4.Bidegree
