import Mathlib
import Perm4.ModelAgreement

namespace Perm4.NonOrthogonal

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

abbrev P8 (K : Type*) [CommRing K] := MvPolynomial (Fin 8) K

def linForm8 {K : Type*} [CommRing K] (c : Fin 8 → K) : P8 K :=
  ∑ m : Fin 8, C (c m) * X m

lemma eval_linForm8 {K : Type*} [CommRing K] (c x : Fin 8 → K) :
    MvPolynomial.eval x (linForm8 c) = ∑ m : Fin 8, c m * x m := by
  simp [linForm8, map_sum, map_mul, eval_C, eval_X]

lemma linForm8_eq_zero_of_eval_eq_zero {K : Type*} [CommRing K] (c : Fin 8 → K)
    (heval : ∀ x : Fin 8 → K, MvPolynomial.eval x (linForm8 c) = 0) :
    linForm8 c = 0 := by
  have hc : ∀ m : Fin 8, c m = 0 := by
    intro m
    have h := heval (Pi.single m 1)
    rw [eval_linForm8] at h
    simpa [Pi.single_apply] using h
  simp [linForm8, hc]

lemma exists_minor_ne_zero_of_linIndep {K : Type*} [Field K] {n : ℕ}
    (u v : Fin n → K)
    (hli : ∀ a b : K, (∀ i : Fin n, a * u i + b * v i = 0) → a = 0 ∧ b = 0) :
    ∃ i j : Fin n, u i * v j - u j * v i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hu_ne : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hu0
    push Not at hu0
    have h10 := hli 1 0 (fun i => by simp [hu0 i])
    exact one_ne_zero h10.1
  obtain ⟨i₀, hi₀⟩ := hu_ne
  have hrel : ∀ j : Fin n, (-v i₀) * u j + (u i₀) * v j = 0 := by
    intro j
    have h := hall i₀ j
    linear_combination h
  exact hi₀ (hli (-v i₀) (u i₀) hrel).2

lemma exists_dual_points_of_linIndep {K : Type*} [Field K]
    (cℓ cμ : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0) :
    ∃ p q : Fin 8 → K,
      (MvPolynomial.eval p (linForm8 cℓ) = 1 ∧ MvPolynomial.eval p (linForm8 cμ) = 0) ∧
      (MvPolynomial.eval q (linForm8 cℓ) = 0 ∧ MvPolynomial.eval q (linForm8 cμ) = 1) := by
  obtain ⟨i, j, hd⟩ := exists_minor_ne_zero_of_linIndep cℓ cμ hli
  set d : K := cℓ i * cμ j - cℓ j * cμ i
  have hij : i ≠ j := by
    intro h; subst h; exact hd (by ring)
  let p : Fin 8 → K := fun m => if m = i then cμ j / d else if m = j then -cμ i / d else 0
  let q : Fin 8 → K := fun m => if m = i then -cℓ j / d else if m = j then cℓ i / d else 0
  have sum_pair : ∀ (f : Fin 8 → K) (a b : K),
      (∑ m : Fin 8, f m * (if m = i then a else if m = j then b else 0)) = f i * a + f j * b := by
    intro f a b
    have hsub : ({i, j} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hij]
      simp [hij.symm]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [hm.1, hm.2]
  refine ⟨p, q, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [eval_linForm8]; dsimp only [p]; rw [sum_pair]
    field_simp [hd]; dsimp only [d]; ring
  · rw [eval_linForm8]; dsimp only [p]; rw [sum_pair]
    field_simp [hd]; ring
  · rw [eval_linForm8]; dsimp only [q]; rw [sum_pair]
    field_simp [hd]; ring
  · rw [eval_linForm8]; dsimp only [q]; rw [sum_pair]
    field_simp [hd]; dsimp only [d]; ring

lemma linForm8_ne_zero_of_eval_one {K : Type*} [Field K] {c p : Fin 8 → K}
    (hp : MvPolynomial.eval p (linForm8 c) = 1) :
    linForm8 c ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hp
  exact zero_ne_one hp

/-- Step 5(a): From `a₀ᵀ b₀ = 0` with `a₀ = ℓ₀ z₁ + μ₀ z₂`, `b₀ = ℓ₀ v₁ + μ₀ v₂` and
linearly independent `ℓ₀, μ₀`, we deduce `z₁·v₁ = 0`, `z₂·v₂ = 0`, `z₂·v₁ = -(z₁·v₂)`,
and when `γ := z₁·v₂ ≠ 0`, `v₁` and `v₂` are linearly independent over `K`. -/
theorem step5a_skew_pairing_and_linIndep {K : Type*} [Field K]
    (cℓ cμ : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0)
    (z₁ z₂ v₁ v₂ : Fin 5 → K)
    (hab : ∑ i : Fin 5,
      (C (z₁ i) * linForm8 cℓ + C (z₂ i) * linForm8 cμ) *
      (C (v₁ i) * linForm8 cℓ + C (v₂ i) * linForm8 cμ) = 0) :
    (∑ i : Fin 5, z₁ i * v₁ i = 0) ∧
    (∑ i : Fin 5, z₂ i * v₂ i = 0) ∧
    (∑ i : Fin 5, z₂ i * v₁ i = -(∑ i : Fin 5, z₁ i * v₂ i)) := by
  obtain ⟨p, q, ⟨hpℓ, hpμ⟩, ⟨hqℓ, hqμ⟩⟩ := exists_dual_points_of_linIndep cℓ cμ hli
  have h11 : ∑ i : Fin 5, z₁ i * v₁ i = 0 := by
    have h := congr_arg (MvPolynomial.eval p) hab
    simpa [map_sum, map_mul, map_add, eval_C, hpℓ, hpμ] using h
  have h22 : ∑ i : Fin 5, z₂ i * v₂ i = 0 := by
    have h := congr_arg (MvPolynomial.eval q) hab
    simpa [map_sum, map_mul, map_add, eval_C, hqℓ, hqμ] using h
  have hpqℓ : MvPolynomial.eval (p + q) (linForm8 cℓ) = 1 := by
    rw [eval_linForm8]
    have : (∑ m : Fin 8, cℓ m * (p + q) m) =
        (∑ m : Fin 8, cℓ m * p m) + (∑ m : Fin 8, cℓ m * q m) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; simp [mul_add]
    rw [this, ← eval_linForm8, ← eval_linForm8, hpℓ, hqℓ, add_zero]
  have hpqμ : MvPolynomial.eval (p + q) (linForm8 cμ) = 1 := by
    rw [eval_linForm8]
    have : (∑ m : Fin 8, cμ m * (p + q) m) =
        (∑ m : Fin 8, cμ m * p m) + (∑ m : Fin 8, cμ m * q m) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; simp [mul_add]
    rw [this, ← eval_linForm8, ← eval_linForm8, hpμ, hqμ, zero_add]
  have h12 : ∑ i : Fin 5, z₂ i * v₁ i = -(∑ i : Fin 5, z₁ i * v₂ i) := by
    have h := congr_arg (MvPolynomial.eval (p + q)) hab
    simp only [map_sum, map_mul, map_add, eval_C, hpqℓ, hpqμ, mul_one, map_zero] at h
    have hexp :
        (∑ i : Fin 5, (z₁ i + z₂ i) * (v₁ i + v₂ i)) =
        (∑ i : Fin 5, z₁ i * v₁ i) + (∑ i : Fin 5, z₁ i * v₂ i) +
        (∑ i : Fin 5, z₂ i * v₁ i) + (∑ i : Fin 5, z₂ i * v₂ i) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hexp, h11, h22] at h
    linear_combination h
  exact ⟨h11, h22, h12⟩

lemma step5a_v1_v2_linIndep {K : Type*} [Field K]
    (z₁ z₂ v₁ v₂ : Fin 5 → K)
    (h11 : ∑ i : Fin 5, z₁ i * v₁ i = 0)
    (h22 : ∑ i : Fin 5, z₂ i * v₂ i = 0)
    (h12 : ∑ i : Fin 5, z₂ i * v₁ i = -(∑ i : Fin 5, z₁ i * v₂ i))
    (hγ : ∑ i : Fin 5, z₁ i * v₂ i ≠ 0) :
    ∀ α β : K, (∀ i : Fin 5, α * v₁ i + β * v₂ i = 0) → α = 0 ∧ β = 0 := by
  intro α β hrel
  have heq₁ : α * (∑ i : Fin 5, z₁ i * v₁ i) + β * (∑ i : Fin 5, z₁ i * v₂ i) = 0 := by
    calc
      α * (∑ i : Fin 5, z₁ i * v₁ i) + β * (∑ i : Fin 5, z₁ i * v₂ i)
          = ∑ i : Fin 5, z₁ i * (α * v₁ i + β * v₂ i) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [hrel i, mul_zero])
  have heq₂ : α * (∑ i : Fin 5, z₂ i * v₁ i) + β * (∑ i : Fin 5, z₂ i * v₂ i) = 0 := by
    calc
      α * (∑ i : Fin 5, z₂ i * v₁ i) + β * (∑ i : Fin 5, z₂ i * v₂ i)
          = ∑ i : Fin 5, z₂ i * (α * v₁ i + β * v₂ i) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [hrel i, mul_zero])
  rw [h11, mul_zero, zero_add] at heq₁
  rw [h22, mul_zero, add_zero, h12] at heq₂
  refine ⟨?_, ?_⟩
  · have hα : α * (∑ i : Fin 5, z₁ i * v₂ i) = 0 := by linear_combination -heq₂
    exact (mul_eq_zero.mp hα).resolve_right hγ
  · exact (mul_eq_zero.mp heq₁).resolve_right hγ

/-- Linear-form divisibility lemma for Step 5(b): if `L` is a homogeneous linear form in `P8 K`
and `μ₀ * L` is divisible by `ℓ₀` (with `ℓ₀, μ₀` linearly independent linear forms), then
`L = C p * ℓ₀` for a constant `p : K`. -/
lemma linForm8_eq_C_mul_of_mul_eq_mul {K : Type*} [Field K]
    (cℓ cμ cL : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0)
    (w : P8 K)
    (hdiv : linForm8 cμ * linForm8 cL = linForm8 cℓ * w) :
    ∃ c : K, linForm8 cL = C c * linForm8 cℓ := by
  obtain ⟨p, q, ⟨hpℓ, hpμ⟩, ⟨hqℓ, hqμ⟩⟩ := exists_dual_points_of_linIndep cℓ cμ hli
  have hvanish_ne : ∀ x : Fin 8 → K,
      MvPolynomial.eval x (linForm8 cℓ) = 0 →
      MvPolynomial.eval x (linForm8 cμ) ≠ 0 →
      MvPolynomial.eval x (linForm8 cL) = 0 := by
    intro x hxℓ hxμ
    have h := congr_arg (MvPolynomial.eval x) hdiv
    simp only [map_mul, hxℓ, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hxμ
  have hqL : MvPolynomial.eval q (linForm8 cL) = 0 :=
    hvanish_ne q hqℓ (by rw [hqμ]; exact one_ne_zero)
  have hvanish : ∀ x : Fin 8 → K,
      MvPolynomial.eval x (linForm8 cℓ) = 0 →
      MvPolynomial.eval x (linForm8 cL) = 0 := by
    intro x hxℓ
    by_cases hxμ : MvPolynomial.eval x (linForm8 cμ) = 0
    · have hxqℓ : MvPolynomial.eval (x + q) (linForm8 cℓ) = 0 := by
        rw [eval_linForm8]
        have : (∑ m : Fin 8, cℓ m * (x + q) m) =
            (∑ m : Fin 8, cℓ m * x m) + (∑ m : Fin 8, cℓ m * q m) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; simp [mul_add]
        rw [this, ← eval_linForm8, ← eval_linForm8, hxℓ, hqℓ, add_zero]
      have hxqμ : MvPolynomial.eval (x + q) (linForm8 cμ) = 1 := by
        rw [eval_linForm8]
        have : (∑ m : Fin 8, cμ m * (x + q) m) =
            (∑ m : Fin 8, cμ m * x m) + (∑ m : Fin 8, cμ m * q m) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro m _; simp [mul_add]
        rw [this, ← eval_linForm8, ← eval_linForm8, hxμ, hqμ, zero_add]
      have hxqL : MvPolynomial.eval (x + q) (linForm8 cL) = 0 :=
        hvanish_ne (x + q) hxqℓ (by rw [hxqμ]; exact one_ne_zero)
      have hadd : MvPolynomial.eval (x + q) (linForm8 cL) =
          MvPolynomial.eval x (linForm8 cL) + MvPolynomial.eval q (linForm8 cL) := by
        simp only [eval_linForm8, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; simp [mul_add]
      rw [hadd, hqL, add_zero] at hxqL
      exact hxqL
    · exact hvanish_ne x hxℓ hxμ
  let c : K := MvPolynomial.eval p (linForm8 cL)
  refine ⟨c, ?_⟩
  have hD : linForm8 (fun m => cL m - c * cℓ m) = 0 := by
    apply linForm8_eq_zero_of_eval_eq_zero
    intro x
    let t : K := MvPolynomial.eval x (linForm8 cℓ)
    let x' : Fin 8 → K := fun m => x m - t * p m
    have hx'ℓ : MvPolynomial.eval x' (linForm8 cℓ) = 0 := by
      rw [eval_linForm8]
      have : (∑ m : Fin 8, cℓ m * x' m) =
          (∑ m : Fin 8, cℓ m * x m) - t * (∑ m : Fin 8, cℓ m * p m) := by
        simp only [x', Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [this, ← eval_linForm8, ← eval_linForm8, hpℓ]
      dsimp only [t]; ring
    have hx'L : MvPolynomial.eval x' (linForm8 cL) = 0 := hvanish x' hx'ℓ
    have hxL : MvPolynomial.eval x (linForm8 cL) = t * c := by
      have : (∑ m : Fin 8, cL m * x' m) =
          (∑ m : Fin 8, cL m * x m) - t * (∑ m : Fin 8, cL m * p m) := by
        simp only [x', Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [eval_linForm8] at hx'L
      rw [this, ← eval_linForm8, ← eval_linForm8] at hx'L
      exact sub_eq_zero.mp hx'L
    rw [eval_linForm8]
    have : (∑ m : Fin 8, (cL m - c * cℓ m) * x m) =
        (∑ m : Fin 8, cL m * x m) - c * (∑ m : Fin 8, cℓ m * x m) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [this, ← eval_linForm8, ← eval_linForm8, hxL]
    dsimp only [t]; ring
  have hsub : linForm8 (fun m => cL m - c * cℓ m) = linForm8 cL - C c * linForm8 cℓ := by
    simp only [linForm8, map_sub, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hsub] at hD
  exact sub_eq_zero.mp hD

/-- Step 5(b)–(c): From the bidegree `(1,0)/μ₀` equation
`A₀ b₀ + ℓ₀ (Ã₁ b₀ + B̃₁ a₀) = 0` where `A₀` is a `4 × 5` matrix of linear forms in `(x, y)` and
`a₀ = ℓ₀ z₁ + μ₀ z₂`, `b₀ = ℓ₀ v₁ + μ₀ v₂`:
1. There is a constant vector `p : Fin 4 → K` such that `A₀ v₂ = ℓ₀ p`.
2. `A₀ v₁ + μ₀ p + Ã₁ b₀ + B̃₁ a₀ = 0`.
3. Under any ring hom `ρ : P8 K →+* R` vanishing on `ℓ₀` and `μ₀` (restriction to `S`),
   both `v₁` and `v₂` lie in the right kernel of `A₀.map ρ`. -/
theorem step5bc_two_constant_kernel_vectors {K : Type*} [Field K]
    {R : Type*} [CommRing R]
    (cℓ cμ : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0)
    (A0c : Fin 4 → Fin 5 → Fin 8 → K)
    (A1tilde B1tilde : Matrix (Fin 4) (Fin 5) (P8 K))
    (z₁ z₂ v₁ v₂ : Fin 5 → K)
    (hbideg :
      let A0 : Matrix (Fin 4) (Fin 5) (P8 K) := Matrix.of fun i j => linForm8 (A0c i j)
      let a0 : Fin 5 → P8 K := fun j => C (z₁ j) * linForm8 cℓ + C (z₂ j) * linForm8 cμ
      let b0 : Fin 5 → P8 K := fun j => C (v₁ j) * linForm8 cℓ + C (v₂ j) * linForm8 cμ
      A0 *ᵥ b0 + linForm8 cℓ • (A1tilde *ᵥ b0 + B1tilde *ᵥ a0) = 0)
    (ρ : P8 K →+* R)
    (hρℓ : ρ (linForm8 cℓ) = 0) (hρμ : ρ (linForm8 cμ) = 0) :
    let A0 : Matrix (Fin 4) (Fin 5) (P8 K) := Matrix.of fun i j => linForm8 (A0c i j)
    let A_S : Matrix (Fin 4) (Fin 5) R := A0.map ρ
    A_S *ᵥ (fun j => ρ (C (v₁ j))) = 0 ∧
    A_S *ᵥ (fun j => ρ (C (v₂ j))) = 0 := by
  intro A0 A_S
  let a0 : Fin 5 → P8 K := fun j => C (z₁ j) * linForm8 cℓ + C (z₂ j) * linForm8 cμ
  let b0 : Fin 5 → P8 K := fun j => C (v₁ j) * linForm8 cℓ + C (v₂ j) * linForm8 cμ
  obtain ⟨p₀, _, ⟨hp₀ℓ, _⟩, _⟩ := exists_dual_points_of_linIndep cℓ cμ hli
  have hℓ_ne : linForm8 cℓ ≠ 0 := linForm8_ne_zero_of_eval_one hp₀ℓ
  have hA0_b0 : ∀ i : Fin 4,
      (A0 *ᵥ b0) i =
        linForm8 cℓ * (A0 *ᵥ (fun j => C (v₁ j))) i +
        linForm8 cμ * (A0 *ᵥ (fun j => C (v₂ j))) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, b0, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have hA0v2_lin : ∀ i : Fin 4,
      (A0 *ᵥ (fun j => C (v₂ j))) i = linForm8 (fun m => ∑ j : Fin 5, A0c i j m * v₂ j) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, A0, Matrix.of_apply, linForm8, Finset.sum_mul,
      map_sum, map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro j _; ring
  have hp_exists : ∀ i : Fin 4, ∃ p : K, (A0 *ᵥ (fun j => C (v₂ j))) i = C p * linForm8 cℓ := by
    intro i
    have hi := congr_fun hbideg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [hA0_b0 i] at hi
    have hdiv : linForm8 cμ * linForm8 (fun m => ∑ j : Fin 5, A0c i j m * v₂ j) =
        linForm8 cℓ * (-((A0 *ᵥ (fun j => C (v₁ j))) i + (A1tilde *ᵥ b0) i + (B1tilde *ᵥ a0) i)) := by
      rw [← hA0v2_lin i]
      dsimp only [a0, b0]
      linear_combination hi
    obtain ⟨p, hp⟩ := linForm8_eq_C_mul_of_mul_eq_mul cℓ cμ
      (fun m => ∑ j : Fin 5, A0c i j m * v₂ j) hli _ hdiv
    exact ⟨p, by rw [hA0v2_lin i, hp]⟩
  choose pvec hpvec using hp_exists
  have hstep_c : ∀ i : Fin 4,
      (A0 *ᵥ (fun j => C (v₁ j))) i +
      C (pvec i) * linForm8 cμ +
      (A1tilde *ᵥ b0) i + (B1tilde *ᵥ a0) i = 0 := by
    intro i
    have hi := congr_fun hbideg i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [hA0_b0 i, hpvec i] at hi
    have hfac : linForm8 cℓ *
        ((A0 *ᵥ (fun j => C (v₁ j))) i + C (pvec i) * linForm8 cμ +
         (A1tilde *ᵥ b0) i + (B1tilde *ᵥ a0) i) = 0 := by
      dsimp only [a0, b0]
      linear_combination hi
    exact (mul_eq_zero.mp hfac).resolve_left hℓ_ne
  have hρa0 : ∀ j : Fin 5, ρ (a0 j) = 0 := by
    intro j; simp [a0, map_add, map_mul, hρℓ, hρμ]
  have hρb0 : ∀ j : Fin 5, ρ (b0 j) = 0 := by
    intro j; simp [b0, map_add, map_mul, hρℓ, hρμ]
  have hmulVec_map : ∀ (M : Matrix (Fin 4) (Fin 5) (P8 K)) (w : Fin 5 → P8 K) (i : Fin 4),
      ((M.map ρ) *ᵥ (fun j => ρ (w j))) i = ρ ((M *ᵥ w) i) := by
    intro M w i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  constructor
  · ext i
    have h := congr_arg ρ (hstep_c i)
    simp only [map_add, map_mul, hρμ, mul_zero, add_zero, map_zero] at h
    have hA1 : ρ ((A1tilde *ᵥ b0) i) = 0 := by
      rw [← hmulVec_map]; simp [Matrix.mulVec, dotProduct, hρb0]
    have hB1 : ρ ((B1tilde *ᵥ a0) i) = 0 := by
      rw [← hmulVec_map]; simp [Matrix.mulVec, dotProduct, hρa0]
    rw [hA1, hB1, add_zero, add_zero] at h
    rw [hmulVec_map]; exact h
  · ext i
    have h := congr_arg ρ (hpvec i)
    simp only [map_mul, hρℓ, mul_zero] at h
    rw [hmulVec_map]; exact h

/-- Explicit basis-change lemma for Step 5(d): given two linearly independent vectors
`v₁, v₂ : Fin 5 → K`, there exist `5 × 5` matrices `G, H` over `K` such that `G * H = 1`
and the last two columns of `G` (indices 3 and 4) are `v₁` and `v₂`. -/
lemma exists_basis_change_last_two_cols {K : Type*} [Field K]
    (v₁ v₂ : Fin 5 → K)
    (hli : ∀ a b : K, (∀ i : Fin 5, a * v₁ i + b * v₂ i = 0) → a = 0 ∧ b = 0) :
    ∃ G H : Matrix (Fin 5) (Fin 5) K,
      G * H = 1 ∧ (∀ i : Fin 5, G i 3 = v₁ i) ∧ (∀ i : Fin 5, G i 4 = v₂ i) := by
  obtain ⟨r₁, r₂, hd⟩ := exists_minor_ne_zero_of_linIndep v₁ v₂ hli
  set d : K := v₁ r₁ * v₂ r₂ - v₁ r₂ * v₂ r₁
  have hrne : r₁ ≠ r₂ := by
    intro h; subst h; exact hd (by ring)
  have hcomp : ∃ s : Fin 3 → Fin 5,
      Function.Injective s ∧ (∀ t : Fin 3, s t ≠ r₁ ∧ s t ≠ r₂) := by
    have hcard : (Finset.univ.erase r₁ |>.erase r₂).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]
    let e := ((Finset.univ.erase r₁ |>.erase r₂).equivFinOfCardEq hcard).symm
    refine ⟨fun t => (e t).val, ?_, ?_⟩
    · intro a b hab
      exact e.injective (Subtype.ext hab)
    · intro t
      have hm := (e t).property
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      exact ⟨hm.2.1, hm.1⟩
  obtain ⟨s, hsinj, hsne⟩ := hcomp
  let G : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i j =>
    if j = 0 then (if i = s 0 then 1 else 0)
    else if j = 1 then (if i = s 1 then 1 else 0)
    else if j = 2 then (if i = s 2 then 1 else 0)
    else if j = 3 then v₁ i
    else v₂ i
  let c3 : Fin 5 → K := fun k =>
    if k = r₁ then v₂ r₂ / d else if k = r₂ then -v₂ r₁ / d else 0
  let c4 : Fin 5 → K := fun k =>
    if k = r₁ then -v₁ r₂ / d else if k = r₂ then v₁ r₁ / d else 0
  let H : Matrix (Fin 5) (Fin 5) K := Matrix.of fun j k =>
    if j = 0 then (if k = s 0 then 1 else 0) - v₁ (s 0) * c3 k - v₂ (s 0) * c4 k
    else if j = 1 then (if k = s 1 then 1 else 0) - v₁ (s 1) * c3 k - v₂ (s 1) * c4 k
    else if j = 2 then (if k = s 2 then 1 else 0) - v₁ (s 2) * c3 k - v₂ (s 2) * c4 k
    else if j = 3 then c3 k
    else c4 k
  have hcov : ∀ i : Fin 5, i = r₁ ∨ i = r₂ ∨ i = s 0 ∨ i = s 1 ∨ i = s 2 := by
    intro i
    by_cases h1 : i = r₁
    · exact Or.inl h1
    · by_cases h2 : i = r₂
      · exact Or.inr (Or.inl h2)
      · have hmem : i ∈ (Finset.univ : Finset (Fin 3)).image s := by
          have hsub : (Finset.univ : Finset (Fin 3)).image s ⊆ (Finset.univ.erase r₁).erase r₂ := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨(hsne t).2, Finset.mem_erase.mpr ⟨(hsne t).1, Finset.mem_univ _⟩⟩
          have hcard_eq : ((Finset.univ : Finset (Fin 3)).image s).card =
              ((Finset.univ.erase r₁).erase r₂).card := by
            rw [Finset.card_image_of_injective _ hsinj, Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r₂⟩),
                Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]
          rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)]
          exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
        rcases Finset.mem_image.mp hmem with ⟨t, _, rfl⟩
        fin_cases t
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨G, H, ?_, fun i => by simp [G], fun i => by simp [G]⟩
  apply Matrix.ext
  intro i k
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  have hs01 : s 0 ≠ s 1 := hsinj.ne (by decide)
  have hs02 : s 0 ≠ s 2 := hsinj.ne (by decide)
  have hs12 : s 1 ≠ s 2 := hsinj.ne (by decide)
  rcases hcov i with hi | hi | hi | hi | hi <;> rw [hi]
  · simp only [G, H, Matrix.of_apply, (hsne 0).1.symm, (hsne 1).1.symm, (hsne 2).1.symm,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add]
    by_cases hk1 : k = r₁
    · subst hk1
      simp only [c3, c4, ↓reduceIte, Matrix.one_apply_eq]
      field_simp [hd]; dsimp only [d]; ring
    · by_cases hk2 : k = r₂
      · subst hk2
        simp only [c3, c4, hrne.symm, ↓reduceIte, Matrix.one_apply_ne hrne]
        field_simp [hd]; ring
      · simp only [c3, c4, hk1, hk2, ↓reduceIte, mul_zero, add_zero, Matrix.one_apply_ne (Ne.symm hk1)]
  · simp only [G, H, Matrix.of_apply, (hsne 0).2.symm, (hsne 1).2.symm, (hsne 2).2.symm,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_add]
    by_cases hk1 : k = r₁
    · subst hk1
      simp only [c3, c4, ↓reduceIte, Matrix.one_apply_ne hrne.symm]
      field_simp [hd]; ring
    · by_cases hk2 : k = r₂
      · subst hk2
        simp only [c3, c4, hrne.symm, ↓reduceIte, Matrix.one_apply_eq]
        field_simp [hd]; dsimp only [d]; ring
      · simp only [c3, c4, hk1, hk2, ↓reduceIte, mul_zero, add_zero, Matrix.one_apply_ne (Ne.symm hk2)]
  · simp only [G, H, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs01, hs02,
      one_mul, zero_mul, add_zero]
    by_cases hk : k = s 0
    · subst hk; simp only [↓reduceIte, Matrix.one_apply_eq]; ring
    · simp only [hk, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hk)]; ring
  · simp only [G, H, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs01.symm, hs12,
      one_mul, zero_mul, zero_add, add_zero]
    by_cases hk : k = s 1
    · subst hk; simp only [↓reduceIte, Matrix.one_apply_eq]; ring
    · simp only [hk, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hk)]; ring
  · simp only [G, H, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, hs02.symm, hs12.symm,
      one_mul, zero_mul, zero_add]
    by_cases hk : k = s 2
    · subst hk; simp only [↓reduceIte, Matrix.one_apply_eq]; ring
    · simp only [hk, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hk)]; ring

/-- Step 5(d): If `T_S = A_S * B_S` (`4 × 5` by `5 × 4` over `R`) and `A_S` kills two
linearly independent constant vectors `v₁, v₂ : Fin 5 → K` (mapped via `ι : K →+* R`),
then `T_S` factors through width 3 (`T_S = A_tilde * B_tilde`) and `T_S.det = 0`. -/
theorem step5d_width3_factorization_and_det_zero {K : Type*} [Field K]
    {R : Type*} [CommRing R] (ι : K →+* R)
    (T_S : Matrix (Fin 4) (Fin 4) R)
    (A_S : Matrix (Fin 4) (Fin 5) R) (B_S : Matrix (Fin 5) (Fin 4) R)
    (hT : T_S = A_S * B_S)
    (v₁ v₂ : Fin 5 → K)
    (hli : ∀ a b : K, (∀ i : Fin 5, a * v₁ i + b * v₂ i = 0) → a = 0 ∧ b = 0)
    (hv₁ : A_S *ᵥ (fun j => ι (v₁ j)) = 0)
    (hv₂ : A_S *ᵥ (fun j => ι (v₂ j)) = 0) :
    (∃ (A_tilde : Matrix (Fin 4) (Fin 3) R) (B_tilde : Matrix (Fin 3) (Fin 4) R),
      T_S = A_tilde * B_tilde) ∧
    T_S.det = 0 := by
  obtain ⟨G, H, hGH, hG3, hG4⟩ := exists_basis_change_last_two_cols v₁ v₂ hli
  let G_R : Matrix (Fin 5) (Fin 5) R := G.map ι
  let H_R : Matrix (Fin 5) (Fin 5) R := H.map ι
  have hGHR : G_R * H_R = 1 := by
    apply Matrix.ext; intro i j
    have hij := congr_fun (congr_fun hGH i) j
    have hmap := congr_arg ι hij
    simp only [G_R, H_R, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] at hmap ⊢
    by_cases h : i = j
    · subst h; simpa using hmap
    · simpa [h] using hmap
  let A' : Matrix (Fin 4) (Fin 5) R := A_S * G_R
  let B' : Matrix (Fin 5) (Fin 4) R := H_R * B_S
  have hcol3 : ∀ i : Fin 4, A' i 3 = 0 := by
    intro i
    have h := congr_fun hv₁ i
    simpa [A', G_R, Matrix.mul_apply, Matrix.mulVec, dotProduct, hG3] using h
  have hcol4 : ∀ i : Fin 4, A' i 4 = 0 := by
    intro i
    have h := congr_fun hv₂ i
    simpa [A', G_R, Matrix.mul_apply, Matrix.mulVec, dotProduct, hG4] using h
  let inc : Fin 3 → Fin 5 := Fin.castLE (by decide)
  let A_tilde : Matrix (Fin 4) (Fin 3) R := A'.submatrix id inc
  let B_tilde : Matrix (Fin 3) (Fin 4) R := B'.submatrix inc id
  have hfac : T_S = A_tilde * B_tilde := by
    have hAB' : T_S = A' * B' := by
      calc T_S = A_S * B_S := hT
        _ = A_S * ((1 : Matrix (Fin 5) (Fin 5) R) * B_S) := by rw [Matrix.one_mul]
        _ = A_S * ((G_R * H_R) * B_S) := by rw [hGHR]
        _ = (A_S * G_R) * (H_R * B_S) := by simp [Matrix.mul_assoc]
    rw [hAB']
    apply Matrix.ext; intro i j
    simp [A_tilde, B_tilde, inc, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
      hcol3, hcol4]
  have hdet : T_S.det = 0 := by
    let A4 : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i k =>
      if h : k.val < 3 then A_tilde i ⟨k.val, h⟩ else 0
    let B4 : Matrix (Fin 4) (Fin 4) R := Matrix.of fun k j =>
      if h : k.val < 3 then B_tilde ⟨k.val, h⟩ j else 0
    have hT4 : T_S = A4 * B4 := by
      rw [hfac]
      apply Matrix.ext; intro i j
      simp [A4, B4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [hT4, Matrix.det_mul]
    have hA4det : A4.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 3 (fun i => by simp [A4])
    rw [hA4det, zero_mul]
  exact ⟨⟨A_tilde, B_tilde, hfac⟩, hdet⟩

/-- Complete Step 5 (non-orthogonal case): combines (a), (b), (c), and (d) to show that
in the non-orthogonal constant-kernel configuration, `T|_S` admits a width-3 factorization
and has vanishing determinant `det(T|_S) = 0`. -/
theorem step5_non_orthogonal_width3_and_det_zero {K : Type*} [Field K]
    {R : Type*} [CommRing R]
    (cℓ cμ : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0)
    (A0c : Fin 4 → Fin 5 → Fin 8 → K)
    (A1tilde B1tilde : Matrix (Fin 4) (Fin 5) (P8 K))
    (z₁ z₂ v₁ v₂ : Fin 5 → K)
    (hab : ∑ i : Fin 5,
      (C (z₁ i) * linForm8 cℓ + C (z₂ i) * linForm8 cμ) *
      (C (v₁ i) * linForm8 cℓ + C (v₂ i) * linForm8 cμ) = 0)
    (hγ : ∑ i : Fin 5, z₁ i * v₂ i ≠ 0)
    (hbideg :
      let A0 : Matrix (Fin 4) (Fin 5) (P8 K) := Matrix.of fun i j => linForm8 (A0c i j)
      let a0 : Fin 5 → P8 K := fun j => C (z₁ j) * linForm8 cℓ + C (z₂ j) * linForm8 cμ
      let b0 : Fin 5 → P8 K := fun j => C (v₁ j) * linForm8 cℓ + C (v₂ j) * linForm8 cμ
      A0 *ᵥ b0 + linForm8 cℓ • (A1tilde *ᵥ b0 + B1tilde *ᵥ a0) = 0)
    (ρ : P8 K →+* R)
    (hρℓ : ρ (linForm8 cℓ) = 0) (hρμ : ρ (linForm8 cμ) = 0)
    (T_S : Matrix (Fin 4) (Fin 4) R) (B_S : Matrix (Fin 5) (Fin 4) R)
    (hT : T_S = (Matrix.of fun i j => linForm8 (A0c i j)).map ρ * B_S) :
    (∃ (A_tilde : Matrix (Fin 4) (Fin 3) R) (B_tilde : Matrix (Fin 3) (Fin 4) R),
      T_S = A_tilde * B_tilde) ∧
    T_S.det = 0 := by
  obtain ⟨h11, h22, h12⟩ := step5a_skew_pairing_and_linIndep cℓ cμ hli z₁ z₂ v₁ v₂ hab
  have hvli := step5a_v1_v2_linIndep z₁ z₂ v₁ v₂ h11 h22 h12 hγ
  obtain ⟨hv₁, hv₂⟩ := step5bc_two_constant_kernel_vectors cℓ cμ hli A0c A1tilde B1tilde
    z₁ z₂ v₁ v₂ hbideg ρ hρℓ hρμ
  exact step5d_width3_factorization_and_det_zero (ρ.comp MvPolynomial.C)
    T_S ((Matrix.of fun i j => linForm8 (A0c i j)).map ρ) B_S hT v₁ v₂ hvli hv₁ hv₂

/-- Corollary connecting Step 5 to `Perm4.ModelAgreement.cofactorTensor4`:
for any restriction `ρ : PairPoly →+* R` to `S = {ℓ₀ = μ₀ = 0}` into a domain `R` of char ≠ 2,
the non-orthogonal case forces `ρ F8 = 0` (i.e., `S ⊆ {F8 = 0}`) and a width-3 factorization
of `cofactorTensor4.map ρ`. -/
theorem step5_cofactorTensor4_F8_vanishes
    {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    (cℓ cμ : Fin 8 → ℂ)
    (hli : ∀ a b : ℂ, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0)
    (A0c : Fin 4 → Fin 5 → Fin 8 → ℂ)
    (A1tilde B1tilde : Matrix (Fin 4) (Fin 5) Perm4.ModelAgreement.PairPoly)
    (z₁ z₂ v₁ v₂ : Fin 5 → ℂ)
    (hab : ∑ i : Fin 5,
      (C (z₁ i) * linForm8 cℓ + C (z₂ i) * linForm8 cμ) *
      (C (v₁ i) * linForm8 cℓ + C (v₂ i) * linForm8 cμ) = 0)
    (hγ : ∑ i : Fin 5, z₁ i * v₂ i ≠ 0)
    (hbideg :
      let A0 : Matrix (Fin 4) (Fin 5) (P8 ℂ) := Matrix.of fun i j => linForm8 (A0c i j)
      let a0 : Fin 5 → P8 ℂ := fun j => C (z₁ j) * linForm8 cℓ + C (z₂ j) * linForm8 cμ
      let b0 : Fin 5 → P8 ℂ := fun j => C (v₁ j) * linForm8 cℓ + C (v₂ j) * linForm8 cμ
      A0 *ᵥ b0 + linForm8 cℓ • (A1tilde *ᵥ b0 + B1tilde *ᵥ a0) = 0)
    (ρ : Perm4.ModelAgreement.PairPoly →+* R)
    (hρℓ : ρ (linForm8 cℓ) = 0) (hρμ : ρ (linForm8 cμ) = 0)
    (B_S : Matrix (Fin 5) (Fin 4) R)
    (hT : Perm4.ModelAgreement.cofactorTensor4.map ρ =
      (Matrix.of fun i j => linForm8 (A0c i j)).map ρ * B_S) :
    (∃ (A_tilde : Matrix (Fin 4) (Fin 3) R) (B_tilde : Matrix (Fin 3) (Fin 4) R),
      Perm4.ModelAgreement.cofactorTensor4.map ρ = A_tilde * B_tilde) ∧
    ρ Perm4.ModelAgreement.F8 = 0 := by
  obtain ⟨hw3, hdet⟩ := step5_non_orthogonal_width3_and_det_zero cℓ cμ hli A0c A1tilde B1tilde
    z₁ z₂ v₁ v₂ hab hγ hbideg ρ hρℓ hρμ (Perm4.ModelAgreement.cofactorTensor4.map ρ) B_S hT
  refine ⟨hw3, ?_⟩
  have hdet' : ρ Perm4.ModelAgreement.cofactorTensor4.det = 0 := by
    have hmapdet : ρ Perm4.ModelAgreement.cofactorTensor4.det =
        (Perm4.ModelAgreement.cofactorTensor4.map ρ).det :=
      RingHom.map_det ρ Perm4.ModelAgreement.cofactorTensor4
    rw [hmapdet, hdet]
  rw [Perm4.ModelAgreement.cofactorTensor4_det_eq_neg_four_F8, map_mul, map_neg, map_ofNat] at hdet'
  have hneg4 : (-(4 : R)) ≠ 0 := by
    have h4 : (4 : R) = 2 * 2 := by norm_num
    rw [neg_ne_zero, h4]
    exact mul_ne_zero h2 h2
  exact (mul_eq_zero.mp hdet').resolve_left hneg4

end

end Perm4.NonOrthogonal
