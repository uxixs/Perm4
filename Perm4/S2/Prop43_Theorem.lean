import Mathlib
import Perm4.S2.Prop43_Full

open BigOperators MvPolynomial

namespace Perm4S2

noncomputable section

variable {K : Type*} [Field K]

/-- Join `(x, y) : (Fin 4 → K) × (Fin 4 → K)` into `Fin 8 → K`. -/
def join8 (x y : Fin 4 → K) : Fin 8 → K :=
  fun i => if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩

/-- Split `v : Fin 8 → K` into its `x`-part `Fin 4 → K`. -/
def splitX (v : Fin 8 → K) : Fin 4 → K := fun i => v ⟨i.val, by omega⟩

/-- Split `v : Fin 8 → K` into its `y`-part `Fin 4 → K`. -/
def splitY (v : Fin 8 → K) : Fin 4 → K := fun i => v ⟨i.val + 4, by omega⟩

lemma join8_split (v : Fin 8 → K) : join8 (splitX v) (splitY v) = v := by
  funext i
  fin_cases i <;> rfl

lemma sum_fin8_join8 (ℓ : Fin 8 → K) (x y : Fin 4 → K) :
    (∑ m : Fin 8, ℓ m * join8 x y m) =
      (∑ i : Fin 4, splitX ℓ i * x i) + (∑ j : Fin 4, splitY ℓ j * y j) := by
  simp [Fin.sum_univ_eight, Fin.sum_univ_four, join8, splitX, splitY]
  ring

lemma eval_F8_swap_join8 (x y : Fin 4 → K) :
    MvPolynomial.eval (join8 y x) (F8 K) = MvPolynomial.eval (join8 x y) (F8 K) :=
  eval_F8_swap x y

/-- Subspace avoidance on an arbitrary `Finset (Fin 4)` over an infinite field. -/
lemma exists_nonzero_on_finset [Infinite K]
    (W : Submodule K (Fin 4 → K)) (S : Finset (Fin 4))
    (hnot : ∀ k ∈ S, ∃ w ∈ W, w k ≠ 0) :
    ∃ x ∈ W, ∀ k ∈ S, x k ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases ih (fun k hk => hnot k (Finset.mem_insert_of_mem hk)) with ⟨u, huW, hu⟩
    rcases hnot a (Finset.mem_insert_self a s) with ⟨v, hvW, hva⟩
    let bad : Finset K := (insert a s).image (fun k => if v k = 0 then 0 else -u k / v k)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨u + t • v, W.add_mem huW (W.smul_mem t hvW), fun k hk => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    intro hzero
    by_cases hvk : v k = 0
    · rw [hvk, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hva hvk
      · exact hu k hks hzero
    · have ht_eq : t = -u k / v k := by
        apply eq_div_of_mul_eq hvk
        linear_combination hzero
      apply ht
      rw [Finset.mem_image]
      exact ⟨k, hk, by simp [hvk, ht_eq]⟩

/-- Two linearly independent vectors in `Fin 4 → K` have a nonzero 2×2 minor. -/
lemma exists_minor_ne_zero_fin4 (u v : Fin 4 → K)
    (hli : ∀ a b : K, (∀ i : Fin 4, a * u i + b * v i = 0) → a = 0 ∧ b = 0) :
    ∃ i j : Fin 4, u i * v j - u j * v i ≠ 0 := by
  by_contra hall
  push Not at hall
  have hu_ne : ∃ i₀ : Fin 4, u i₀ ≠ 0 := by
    by_contra hu0; push Not at hu0
    exact one_ne_zero (hli 1 0 (fun i => by simp [hu0 i])).1
  rcases hu_ne with ⟨i₀, hi₀⟩
  have hrel : ∀ j : Fin 4, (-v i₀) * u j + u i₀ * v j = 0 := fun j => by
    have h := hall i₀ j; linear_combination h
  exact hi₀ (hli (-v i₀) (u i₀) hrel).2

/-- The common kernel of two linearly independent functionals on `Fin 4 → K` has `finrank = 2`. -/
lemma finrank_ker_two_forms (α₁ α₂ : Fin 4 → K)
    (hli : ∀ a b : K, (∀ i : Fin 4, a * α₁ i + b * α₂ i = 0) → a = 0 ∧ b = 0) :
    let φ : (Fin 4 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun x => ![∑ m : Fin 4, α₁ m * x m, ∑ m : Fin 4, α₂ m * x m]
        map_add' := fun x y => by
          funext r; fin_cases r <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          funext r; fin_cases r <;> simp [Finset.mul_sum, mul_left_comm] }
    Module.finrank K (LinearMap.ker φ) = 2 := by
  intro φ
  obtain ⟨i, j, hd⟩ := exists_minor_ne_zero_fin4 α₁ α₂ hli
  have hij : i ≠ j := by intro h; subst h; exact hd (by ring)
  set d : K := α₁ i * α₂ j - α₁ j * α₂ i
  have hsurj : Function.Surjective φ := by
    intro y
    let x : Fin 4 → K := fun m =>
      if m = i then (α₂ j * y 0 - α₁ j * y 1) / d
      else if m = j then (-α₂ i * y 0 + α₁ i * y 1) / d
      else 0
    refine ⟨x, ?_⟩
    have hsum : ∀ (f : Fin 4 → K),
        (∑ m : Fin 4, f m * x m) = f i * x i + f j * x j := by
      intro f
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 4)))]
      · rw [Finset.sum_pair hij]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [x, hm.1, hm.2]
    funext r; fin_cases r
    · change ∑ m : Fin 4, α₁ m * x m = y 0
      rw [hsum]
      simp only [x, ↓reduceIte, hij.symm]
      field_simp [hd]; dsimp only [d]; ring
    · change ∑ m : Fin 4, α₂ m * x m = y 1
      rw [hsum]
      simp only [x, ↓reduceIte, hij.symm]
      field_simp [hd]; dsimp only [d]; ring
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  have h4 : Module.finrank K (Fin 4 → K) = 4 := by simp
  have h2 : Module.finrank K (Fin 2 → K) = 2 := by simp
  rw [h4, h2] at hrn
  omega

/-- A hyperplane `{α · x = 0}` with at least two nonzero coordinates meets `(Kˣ)⁴`. -/
lemma exists_torus_of_two_nonzero [Infinite K] (α : Fin 4 → K)
    (h2nz : ∃ i j : Fin 4, i ≠ j ∧ α i ≠ 0 ∧ α j ≠ 0) :
    ∃ x : Fin 4 → K, (∀ k : Fin 4, x k ≠ 0) ∧ (∑ m : Fin 4, α m * x m = 0) := by
  let φ : (Fin 4 → K) →ₗ[K] K :=
    { toFun := fun x => ∑ m : Fin 4, α m * x m
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  have hnot : ∀ k : Fin 4, ∃ w ∈ LinearMap.ker φ, w k ≠ 0 := by
    intro k
    rcases h2nz with ⟨i, j, hij, hi, hj⟩
    by_cases hki : k = i
    · subst hki
      let w : Fin 4 → K := fun m => if m = k then α j else if m = j then -α k else 0
      refine ⟨w, ?_, by simp [w, hj]⟩
      rw [LinearMap.mem_ker]
      change ∑ m : Fin 4, α m * w m = 0
      rw [← Finset.sum_subset (Finset.subset_univ ({k, j} : Finset (Fin 4)))]
      · rw [Finset.sum_pair hij]; simp [w, hij.symm]; ring
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [w, hm.1, hm.2]
    · by_cases hkj : k = j
      · subst hkj
        let w : Fin 4 → K := fun m => if m = i then -α k else if m = k then α i else 0
        refine ⟨w, ?_, by simp [w, hij.symm, hi]⟩
        rw [LinearMap.mem_ker]
        change ∑ m : Fin 4, α m * w m = 0
        rw [← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset (Fin 4)))]
        · rw [Finset.sum_pair hij]; simp [w, hij.symm]; ring
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [w, hm.1, hm.2]
      · -- `k ∉ {i, j}`: pick `w` with `w k = 1`, `w i = -α k / α i`, others 0.
        let w : Fin 4 → K := fun m => if m = k then 1 else if m = i then -α k / α i else 0
        refine ⟨w, ?_, by simp [w]⟩
        rw [LinearMap.mem_ker]
        change ∑ m : Fin 4, α m * w m = 0
        rw [← Finset.sum_subset (Finset.subset_univ ({k, i} : Finset (Fin 4)))]
        · rw [Finset.sum_pair hki]; simp [w, Ne.symm hki]; field_simp [hi]; ring
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          simp [w, hm.1, hm.2]
  rcases exists_torus_mem_of_not_subset_coord (LinearMap.ker φ) hnot with ⟨x, hxker, hxt⟩
  exact ⟨x, hxt, hxker⟩

/-- Any nonzero linear form `α : Fin 4 → K` is either a single coordinate or meets `(Kˣ)⁴`. -/
lemma single_coord_or_meets_torus [Infinite K] (α : Fin 4 → K) (hα : α ≠ 0) :
    (∃ k : Fin 4, α k ≠ 0 ∧ ∀ m : Fin 4, m ≠ k → α m = 0) ∨
    (∃ x : Fin 4 → K, (∀ k : Fin 4, x k ≠ 0) ∧ (∑ m : Fin 4, α m * x m = 0)) := by
  have ⟨i, hi⟩ : ∃ i : Fin 4, α i ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  by_cases h2 : ∃ j : Fin 4, j ≠ i ∧ α j ≠ 0
  · rcases h2 with ⟨j, hji, hj⟩
    right; exact exists_torus_of_two_nonzero α ⟨i, j, hji.symm, hi, hj⟩
  · push Not at h2
    left; exact ⟨i, hi, h2⟩

/-! ### Case Analyses for Proposition 4.3 (Prop 6.11) -/

/-- Case (2, 0): two pure-`x` linearly independent forms killing `F8` force `x_i = x_j = 0`. -/
lemma prop43_case20 [Infinite K] (h2 : (2 : K) ≠ 0)
    (α₁ α₂ : Fin 4 → K)
    (hli : ∀ a b : K, (∀ i : Fin 4, a * α₁ i + b * α₂ i = 0) → a = 0 ∧ b = 0)
    (hvan : ∀ x y : Fin 4 → K,
      (∑ m : Fin 4, α₁ m * x m = 0) → (∑ m : Fin 4, α₂ m * x m = 0) →
      MvPolynomial.eval (join8 x y) (F8 K) = 0) :
    ∃ i j : Fin 4, i ≠ j ∧
      ∀ x : Fin 4 → K, (∑ m : Fin 4, α₁ m * x m = 0 ∧ ∑ m : Fin 4, α₂ m * x m = 0) ↔
        (x i = 0 ∧ x j = 0) := by
  let φ : (Fin 4 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun x => ![∑ m : Fin 4, α₁ m * x m, ∑ m : Fin 4, α₂ m * x m]
      map_add' := fun x y => by funext r; fin_cases r <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext r; fin_cases r <;> simp [Finset.mul_sum, mul_left_comm] }
  have hmem_ker : ∀ x : Fin 4 → K, x ∈ LinearMap.ker φ ↔
      (∑ m : Fin 4, α₁ m * x m = 0 ∧ ∑ m : Fin 4, α₂ m * x m = 0) := fun x => by
    rw [LinearMap.mem_ker]
    constructor
    · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
    · rintro ⟨h1, h2⟩; funext r; fin_cases r <;> simpa [φ]
  -- Step 1: `ker φ` cannot meet `(Kˣ)⁴`, so some coordinate `x_i` vanishes on `ker φ`.
  have hi_ex : ∃ i : Fin 4, ∀ w ∈ LinearMap.ker φ, w i = 0 := by
    by_contra hnot
    push Not at hnot
    rcases exists_torus_mem_of_not_subset_coord (LinearMap.ker φ) hnot with ⟨x0, hx0ker, hx0t⟩
    have hF0 : F8AtX x0 = 0 := by
      apply MvPolynomial.funext; intro y
      rw [map_zero, eval_F8AtX]
      exact hvan x0 y ((hmem_ker x0).mp hx0ker).1 ((hmem_ker x0).mp hx0ker).2
    exact (F8AtX_irreducible h2 x0 hx0t).ne_zero hF0
  rcases hi_ex with ⟨i, hi⟩
  -- Step 2: Among the remaining 3 coordinates `Finset.univ.erase i`, some `x_j` also vanishes on `ker φ`.
  have hj_ex : ∃ j ∈ Finset.univ.erase i, ∀ w ∈ LinearMap.ker φ, w j = 0 := by
    by_contra hnot
    push Not at hnot
    rcases exists_nonzero_on_finset (LinearMap.ker φ) (Finset.univ.erase i) hnot with ⟨w, hwker, hwnz⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap i 0
    let w' : Fin 4 → K := w ∘ σ
    have hw'0 : w' 0 = 0 := by simp [w', σ, hi w hwker]
    have hw'1 : w' 1 ≠ 0 := hwnz (σ 1) (Finset.mem_erase.mpr ⟨by
      intro h; have := congrArg σ h; simp [σ] at this, Finset.mem_univ _⟩)
    have hw'2 : w' 2 ≠ 0 := hwnz (σ 2) (Finset.mem_erase.mpr ⟨by
      intro h; have := congrArg σ h; simp [σ] at this, Finset.mem_univ _⟩)
    have hw'3 : w' 3 ≠ 0 := hwnz (σ 3) (Finset.mem_erase.mpr ⟨by
      intro h; have := congrArg σ h; simp [σ] at this, Finset.mem_univ _⟩)
    let y' : Fin 4 → K := ![1, 0, 1, 1]
    have hF0 : MvPolynomial.eval (join8 w' y') (F8 K) = 0 := by
      have hperm := eval_F8_perm σ w (y' ∘ σ.symm)
      have heq : (fun m : Fin 8 => if h : m.val < 4 then w (σ ⟨m.val, h⟩) else (y' ∘ σ.symm) (σ ⟨m.val - 4, by omega⟩)) =
          join8 w' y' := by
        funext m; dsimp only [join8, w', Function.comp_apply]
        split_ifs with h
        · rfl
        · simp
      rw [← heq, hperm]
      exact hvan w (y' ∘ σ.symm) ((hmem_ker w).mp hwker).1 ((hmem_ker w).mp hwker).2
    have hval : MvPolynomial.eval (join8 w' y') (F8 K) = w' 1 ^ 2 * w' 2 * w' 3 := by
      simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4, join8, y', hw'0]
      ring
    rw [hval] at hF0
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hw'1) hw'2) hw'3 hF0
  rcases hj_ex with ⟨j, hjmem, hj⟩
  have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
  -- Step 3: Both `ker φ` and `{x | x i = 0 ∧ x j = 0}` have finrank 2 and `ker φ ≤ {x | x i = 0 ∧ x j = 0}`.
  let ψ : (Fin 4 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun x => ![x i, x j]
      map_add' := fun x y => by funext r; fin_cases r <;> simp
      map_smul' := fun c x => by funext r; fin_cases r <;> simp }
  have hle : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro w hw
    rw [LinearMap.mem_ker]
    funext r; fin_cases r
    · exact hi w hw
    · exact hj w hw
  have hrank_φ : Module.finrank K (LinearMap.ker φ) = 2 := finrank_ker_two_forms α₁ α₂ hli
  have hrank_ψ : Module.finrank K (LinearMap.ker ψ) = 2 := by
    have hsurj : Function.Surjective ψ := fun y =>
      ⟨fun m => if m = i then y 0 else if m = j then y 1 else 0, by
        funext r; fin_cases r <;> simp [ψ, hji]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
    have h4 : Module.finrank K (Fin 4 → K) = 4 := by simp
    have h2 : Module.finrank K (Fin 2 → K) = 2 := by simp
    rw [h4, h2] at hrn
    omega
  have heq_sub : LinearMap.ker φ = LinearMap.ker ψ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_φ, hrank_ψ])
  refine ⟨i, j, hji.symm, fun x => ?_⟩
  rw [← hmem_ker x, heq_sub, LinearMap.mem_ker]
  constructor
  · intro h; exact ⟨by simpa [ψ] using congrFun h 0, by simpa [ψ] using congrFun h 1⟩
  · rintro ⟨h1, h2⟩; funext r; fin_cases r <;> simpa [ψ]

/-- Case (1, 1): one pure-`x` and one pure-`y` nonzero form killing `F8` force `V_k = {x_k = y_k = 0}`. -/
lemma prop43_case11 [Infinite K] (h2 : (2 : K) ≠ 0)
    (α β : Fin 4 → K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hvan : ∀ x y : Fin 4 → K,
      (∑ m : Fin 4, α m * x m = 0) → (∑ m : Fin 4, β m * y m = 0) →
      MvPolynomial.eval (join8 x y) (F8 K) = 0) :
    ∃ k : Fin 4,
      (∀ x : Fin 4 → K, (∑ m : Fin 4, α m * x m = 0) ↔ x k = 0) ∧
      (∀ y : Fin 4 → K, (∑ m : Fin 4, β m * y m = 0) ↔ y k = 0) := by
  have hβ_nz : ∃ l0 : Fin 4, β l0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hβ (funext hall)
  rcases hβ_nz with ⟨l0, hl0⟩
  have hα_single : ∃ k : Fin 4, α k ≠ 0 ∧ ∀ m : Fin 4, m ≠ k → α m = 0 := by
    rcases single_coord_or_meets_torus α hα with hsingle | ⟨x0, hx0t, hx00⟩
    · exact hsingle
    · exfalso
      have hdvd : ((∑ i : Fin 4, C (β i) * X i) + C 0) ∣ F8AtX x0 :=
        linAff_dvd_of_eval_zero β 0 l0 hl0 (F8AtX x0) fun y hy => by
          rw [eval_F8AtX]
          exact hvan x0 y hx00 (by simpa using hy)
      exact not_linAff_dvd_F8AtX h2 x0 hx0t β 0 l0 hl0 hdvd
  have hα_nz : ∃ k0 : Fin 4, α k0 ≠ 0 := by
    rcases hα_single with ⟨k, hk, _⟩; exact ⟨k, hk⟩
  rcases hα_nz with ⟨k0, hk0⟩
  have hβ_single : ∃ l : Fin 4, β l ≠ 0 ∧ ∀ m : Fin 4, m ≠ l → β m = 0 := by
    rcases single_coord_or_meets_torus β hβ with hsingle | ⟨y0, hy0t, hy00⟩
    · exact hsingle
    · exfalso
      have hdvd : ((∑ i : Fin 4, C (α i) * X i) + C 0) ∣ F8AtX y0 :=
        linAff_dvd_of_eval_zero α 0 k0 hk0 (F8AtX y0) fun x hx => by
          rw [eval_F8AtX, eval_F8_swap]
          exact hvan x y0 (by simpa using hx) hy00
      exact not_linAff_dvd_F8AtX h2 y0 hy0t α 0 k0 hk0 hdvd
  rcases hα_single with ⟨k, hk, hk_other⟩
  rcases hβ_single with ⟨l, hl, hl_other⟩
  have hα_iff : ∀ x : Fin 4 → K, (∑ m : Fin 4, α m * x m = 0) ↔ x k = 0 := fun x => by
    rw [Finset.sum_eq_single k (fun m _ hmk => by simp [hk_other m hmk]) (fun h => absurd (Finset.mem_univ k) h)]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hk, fun h => by simp [h]⟩
  have hβ_iff : ∀ y : Fin 4 → K, (∑ m : Fin 4, β m * y m = 0) ↔ y l = 0 := fun y => by
    rw [Finset.sum_eq_single l (fun m _ hml => by simp [hl_other m hml]) (fun h => absurd (Finset.mem_univ l) h)]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hl, fun h => by simp [h]⟩
  have hkl : k = l := by
    by_contra hne
    -- Construct `x` with `x k = 0, x_{m≠k} = 1`, `y` with `y l = 0, y_{m≠l} = 1`:
    let x : Fin 4 → K := fun m => if m = k then 0 else 1
    let y : Fin 4 → K := fun m => if m = l then 0 else 1
    have hF0 : MvPolynomial.eval (join8 x y) (F8 K) = 0 :=
      hvan x y ((hα_iff x).mpr (by simp [x])) ((hβ_iff y).mpr (by simp [y]))
    -- Permute `k ↦ 0` and `l ↦ 1`:
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap k 0
    have hl1 : σ1 l ≠ 0 := by
      intro h; apply hne
      have := congrArg σ1 h; simpa [σ1] using this.symm
    let σ2 : Equiv.Perm (Fin 4) := Equiv.swap (σ1 l) 1
    let σ : Equiv.Perm (Fin 4) := σ2.symm.trans σ1.symm
    have hσ2_0 : σ2 0 = 0 := by
      simp only [σ2]
      exact Equiv.swap_apply_of_ne_of_ne hl1.symm (by decide)
    have hσ0 : σ 0 = k := by
      change σ1.symm (σ2.symm 0) = k
      have h20 : σ2.symm 0 = 0 := by
        have := congrArg σ2.symm hσ2_0; simpa using this.symm
      rw [h20]; simp [σ1]
    have hσ1 : σ 1 = l := by
      change σ1.symm (σ2.symm 1) = l
      have h21 : σ2.symm 1 = σ1 l := by simp [σ2]
      rw [h21]; simp [σ1]
    have hxσ : x ∘ σ = ![0, 1, 1, 1] := by
      funext m
      have hm0 : σ m = k ↔ m = 0 := ⟨fun h => σ.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
      change (if σ m = k then (0 : K) else 1) = ![0, 1, 1, 1] m
      rw [if_congr hm0 rfl rfl]
      fin_cases m <;> simp
    have hyσ : y ∘ σ = ![1, 0, 1, 1] := by
      funext m
      have hm1 : σ m = l ↔ m = 1 := ⟨fun h => σ.injective (h.trans hσ1.symm), fun h => h ▸ hσ1⟩
      change (if σ m = l then (0 : K) else 1) = ![1, 0, 1, 1] m
      rw [if_congr hm1 rfl rfl]
      fin_cases m <;> simp
    have hperm := eval_F8_perm σ x y
    have hjoin : (fun i : Fin 8 => if h : i.val < 4 then x (σ ⟨i.val, h⟩) else y (σ ⟨i.val - 4, by omega⟩)) =
        join8 ![0, 1, 1, 1] ![1, 0, 1, 1] := by
      funext i; dsimp only [join8]
      split_ifs with h
      · exact congrFun hxσ ⟨i.val, h⟩
      · exact congrFun hyσ ⟨i.val - 4, by omega⟩
    rw [hjoin] at hperm
    have hval : MvPolynomial.eval (join8 (![0, 1, 1, 1] : Fin 4 → K) ![1, 0, 1, 1]) (F8 K) = 1 := by
      simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4, join8]
    rw [hval] at hperm
    exact one_ne_zero (hperm.trans hF0)
  subst hkl
  exact ⟨k, hα_iff, hβ_iff⟩

/-- Case (1, 0): one pure-`x` form `α` and one mixed form `(mx, my)` with `my ≠ 0, mx ∉ K·α`. -/
lemma prop43_case10 [Infinite K] (h2 : (2 : K) ≠ 0)
    (α mx my : Fin 4 → K) (hα : α ≠ 0) (hmy : my ≠ 0)
    (hmx_indep : ∀ c : K, mx ≠ c • α)
    (hvan : ∀ x y : Fin 4 → K,
      (∑ m : Fin 4, α m * x m = 0) →
      (∑ m : Fin 4, mx m * x m) + (∑ m : Fin 4, my m * y m) = 0 →
      MvPolynomial.eval (join8 x y) (F8 K) = 0) : False := by
  have ⟨l0, hl0⟩ : ∃ l0 : Fin 4, my l0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hmy (funext hall)
  have hα_single : ∃ k : Fin 4, α k ≠ 0 ∧ ∀ m : Fin 4, m ≠ k → α m = 0 := by
    rcases single_coord_or_meets_torus α hα with hsingle | ⟨x0, hx0t, hx00⟩
    · exact hsingle
    · exfalso
      let d : K := ∑ m : Fin 4, mx m * x0 m
      have hdvd : ((∑ i : Fin 4, C (my i) * X i) + C d) ∣ F8AtX x0 :=
        linAff_dvd_of_eval_zero my d l0 hl0 (F8AtX x0) fun y hy => by
          rw [eval_F8AtX]
          exact hvan x0 y hx00 (by linear_combination hy)
      exact not_linAff_dvd_F8AtX h2 x0 hx0t my d l0 hl0 hdvd
  rcases hα_single with ⟨k, hk, hk_other⟩
  -- Permute `k ↦ 0` via `σ = Equiv.swap k 0`:
  let σ : Equiv.Perm (Fin 4) := Equiv.swap k 0
  let mx' : Fin 3 → K := ![mx (σ 1), mx (σ 2), mx (σ 3)]
  let my' : Fin 4 → K := my ∘ σ
  have hmx'_ne : ∃ i : Fin 3, mx' i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hmx_indep (mx k / α k)
    funext m
    by_cases hmk : m = k
    · subst hmk; simp [div_mul_cancel₀ _ hk]
    · have hσm : σ m ≠ 0 := by
        intro h; apply hmk; have := congrArg σ h; simpa [σ] using this
      have h0 : mx m = 0 := by
        have h1 : σ (σ m) = m := by simp [σ]
        have hfin : (σ m).val = 1 ∨ (σ m).val = 2 ∨ (σ m).val = 3 := by omega
        rcases hfin with h | h | h
        · have heq : σ m = 1 := Fin.ext h
          have := hall 0; simp only [mx', Matrix.cons_val_zero, ← heq, h1] at this; exact this
        · have heq : σ m = 2 := Fin.ext h
          have := hall 1; simp only [mx', Matrix.cons_val_one, Matrix.head_cons, ← heq, h1] at this; exact this
        · have heq : σ m = 3 := Fin.ext h
          have := hall 2; simp only [mx', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← heq, h1] at this; exact this
      simp [h0, hk_other m hmk]
  have hmy'_ne : ∃ j : Fin 4, my' j ≠ 0 := ⟨σ l0, by simp [my', σ, hl0]⟩
  refine case10_mixed_impossible mx' my' hmx'_ne hmy'_ne fun x y hx0 hlin => ?_
  change MvPolynomial.eval (join8 x y) (F8 K) = 0
  have hperm := eval_F8_perm σ (x ∘ σ) (y ∘ σ)
  have hcomp_id : (fun i : Fin 8 => if h : i.val < 4 then (x ∘ σ) (σ ⟨i.val, h⟩) else (y ∘ σ) (σ ⟨i.val - 4, by omega⟩)) =
      join8 x y := by
    funext i; dsimp only [join8, Function.comp_apply]
    split_ifs with h <;> simp [σ]
  rw [← hcomp_id, hperm]
  apply hvan (x ∘ σ) (y ∘ σ)
  · rw [Finset.sum_eq_single k (fun m _ hmk => by simp [hk_other m hmk]) (fun h => absurd (Finset.mem_univ k) h)]
    simp [σ, hx0]
  · have hsum_x : (∑ m : Fin 4, mx m * (x ∘ σ) m) = mx' 0 * x 1 + mx' 1 * x 2 + mx' 2 * x 3 := by
      rw [← Equiv.sum_comp σ]
      simp [Fin.sum_univ_four, σ, hx0, mx']
    have hsum_y : (∑ m : Fin 4, my m * (y ∘ σ) m) =
        my' 0 * y 0 + my' 1 * y 1 + my' 2 * y 2 + my' 3 * y 3 := by
      rw [← Equiv.sum_comp σ]
      simp [Fin.sum_univ_four, σ, my']
    rw [hsum_x, hsum_y]
    linear_combination hlin

/-- Case (0, 0): both `α₁, α₂` and `β₁, β₂` linearly independent → `False`. -/
lemma prop43_case00 [Infinite K] (h2 : (2 : K) ≠ 0)
    (α₁ α₂ β₁ β₂ : Fin 4 → K)
    (hli_α : ∀ a b : K, (∀ i : Fin 4, a * α₁ i + b * α₂ i = 0) → a = 0 ∧ b = 0)
    (hli_β : ∀ a b : K, (∀ i : Fin 4, a * β₁ i + b * β₂ i = 0) → a = 0 ∧ b = 0)
    (hvan : ∀ x y : Fin 4 → K,
      (∑ m : Fin 4, α₁ m * x m) + (∑ m : Fin 4, β₁ m * y m) = 0 →
      (∑ m : Fin 4, α₂ m * x m) + (∑ m : Fin 4, β₂ m * y m) = 0 →
      MvPolynomial.eval (join8 x y) (F8 K) = 0) : False := by
  classical
  -- Pick `x0 ∈ (Kˣ)⁴` with `α₁ · x0 ≠ 0`:
  have ⟨i0, hi0⟩ : ∃ i0 : Fin 4, α₁ i0 ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero (hli_α 1 0 (fun i => by simp [hall i])).1
  have hx0_ex : ∃ x0 : Fin 4 → K, (∀ k : Fin 4, x0 k ≠ 0) ∧ (∑ m : Fin 4, α₁ m * x0 m ≠ 0) := by
    let bad : Finset K := {0, -(∑ j ∈ Finset.univ.erase i0, α₁ j) / α₁ i0}
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have ht0 : t ≠ 0 := fun h => ht (by simp [bad, h])
    have ht_bad : t ≠ -(∑ j ∈ Finset.univ.erase i0, α₁ j) / α₁ i0 := fun h => ht (by simp [bad, h])
    let x0 : Fin 4 → K := fun m => if m = i0 then t else 1
    refine ⟨x0, fun k => by by_cases h : k = i0 <;> simp [x0, h, ht0], ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : (∑ j ∈ Finset.univ.erase i0, α₁ j * x0 j) = ∑ j ∈ Finset.univ.erase i0, α₁ j :=
      Finset.sum_congr rfl fun j hj => by simp [x0, Finset.ne_of_mem_erase hj]
    rw [hrest]; simp only [x0, ↓reduceIte]
    intro h0
    apply ht_bad
    apply eq_div_of_mul_eq hi0
    linear_combination h0
  rcases hx0_ex with ⟨x0, hx0t, hx0_ne⟩
  set c1 : K := ∑ m : Fin 4, α₁ m * x0 m
  set c2 : K := ∑ m : Fin 4, α₂ m * x0 m
  let γ : Fin 4 → K := fun m => c2 * β₁ m - c1 * β₂ m
  have ⟨kγ, hkγ⟩ : ∃ kγ : Fin 4, γ kγ ≠ 0 := by
    by_contra hall; push Not at hall
    have hrel : ∀ m : Fin 4, c2 * β₁ m + (-c1) * β₂ m = 0 := fun m => by
      have := hall m; dsimp only [γ] at this; linear_combination this
    exact hx0_ne (neg_eq_zero.mp (hli_β c2 (-c1) hrel).2)
  let Lβ1 : MvPolynomial (Fin 4) K := ∑ i : Fin 4, C (β₁ i) * X i
  let Lγ : MvPolynomial (Fin 4) K := (∑ i : Fin 4, C (γ i) * X i) + C 0
  have hdvd_prod : Lγ ∣ F8AtX x0 * Lβ1 := by
    refine linAff_dvd_of_eval_zero γ 0 kγ hkγ (F8AtX x0 * Lβ1) fun y hy => ?_
    rw [map_mul]
    by_cases hβ1y : ∑ m : Fin 4, β₁ m * y m = 0
    · have hL0 : MvPolynomial.eval y Lβ1 = 0 := by simpa [Lβ1] using hβ1y
      rw [hL0, mul_zero]
    · set b1 : K := ∑ m : Fin 4, β₁ m * y m
      set b2 : K := ∑ m : Fin 4, β₂ m * y m
      set t : K := -c1 / b1
      have ht_ne : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0_ne) hβ1y
      have hγy : c2 * b1 - c1 * b2 = 0 := by
        have hy' : ∑ m : Fin 4, (c2 * β₁ m - c1 * β₂ m) * y m = 0 := by simpa [γ] using hy
        have hexp : (∑ m : Fin 4, (c2 * β₁ m - c1 * β₂ m) * y m) = c2 * b1 - c1 * b2 := by
          simp only [b1, b2, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
        rw [← hexp]; exact hy'
      have h1 : c1 + ∑ m : Fin 4, β₁ m * (t * y m) = 0 := by
        have : (∑ m : Fin 4, β₁ m * (t * y m)) = t * b1 := by
          simp only [b1, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [this]; dsimp only [t]; field_simp [hβ1y]; ring
      have h2_eq : c2 + ∑ m : Fin 4, β₂ m * (t * y m) = 0 := by
        have : (∑ m : Fin 4, β₂ m * (t * y m)) = t * b2 := by
          simp only [b2, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [this]; dsimp only [t]; field_simp [hβ1y]; linear_combination hγy
      have hF_ty : MvPolynomial.eval (fun m => t * y m) (F8AtX x0) = 0 := by
        rw [eval_F8AtX]
        exact hvan x0 (fun m => t * y m) h1 h2_eq
      -- `F8AtX x0` is homogeneous of degree 4, so `eval (t • y) (F8AtX x0) = t^4 * eval y (F8AtX x0)`:
      have hscale : MvPolynomial.eval (fun m => t * y m) (F8AtX x0) =
          t ^ 4 * MvPolynomial.eval y (F8AtX x0) := by
        simp [F8AtX, F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]
        ring
      rw [hscale] at hF_ty
      have hFy : MvPolynomial.eval y (F8AtX x0) = 0 :=
        (mul_eq_zero.mp hF_ty).resolve_left (pow_ne_zero 4 ht_ne)
      rw [hFy, zero_mul]
  have hLγ_prime : Prime Lγ :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (linAff_irreducible γ 0 kγ hkγ)
  rcases hLγ_prime.dvd_or_dvd hdvd_prod with hdvdF | hdvdβ1
  · exact not_linAff_dvd_F8AtX h2 x0 hx0t γ 0 kγ hkγ hdvdF
  · -- `Lγ ∣ Lβ1` contradicts linear independence of `β₁, β₂` (since `c1 ≠ 0`):
    have ⟨j1, hj1⟩ : ∃ j1 : Fin 4, β₁ j1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact one_ne_zero (hli_β 1 0 (fun i => by simp [hall i])).1
    have hLβ1_irr : Irreducible Lβ1 := by simpa [Lβ1] using linAff_irreducible β₁ 0 j1 hj1
    rcases hdvdβ1 with ⟨r, hr⟩
    rcases hLβ1_irr.isUnit_or_isUnit hr with hLu | hru
    · exact hLγ_prime.not_isUnit hLu
    · rcases mv_isUnit_iff_eq_C.mp hru with ⟨a, ha0, ha⟩
      rw [ha] at hr
      have hrel : ∀ m : Fin 4, (1 - a * c2) * β₁ m + (a * c1) * β₂ m = 0 := by
        intro m
        have hc := congrArg (fun f : MvPolynomial (Fin 4) K => f.coeff (Finsupp.single m 1)) hr
        have hlhs : Lβ1.coeff (Finsupp.single m 1) = β₁ m := by
          simp [Lβ1, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X', Finsupp.single_eq_single_iff, Finset.sum_ite_eq']
        have hrhs : (Lγ * C a).coeff (Finsupp.single m 1) = γ m * a := by
          rw [mul_comm Lγ (C a), MvPolynomial.coeff_C_mul]
          simp [Lγ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X', Finsupp.single_eq_single_iff, Finset.sum_ite_eq']
          ring
        rw [hlhs, hrhs] at hc
        dsimp only [γ] at hc
        linear_combination hc
      have hac1 : a * c1 = 0 := (hli_β (1 - a * c2) (a * c1) hrel).2
      exact mul_ne_zero ha0 hx0_ne hac1

/-! ### Main Theorem: Proposition 4.3 (Prop 6.11) -/

/-- **Proposition 4.3 (6.11)**: Over any infinite field `K` with `2 ≠ 0`, every 6-dimensional
    linear subspace `S = {ℓ₁ = ℓ₂ = 0} ⊂ K⁸` on which `F₈` vanishes identically is one of
    the 16 coordinate subspaces:
    - `V_k = {x_k = y_k = 0}` (`k : Fin 4`),
    - `{x_i = x_j = 0}` (`i ≠ j`),
    - `{y_i = y_j = 0}` (`i ≠ j`). -/
theorem prop43_six_dim_subspace_F8_zero [Infinite K] (h2 : (2 : K) ≠ 0)
    (ℓ₁ ℓ₂ : Fin 8 → K)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * ℓ₁ m + b * ℓ₂ m = 0) → a = 0 ∧ b = 0)
    (hvan : ∀ v : Fin 8 → K,
      (∑ m : Fin 8, ℓ₁ m * v m = 0) → (∑ m : Fin 8, ℓ₂ m * v m = 0) →
      MvPolynomial.eval v (F8 K) = 0) :
    (∃ k : Fin 4, ∀ v : Fin 8 → K,
      (∑ m : Fin 8, ℓ₁ m * v m = 0 ∧ ∑ m : Fin 8, ℓ₂ m * v m = 0) ↔
      (splitX v k = 0 ∧ splitY v k = 0)) ∨
    (∃ i j : Fin 4, i ≠ j ∧ ∀ v : Fin 8 → K,
      (∑ m : Fin 8, ℓ₁ m * v m = 0 ∧ ∑ m : Fin 8, ℓ₂ m * v m = 0) ↔
      (splitX v i = 0 ∧ splitX v j = 0)) ∨
    (∃ i j : Fin 4, i ≠ j ∧ ∀ v : Fin 8 → K,
      (∑ m : Fin 8, ℓ₁ m * v m = 0 ∧ ∑ m : Fin 8, ℓ₂ m * v m = 0) ↔
      (splitY v i = 0 ∧ splitY v j = 0)) := by
  let α₁ := splitX ℓ₁; let β₁ := splitY ℓ₁
  let α₂ := splitX ℓ₂; let β₂ := splitY ℓ₂
  -- Helper: linear combinations `(a ℓ₁ + b ℓ₂)` with `ad - bc ≠ 0` define the exact same subspace `S`.
  have hbasis_equiv : ∀ (a b c d : K), a * d - b * c ≠ 0 →
      ∀ v : Fin 8 → K,
        (∑ m : Fin 8, ℓ₁ m * v m = 0 ∧ ∑ m : Fin 8, ℓ₂ m * v m = 0) ↔
        ((∑ m : Fin 8, (a * ℓ₁ m + b * ℓ₂ m) * v m = 0) ∧
         (∑ m : Fin 8, (c * ℓ₁ m + d * ℓ₂ m) * v m = 0)) := by
    intro a b c d hdet v
    have hs1 : (∑ m : Fin 8, (a * ℓ₁ m + b * ℓ₂ m) * v m) =
        a * (∑ m : Fin 8, ℓ₁ m * v m) + b * (∑ m : Fin 8, ℓ₂ m * v m) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hs2 : (∑ m : Fin 8, (c * ℓ₁ m + d * ℓ₂ m) * v m) =
        c * (∑ m : Fin 8, ℓ₁ m * v m) + d * (∑ m : Fin 8, ℓ₂ m * v m) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hs1, hs2]
    constructor
    · rintro ⟨h1, h2⟩; simp [h1, h2]
    · rintro ⟨h1, h2⟩
      have hdet1 : (a * d - b * c) * (∑ m : Fin 8, ℓ₁ m * v m) = 0 := by linear_combination d * h1 - b * h2
      have hdet2 : (a * d - b * c) * (∑ m : Fin 8, ℓ₂ m * v m) = 0 := by linear_combination -c * h1 + a * h2
      exact ⟨(mul_eq_zero.mp hdet1).resolve_left hdet, (mul_eq_zero.mp hdet2).resolve_left hdet⟩
  -- Case split on whether `β₁, β₂` are linearly dependent (∃ pure-x form in span) and
  -- whether `α₁, α₂` are linearly dependent (∃ pure-y form in span):
  by_cases hβ_dep : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ j : Fin 4, a * β₁ j + b * β₂ j = 0
  · -- There is a nonzero pure-x form `ℓ_x = a ℓ₁ + b ℓ₂` in `span {ℓ₁, ℓ₂}`.
    rcases hβ_dep with ⟨a, b, hab, hβ_zero⟩
    -- Pick a complementary pair `(c, d)` with `a d - b c ≠ 0`:
    obtain ⟨c, d, hdet⟩ : ∃ c d : K, a * d - b * c ≠ 0 := by
      rcases hab with ha | hb
      · exact ⟨0, 1, by simpa using ha⟩
      · exact ⟨1, 0, by simpa using neg_ne_zero.mpr hb⟩
    let ℓx : Fin 8 → K := fun m => a * ℓ₁ m + b * ℓ₂ m
    let ℓ2' : Fin 8 → K := fun m => c * ℓ₁ m + d * ℓ₂ m
    have hℓx_y : splitY ℓx = 0 := funext fun j => hβ_zero j
    have hℓx_x_ne : splitX ℓx ≠ 0 := by
      intro hx0
      have h0 : ∀ m : Fin 8, a * ℓ₁ m + b * ℓ₂ m = 0 := fun m => by
        by_cases h : m.val < 4
        · simpa [ℓx, splitX] using congrFun hx0 ⟨m.val, h⟩
        · have : m = ⟨(m.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; exact hβ_zero ⟨m.val - 4, by omega⟩
      rcases hli a b h0 with ⟨ha0, hb0⟩
      exact hab.elim (fun h => h ha0) (fun h => h hb0)
    have hli' : ∀ r s : K, (∀ m : Fin 8, r * ℓx m + s * ℓ2' m = 0) → r = 0 ∧ s = 0 := by
      intro r s h
      have h0 : ∀ m : Fin 8, (r * a + s * c) * ℓ₁ m + (r * b + s * d) * ℓ₂ m = 0 := fun m => by
        have := h m; dsimp only [ℓx, ℓ2'] at this; linear_combination this
      rcases hli _ _ h0 with ⟨h1, h2⟩
      have hr : (a * d - b * c) * r = 0 := by linear_combination d * h1 - c * h2
      have hs : (a * d - b * c) * s = 0 := by linear_combination -b * h1 + a * h2
      exact ⟨(mul_eq_zero.mp hr).resolve_left hdet, (mul_eq_zero.mp hs).resolve_left hdet⟩
    by_cases h2'y : splitY ℓ2' = 0
    · -- Case (2, 0): both `ℓx` and `ℓ2'` are pure-`x`!
      have hli_x : ∀ r s : K, (∀ i : Fin 4, r * splitX ℓx i + s * splitX ℓ2' i = 0) → r = 0 ∧ s = 0 := by
        intro r s hx
        refine hli' r s fun m => ?_
        by_cases h : m.val < 4
        · exact hx ⟨m.val, h⟩
        · have hm : m = ⟨(m.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hm]
          have h1 : ℓx ⟨(m.val - 4) + 4, by omega⟩ = 0 := congrFun hℓx_y ⟨m.val - 4, by omega⟩
          have h2 : ℓ2' ⟨(m.val - 4) + 4, by omega⟩ = 0 := congrFun h2'y ⟨m.val - 4, by omega⟩
          simp [h1, h2]
      obtain ⟨i, j, hij, hiff⟩ := prop43_case20 h2 (splitX ℓx) (splitX ℓ2') hli_x fun x y h1 h2 => by
        have h1' : ∑ m : Fin 8, ℓx m * join8 x y m = 0 := by
          rw [sum_fin8_join8]; simp [hℓx_y, h1]
        have h2' : ∑ m : Fin 8, ℓ2' m * join8 x y m = 0 := by
          rw [sum_fin8_join8]; simp [h2'y, h2]
        have heq := (hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1', h2'⟩
        exact hvan (join8 x y) heq.1 heq.2
      right; left
      refine ⟨i, j, hij, fun v => ?_⟩
      rw [hbasis_equiv a b c d hdet v]
      change (∑ m : Fin 8, ℓx m * v m = 0 ∧ ∑ m : Fin 8, ℓ2' m * v m = 0) ↔ _
      rw [← join8_split v, sum_fin8_join8, sum_fin8_join8]
      simp only [hℓx_y, h2'y, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      simpa [splitX, join8_split] using hiff (splitX v)
    · -- `splitY ℓ2' ≠ 0`: either `splitX ℓ2' ∈ K · splitX ℓx` (Case (1, 1)) or not (Case (1, 0)).
      by_cases hdep_x : ∃ lam : K, splitX ℓ2' = lam • splitX ℓx
      · -- Case (1, 1)!
        rcases hdep_x with ⟨lam, hlam⟩
        have hvan11 : ∀ x y : Fin 4 → K,
            (∑ m : Fin 4, splitX ℓx m * x m = 0) → (∑ m : Fin 4, splitY ℓ2' m * y m = 0) →
            MvPolynomial.eval (join8 x y) (F8 K) = 0 := by
          intro x y hx hy
          have h1 : ∑ m : Fin 8, ℓx m * join8 x y m = 0 := by
            rw [sum_fin8_join8]; simp [hℓx_y, hx]
          have h2' : ∑ m : Fin 8, ℓ2' m * join8 x y m = 0 := by
            rw [sum_fin8_join8, hlam]
            have : (∑ i : Fin 4, (lam • splitX ℓx) i * x i) = lam * ∑ i : Fin 4, splitX ℓx i * x i := by
              simp [Finset.mul_sum, mul_assoc]
            rw [this, hx, hy]; ring
          have heq := (hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1, h2'⟩
          exact hvan (join8 x y) heq.1 heq.2
        obtain ⟨k, hkx, hky⟩ := prop43_case11 h2 (splitX ℓx) (splitY ℓ2') hℓx_x_ne h2'y hvan11
        left
        refine ⟨k, fun v => ?_⟩
        rw [hbasis_equiv a b c d hdet v]
        change (∑ m : Fin 8, ℓx m * v m = 0 ∧ ∑ m : Fin 8, ℓ2' m * v m = 0) ↔ _
        rw [← join8_split v, sum_fin8_join8, sum_fin8_join8]
        simp only [hℓx_y, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        constructor
        · rintro ⟨hx, hxy⟩
          have hx' : join8 (splitX v) (splitY v) ⟨k.val, by omega⟩ = 0 := by
            simpa [splitX, join8_split] using (hkx _).mp hx
          rw [hlam] at hxy
          have : (∑ i : Fin 4, (lam • splitX ℓx) i * splitX v i) = lam * ∑ i : Fin 4, splitX ℓx i * splitX v i := by
            simp [Finset.mul_sum, mul_assoc]
          rw [this, hx, mul_zero, zero_add] at hxy
          have hy' : join8 (splitX v) (splitY v) ⟨k.val + 4, by omega⟩ = 0 := by
            have := (hky _).mp hxy
            simpa [splitY, join8_split, Nat.add_comm] using this
          exact ⟨hx', hy'⟩
        · rintro ⟨hx', hy'⟩
          rw [join8_split v] at hx' hy'
          have hx : ∑ i : Fin 4, splitX ℓx i * splitX v i = 0 := (hkx _).mpr (by simpa [splitX] using hx')
          have hy : ∑ j : Fin 4, splitY ℓ2' j * splitY v j = 0 :=
            (hky _).mpr (by simpa [splitY, Nat.add_comm] using hy')
          refine ⟨hx, ?_⟩
          rw [hlam]
          have : (∑ i : Fin 4, (lam • splitX ℓx) i * splitX v i) = lam * ∑ i : Fin 4, splitX ℓx i * splitX v i := by
            simp [Finset.mul_sum, mul_assoc]
          rw [this, hx, hy]; ring
      · -- Case (1, 0): contradiction!
        exfalso
        push Not at hdep_x
        refine prop43_case10 h2 (splitX ℓx) (splitX ℓ2') (splitY ℓ2') hℓx_x_ne h2'y hdep_x fun x y hx hxy => ?_
        have h1 : ∑ m : Fin 8, ℓx m * join8 x y m = 0 := by rw [sum_fin8_join8]; simp [hℓx_y, hx]
        have h2' : ∑ m : Fin 8, ℓ2' m * join8 x y m = 0 := by rw [sum_fin8_join8]; exact hxy
        exact hvan (join8 x y)
          ((hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1, h2'⟩).1
          ((hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1, h2'⟩).2
  · -- `β₁, β₂` are linearly independent!
    have hli_β : ∀ a b : K, (∀ j : Fin 4, a * β₁ j + b * β₂ j = 0) → a = 0 ∧ b = 0 := by
      intro a b h
      by_contra hne
      apply hβ_dep
      refine ⟨a, b, ?_, h⟩
      by_cases ha : a = 0
      · right; intro hb; exact hne ⟨ha, hb⟩
      · left; exact ha
    by_cases hα_dep : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : Fin 4, a * α₁ i + b * α₂ i = 0
    · -- There is a nonzero pure-`y` form in `span {ℓ₁, ℓ₂}`: either (0, 2) or (0, 1).
      -- Swap `x ↔ y` and reuse `prop43_case20` / `prop43_case10`!
      rcases hα_dep with ⟨a, b, hab, hα_zero⟩
      obtain ⟨c, d, hdet⟩ : ∃ c d : K, a * d - b * c ≠ 0 := by
        rcases hab with ha | hb
        · exact ⟨0, 1, by simpa using ha⟩
        · exact ⟨1, 0, by simpa using neg_ne_zero.mpr hb⟩
      let ℓy : Fin 8 → K := fun m => a * ℓ₁ m + b * ℓ₂ m
      let ℓ2' : Fin 8 → K := fun m => c * ℓ₁ m + d * ℓ₂ m
      have hℓy_x : splitX ℓy = 0 := funext fun i => hα_zero i
      have hℓy_y_ne : splitY ℓy ≠ 0 := by
        intro hy0
        have h0 : ∀ m : Fin 8, a * ℓ₁ m + b * ℓ₂ m = 0 := fun m => by
          by_cases h : m.val < 4
          · exact hα_zero ⟨m.val, h⟩
          · have hm : m = ⟨(m.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm]; exact congrFun hy0 ⟨m.val - 4, by omega⟩
        rcases hli a b h0 with ⟨ha0, hb0⟩
        exact hab.elim (fun h => h ha0) (fun h => h hb0)
      by_cases h2'x : splitX ℓ2' = 0
      · -- Case (0, 2): both `ℓy` and `ℓ2'` are pure-`y`!
        have hli_y : ∀ r s : K, (∀ j : Fin 4, r * splitY ℓy j + s * splitY ℓ2' j = 0) → r = 0 ∧ s = 0 := by
          intro r s hy
          have h0 : ∀ j : Fin 4, (r * a + s * c) * β₁ j + (r * b + s * d) * β₂ j = 0 := fun j => by
            have := hy j
            change r * (a * β₁ j + b * β₂ j) + s * (c * β₁ j + d * β₂ j) = 0 at this
            linear_combination this
          rcases hli_β _ _ h0 with ⟨h1, h2⟩
          have hr : (a * d - b * c) * r = 0 := by linear_combination d * h1 - c * h2
          have hs : (a * d - b * c) * s = 0 := by linear_combination -b * h1 + a * h2
          exact ⟨(mul_eq_zero.mp hr).resolve_left hdet, (mul_eq_zero.mp hs).resolve_left hdet⟩
        obtain ⟨i, j, hij, hiff⟩ := prop43_case20 h2 (splitY ℓy) (splitY ℓ2') hli_y fun y x h1 h2 => by
          rw [eval_F8_swap_join8]
          have h1' : ∑ m : Fin 8, ℓy m * join8 x y m = 0 := by rw [sum_fin8_join8]; simp [hℓy_x, h1]
          have h2' : ∑ m : Fin 8, ℓ2' m * join8 x y m = 0 := by rw [sum_fin8_join8]; simp [h2'x, h2]
          have heq := (hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1', h2'⟩
          exact hvan (join8 x y) heq.1 heq.2
        right; right
        refine ⟨i, j, hij, fun v => ?_⟩
        rw [hbasis_equiv a b c d hdet v]
        change (∑ m : Fin 8, ℓy m * v m = 0 ∧ ∑ m : Fin 8, ℓ2' m * v m = 0) ↔ _
        rw [← join8_split v, sum_fin8_join8, sum_fin8_join8]
        simp only [hℓy_x, h2'x, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
        exact hiff (splitY v)
      · -- Case (0, 1): `splitX ℓ2' ≠ 0` and `splitY ℓ2' ∉ K · splitY ℓy` (since `β₁, β₂` are linearly independent)!
        exfalso
        have hmy_indep : ∀ lam : K, splitY ℓ2' ≠ lam • splitY ℓy := by
          intro lam hlam
          have h0 : ∀ j : Fin 4, (c - lam * a) * β₁ j + (d - lam * b) * β₂ j = 0 := fun j => by
            have := congrFun hlam j
            change c * β₁ j + d * β₂ j = lam * (a * β₁ j + b * β₂ j) at this
            linear_combination this
          rcases hli_β _ _ h0 with ⟨h1, h2⟩
          have hd0 : a * d - b * c = 0 := by linear_combination a * h2 - b * h1
          exact hdet hd0
        refine prop43_case10 h2 (splitY ℓy) (splitY ℓ2') (splitX ℓ2') hℓy_y_ne h2'x hmy_indep fun y x hy hxy => ?_
        rw [eval_F8_swap_join8]
        have h1 : ∑ m : Fin 8, ℓy m * join8 x y m = 0 := by rw [sum_fin8_join8]; simp [hℓy_x, hy]
        have h2' : ∑ m : Fin 8, ℓ2' m * join8 x y m = 0 := by rw [sum_fin8_join8]; linear_combination hxy
        have heq := (hbasis_equiv a b c d hdet (join8 x y)).mpr ⟨h1, h2'⟩
        exact hvan (join8 x y) heq.1 heq.2
    · -- Case (0, 0): both `α₁, α₂` and `β₁, β₂` are linearly independent → contradiction!
      exfalso
      have hli_α : ∀ a b : K, (∀ i : Fin 4, a * α₁ i + b * α₂ i = 0) → a = 0 ∧ b = 0 := by
        intro a b h
        by_contra hne
        apply hα_dep
        refine ⟨a, b, ?_, h⟩
        by_cases ha : a = 0
        · right; intro hb; exact hne ⟨ha, hb⟩
        · left; exact ha
      exact prop43_case00 h2 α₁ α₂ β₁ β₂ hli_α hli_β fun x y h1 h2 =>
        hvan (join8 x y) (by rw [sum_fin8_join8]; exact h1) (by rw [sum_fin8_join8]; exact h2)

end

end Perm4S2
