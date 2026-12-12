import Perm4.S3.Prop45.Step4c

/-!
# Proposition 4.5 (orthogonal kernel, `S = {x₁ = x₂ = 0}`)

There are no linear `A : 4 × 5`, `B : 5 × 4` over `K[x₃, x₄, y₁, y₂, y₃, y₄]` with
`A B = T|S`, `A v = 0`, `wᵀ B = 0`, `wᵀ v = 0`, where `v, w` are nonzero vectors with
entries of degree `≤ 1`.  (The hypothesis "not both constant" of the paper is not needed.)
-/

namespace Perm4.S3.Prop45

open Matrix MvPolynomial GapB.KerSpan GapB.QIrred

noncomputable section

variable {K : Type*} [Field K]

/-- Homogeneous core: each kernel vector is either linear or constant. -/
theorem core (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    {B : Matrix (Fin 5) (Fin 4) (P6 K)} {v w : Fin 5 → P6 K} (P : Prob A B v w)
    (hv : HomVec 1 v ∨ ∃ c : Fin 5 → K, v = fun i => C (c i))
    (hw : HomVec 1 w ∨ ∃ e : Fin 5 → K, w = fun i => C (e i)) : False := by
  rcases hv with hv1 | ⟨c, rfl⟩
  · rcases hw with hw1 | ⟨e, rfl⟩
    · by_cases hpv : IsMulConst v
      · obtain ⟨ℓ, c, rfl⟩ := hpv
        exact step2 h2 ℓ c P (Or.inl hw1)
      by_cases hpw : IsMulConst w
      · obtain ⟨ℓ, e, rfl⟩ := hpw
        exact step2 h2 ℓ e P.transpose (Or.inl hv1)
      exact step4 h2 P hv1 hw1 hpv hpw
    · exact step1' h2 e P (Or.inl hv1)
  · exact step1 h2 c P hw

/-! ### Splitting by degree -/

lemma eq_hc0_add_hc1 {p : P6 K} (hp : p.totalDegree ≤ 1) :
    p = homogeneousComponent 0 p + homogeneousComponent 1 p := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
  · rw [h, homogeneousComponent_eq_zero 1 p (by omega)]
    simp
  · rw [h]
    simp [Finset.sum_range_succ]

lemma hc_of_homog {p : P6 K} {n m : ℕ} (hp : p.IsHomogeneous n) :
    homogeneousComponent m p = if m = n then p else 0 :=
  homogeneousComponent_of_mem hp

lemma split2 {x y : P6 K} {m n : ℕ} (hmn : m ≠ n) (hx : x.IsHomogeneous m)
    (hy : y.IsHomogeneous n) (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have h1 := congrArg (homogeneousComponent m) h
  rw [map_add, hc_of_homog hx, hc_of_homog hy, if_pos rfl, if_neg hmn, add_zero,
    map_zero] at h1
  refine ⟨h1, ?_⟩
  rw [h1, zero_add] at h
  exact h

lemma split3 {x y z : P6 K} (hx : x.IsHomogeneous 0) (hy : y.IsHomogeneous 1)
    (hz : z.IsHomogeneous 2) (h : x + y + z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h0 := congrArg (homogeneousComponent 0) h
  have h1 := congrArg (homogeneousComponent 1) h
  simp only [map_add, map_zero, hc_of_homog hx, hc_of_homog hy, hc_of_homog hz] at h0 h1
  simp at h0 h1
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1, zero_add, zero_add] at h
  exact h

lemma dot_homog {m n : ℕ} {w v : Fin 5 → P6 K} (hw : HomVec m w) (hv : HomVec n v) :
    (w ⬝ᵥ v).IsHomogeneous (m + n) :=
  homog_sum fun k => (hw k).mul (hv k)

lemma mulVec_homog {n : ℕ} {A : Matrix (Fin 4) (Fin 5) (P6 K)}
    (hA : ∀ i j, (A i j).IsHomogeneous 1) {v : Fin 5 → P6 K} (hv : HomVec n v) :
    HomVec (1 + n) (A *ᵥ v) :=
  fun i => homog_sum fun k => (hA i k).mul (hv k)

lemma vecMul_homog {n : ℕ} {B : Matrix (Fin 5) (Fin 4) (P6 K)}
    (hB : ∀ i j, (B i j).IsHomogeneous 1) {w : Fin 5 → P6 K} (hw : HomVec n w) :
    HomVec (n + 1) (w ᵥ* B) :=
  fun j => homog_sum fun k => (hw k).mul (hB k j)

/-- **Proposition 4.5.** -/
theorem prop45 (h2 : (2 : K) ≠ 0) (A : Matrix (Fin 4) (Fin 5) (P6 K))
    (B : Matrix (Fin 5) (Fin 4) (P6 K)) (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hB : ∀ i j, (B i j).IsHomogeneous 1)
    (hAB : A * B = TMat (X3 (K := K)) X4 Y1 Y2 Y3 Y4)
    (v w : Fin 5 → P6 K) (hv : ∀ j, (v j).totalDegree ≤ 1) (hw : ∀ j, (w j).totalDegree ≤ 1)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hAv : A *ᵥ v = 0) (hwB : w ᵥ* B = 0) (hvw : w ⬝ᵥ v = 0) : False := by
  have hF : LinFact A B := ⟨hA, hB, hAB⟩
  set c : Fin 5 → K := fun j => (v j).coeff 0
  set e : Fin 5 → K := fun j => (w j).coeff 0
  set v0 : Fin 5 → P6 K := fun j => C (c j)
  set w0 : Fin 5 → P6 K := fun j => C (e j)
  set v1 : Fin 5 → P6 K := fun j => homogeneousComponent 1 (v j)
  set w1 : Fin 5 → P6 K := fun j => homogeneousComponent 1 (w j)
  have hvd : v = v0 + v1 := by
    funext j; simp only [Pi.add_apply, v0, v1, c]
    rw [← homogeneousComponent_zero]; exact eq_hc0_add_hc1 (hv j)
  have hwd : w = w0 + w1 := by
    funext j; simp only [Pi.add_apply, w0, w1, e]
    rw [← homogeneousComponent_zero]; exact eq_hc0_add_hc1 (hw j)
  have hv0h : HomVec 0 v0 := fun j => isHomogeneous_C _ _
  have hw0h : HomVec 0 w0 := fun j => isHomogeneous_C _ _
  have hv1h : HomVec 1 v1 := fun j => homogeneousComponent_isHomogeneous _ _
  have hw1h : HomVec 1 w1 := fun j => homogeneousComponent_isHomogeneous _ _
  -- split `A v = 0`
  have hAv' : A *ᵥ v0 = 0 ∧ A *ᵥ v1 = 0 := by
    have hs : ∀ i, (A *ᵥ v0) i = 0 ∧ (A *ᵥ v1) i = 0 := by
      intro i
      refine split2 (m := 1) (n := 2) (by norm_num) (mulVec_homog hA hv0h i)
        (mulVec_homog hA hv1h i) ?_
      have := congrFun hAv i
      rw [hvd, mulVec_add] at this
      exact this
    exact ⟨funext fun i => (hs i).1, funext fun i => (hs i).2⟩
  have hwB' : w0 ᵥ* B = 0 ∧ w1 ᵥ* B = 0 := by
    have hs : ∀ j, (w0 ᵥ* B) j = 0 ∧ (w1 ᵥ* B) j = 0 := by
      intro j
      refine split2 (m := 1) (n := 2) (by norm_num) (vecMul_homog hB hw0h j)
        (vecMul_homog hB hw1h j) ?_
      have := congrFun hwB j
      rw [hwd, add_vecMul] at this
      exact this
    exact ⟨funext fun j => (hs j).1, funext fun j => (hs j).2⟩
  have hdot : w0 ⬝ᵥ v0 = 0 ∧ w0 ⬝ᵥ v1 + w1 ⬝ᵥ v0 = 0 ∧ w1 ⬝ᵥ v1 = 0 := by
    refine split3 (dot_homog hw0h hv0h) ((dot_homog hw0h hv1h).add (by simpa using dot_homog hw1h hv0h))
      (dot_homog hw1h hv1h) ?_
    have := hvw
    rw [hvd, hwd] at this
    simp only [add_dotProduct, dotProduct_add] at this
    linear_combination this
  have hcases : ∀ (x y : Fin 5 → P6 K), (HomVec 1 x ∨ ∃ c : Fin 5 → K, x = fun i => C (c i)) →
      (HomVec 1 y ∨ ∃ e : Fin 5 → K, y = fun i => C (e i)) →
      A *ᵥ x = 0 → y ᵥ* B = 0 → y ⬝ᵥ x = 0 → x ≠ 0 → y ≠ 0 → False :=
    fun x y hx hy h1 h2' h3 h4 h5 => core h2 ⟨hF, h1, h2', h3, h4, h5⟩ hx hy
  by_cases hv1z : v1 = 0
  · have hv0z : v0 ≠ 0 := by rintro h; apply hv0; rw [hvd, h, hv1z, add_zero]
    by_cases hw1z : w1 = 0
    · have hw0z : w0 ≠ 0 := by rintro h; apply hw0; rw [hwd, h, hw1z, add_zero]
      exact hcases v0 w0 (Or.inr ⟨c, rfl⟩) (Or.inr ⟨e, rfl⟩) hAv'.1 hwB'.1 hdot.1 hv0z hw0z
    · have : w1 ⬝ᵥ v0 = 0 := by
        have := hdot.2.1; rw [hv1z, dotProduct_zero, zero_add] at this; exact this
      exact hcases v0 w1 (Or.inr ⟨c, rfl⟩) (Or.inl hw1h) hAv'.1 hwB'.2 this hv0z hw1z
  · by_cases hw1z : w1 = 0
    · have hw0z : w0 ≠ 0 := by rintro h; apply hw0; rw [hwd, h, hw1z, add_zero]
      have : w0 ⬝ᵥ v1 = 0 := by
        have := hdot.2.1; rw [hw1z, zero_dotProduct, add_zero] at this; exact this
      exact hcases v1 w0 (Or.inl hv1h) (Or.inr ⟨e, rfl⟩) hAv'.2 hwB'.1 this hv1z hw0z
    · exact hcases v1 w1 (Or.inl hv1h) (Or.inl hw1h) hAv'.2 hwB'.2 hdot.2.2 hv1z hw1z

end

end Perm4.S3.Prop45
