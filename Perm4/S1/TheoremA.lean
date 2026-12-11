import Mathlib

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section CrossProduct

variable {R : Type*} [CommRing R]

/-- 3차원 외적 -/
def cross3 (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

lemma cross3_neg (a b : Fin 3 → R) : cross3 a b = -cross3 b a := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma dotProduct_cross3_cycle (a b c : Fin 3 → R) :
    dotProduct (cross3 a b) c = dotProduct (cross3 c a) b := by
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

lemma dotProduct_cross3_eq_det (a b c : Fin 3 → R) :
    dotProduct (cross3 a b) c = (Matrix.of fun i j => (![a, b, c] j) i).det := by
  rw [Matrix.det_fin_three]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

lemma cross3_mulVec {m : ℕ} (M : Matrix (Fin 3) (Fin m) R) (β : Fin m → R)
    (v : Fin 3 → R) (i : Fin 3) :
    cross3 (M *ᵥ β) v i = ∑ k : Fin m, β k * cross3 (fun r => M r k) v i := by
  fin_cases i <;>
    simp [cross3, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun k _ => by ring

end CrossProduct

section TheoremA

variable {σ K : Type*} [Field K] [Nonempty σ]

/-- 정리 A의 핵심 조건: w는 1차 syzygy가 0이고, 2차 syzygy는 모두 Koszul (κ × w) 꼴이다. -/
structure HasKoszulSyz12 (w : Fin 3 → MvPolynomial σ K) : Prop where
  syz1 : ∀ ℓ : Fin 3 → MvPolynomial σ K,
    (∀ i, (ℓ i).IsHomogeneous 1) → dotProduct ℓ w = 0 → ℓ = 0
  syz2 : ∀ c : Fin 3 → MvPolynomial σ K,
    (∀ i, (c i).IsHomogeneous 2) → dotProduct c w = 0 →
    ∃ κ : Fin 3 → K, c = cross3 (fun i => C (κ i)) w

lemma cross3_isHomogeneous_two {u v : Fin 3 → MvPolynomial σ K}
    (hu : ∀ i, (u i).IsHomogeneous 1) (hv : ∀ i, (v i).IsHomogeneous 1) (i : Fin 3) :
    (cross3 u v i).IsHomogeneous 2 := by
  fin_cases i <;>
    exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))

lemma cross3_isHomogeneous_one_const {u : Fin 3 → MvPolynomial σ K}
    (hu : ∀ i, (u i).IsHomogeneous 1) (κ : Fin 3 → K) (i : Fin 3) :
    (cross3 u (fun r => C (κ r)) i).IsHomogeneous 1 := by
  fin_cases i <;>
    simp [cross3] <;>
    exact MvPolynomial.IsHomogeneous.sub
      (by simpa [mul_comm] using (hu _).C_mul (κ _))
      (by simpa [mul_comm] using (hu _).C_mul (κ _))

theorem theorem_A_of_all_minors3_zero {m : ℕ}
    {w : Fin 3 → MvPolynomial σ K} (hw : HasKoszulSyz12 w)
    (M : Matrix (Fin 3) (Fin m) (MvPolynomial σ K))
    (hM1 : ∀ i j, (M i j).IsHomogeneous 1)
    (β : Fin m → MvPolynomial σ K)
    (hMβ : M *ᵥ β = w)
    (hdet3 : ∀ j0 j1 j2 : Fin m,
      (Matrix.of fun i k => M i (![j0, j1, j2] k)).det = 0) :
    False := by
  by_cases h2 : ∃ j0 j1 : Fin m, cross3 (fun i => M i j0) (fun i => M i j1) ≠ 0
  · rcases h2 with ⟨j0, j1, hc_ne⟩
    set c : Fin 3 → MvPolynomial σ K := cross3 (fun i => M i j0) (fun i => M i j1)
    have hcM : ∀ k : Fin m, dotProduct c (fun i => M i k) = 0 := by
      intro k
      rw [dotProduct_cross3_eq_det]
      convert hdet3 j0 j1 k using 2
      apply Matrix.ext; intro i r; fin_cases r <;> rfl
    have hcw : dotProduct c w = 0 := by
      rw [← hMβ, dotProduct_mulVec]
      have hvec : c ᵥ* M = 0 := funext fun k => by simpa [Matrix.vecMul] using hcM k
      rw [hvec, zero_dotProduct]
    have hc2 : ∀ i, (c i).IsHomogeneous 2 :=
      cross3_isHomogeneous_two (fun i => hM1 i j0) (fun i => hM1 i j1)
    rcases hw.syz2 c hc2 hcw with ⟨κ, hκ⟩
    have hcol_cross : ∀ k : Fin m, cross3 (fun i => M i k) (fun i => C (κ i)) = 0 := by
      intro k
      apply hw.syz1 _ (cross3_isHomogeneous_one_const (fun i => hM1 i k) κ)
      rw [← dotProduct_cross3_cycle, ← hκ]
      exact hcM k
    have hwk : cross3 w (fun i => C (κ i)) = 0 := by
      funext i
      rw [← hMβ, cross3_mulVec]
      simp [hcol_cross]
    have hc0 : c = 0 := by
      rw [hκ, cross3_neg, hwk, neg_zero]
    exact hc_ne hc0
  · push Not at h2
    by_cases hM0 : M = 0
    · obtain ⟨v0⟩ := ‹Nonempty σ›
      have hw0 : w = 0 := by rw [← hMβ, hM0, Matrix.zero_mulVec]
      let ℓ : Fin 3 → MvPolynomial σ K := ![X v0, 0, 0]
      have hℓ1 : ∀ i, (ℓ i).IsHomogeneous 1 := by
        intro i; fin_cases i
        · exact MvPolynomial.isHomogeneous_X K v0
        · exact MvPolynomial.isHomogeneous_zero σ K 1
        · exact MvPolynomial.isHomogeneous_zero σ K 1
      have hℓ0 : ℓ = 0 := hw.syz1 ℓ hℓ1 (by rw [hw0, dotProduct_zero])
      have hX0 : (X v0 : MvPolynomial σ K) = 0 := by
        simpa [ℓ] using congrFun hℓ0 0
      exact MvPolynomial.X_ne_zero v0 hX0
    · have hex : ∃ i0 j0, M i0 j0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hM0 (Matrix.ext fun i j => hall i j)
      rcases hex with ⟨i0, j0, hne⟩
      fin_cases i0
      · let ℓ0 : Fin 3 → MvPolynomial σ K := ![-M 1 j0, M 0 j0, 0]
        have hℓ1 : ∀ i, (ℓ0 i).IsHomogeneous 1 := fun i => by
          fin_cases i
          · exact (hM1 1 j0).neg
          · exact hM1 0 j0
          · exact MvPolynomial.isHomogeneous_zero σ K 1
        have hℓM : ℓ0 ᵥ* M = 0 := funext fun k => by
          have hk := congrFun (h2 j0 k) 2
          simp [cross3] at hk
          simp [Matrix.vecMul, dotProduct, ℓ0, Fin.sum_univ_three]
          linear_combination hk
        have hℓ0 : ℓ0 = 0 := hw.syz1 ℓ0 hℓ1 (by rw [← hMβ, dotProduct_mulVec, hℓM, zero_dotProduct])
        exact hne (by simpa [ℓ0] using congrFun hℓ0 1)
      · let ℓ1 : Fin 3 → MvPolynomial σ K := ![-M 1 j0, M 0 j0, 0]
        have hℓ1 : ∀ i, (ℓ1 i).IsHomogeneous 1 := fun i => by
          fin_cases i
          · exact (hM1 1 j0).neg
          · exact hM1 0 j0
          · exact MvPolynomial.isHomogeneous_zero σ K 1
        have hℓM : ℓ1 ᵥ* M = 0 := funext fun k => by
          have hk := congrFun (h2 j0 k) 2
          simp [cross3] at hk
          simp [Matrix.vecMul, dotProduct, ℓ1, Fin.sum_univ_three]
          linear_combination hk
        have hℓ0 : ℓ1 = 0 := hw.syz1 ℓ1 hℓ1 (by rw [← hMβ, dotProduct_mulVec, hℓM, zero_dotProduct])
        exact hne (neg_eq_zero.mp (by simpa [ℓ1] using congrFun hℓ0 0))
      · let ℓ2 : Fin 3 → MvPolynomial σ K := ![-M 2 j0, 0, M 0 j0]
        have hℓ1 : ∀ i, (ℓ2 i).IsHomogeneous 1 := fun i => by
          fin_cases i
          · exact (hM1 2 j0).neg
          · exact MvPolynomial.isHomogeneous_zero σ K 1
          · exact hM1 0 j0
        have hℓM : ℓ2 ᵥ* M = 0 := funext fun k => by
          have hk := congrFun (h2 j0 k) 1
          simp [cross3] at hk
          simp [Matrix.vecMul, dotProduct, ℓ2, Fin.sum_univ_three]
          linear_combination -hk
        have hℓ0 : ℓ2 = 0 := hw.syz1 ℓ2 hℓ1 (by rw [← hMβ, dotProduct_mulVec, hℓM, zero_dotProduct])
        exact hne (neg_eq_zero.mp (by simpa [ℓ2] using congrFun hℓ0 0))

lemma rank_le_two_of_mul_eq_zero {F : Type*} [Field F]
    (A : Matrix (Fin 3) (Fin 5) F) (B : Matrix (Fin 5) (Fin 3) F)
    (hAB : A * B = 0) :
    A.rank ≤ 2 ∨ Bᵀ.rank ≤ 2 := by
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hAB]
  have hfin1 : Module.finrank F (LinearMap.range B.mulVecLin) ≤
      Module.finrank F (LinearMap.ker A.mulVecLin) := Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hsum : A.rank + B.rank ≤ 5 := by
    change Module.finrank F (LinearMap.range A.mulVecLin) +
           Module.finrank F (LinearMap.range B.mulVecLin) ≤ 5
    omega
  rw [← Matrix.rank_transpose B] at hsum
  omega

lemma all_minors3_zero_of_rank_le_two {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 3) (Fin 5) R)
    (hrk : (M.map (algebraMap R (FractionRing R))).rank ≤ 2)
    (j0 j1 j2 : Fin 5) :
    (Matrix.of fun i k => M i (![j0, j1, j2] k)).det = 0 := by
  let F := FractionRing R
  let φ := algebraMap R F
  let N : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i k => M i (![j0, j1, j2] k)
  let E : Matrix (Fin 5) (Fin 3) F := Matrix.of fun r k => if r = ![j0, j1, j2] k then 1 else 0
  have hME : M.map φ * E = N.map φ := by
    apply Matrix.ext; intro i k
    simp [Matrix.mul_apply, E, N]
  have hNrk : (N.map φ).rank ≤ 2 := by
    rw [← hME]
    exact le_trans (Matrix.rank_mul_le_left _ _) hrk
  have hdetF : (N.map φ).det = 0 := by
    by_contra hne
    have hunit : IsUnit (N.map φ).det := isUnit_iff_ne_zero.mpr hne
    have h1 : (1 : Matrix (Fin 3) (Fin 3) F).rank = 3 := by simp [Matrix.rank_one]
    have hle : (1 : Matrix (Fin 3) (Fin 3) F).rank ≤ (N.map φ).rank := by
      rw [← Matrix.mul_nonsing_inv (N.map φ) hunit]
      exact Matrix.rank_mul_le_left _ _
    omega
  have hmapdet : φ N.det = 0 := by
    have h := RingHom.map_det φ N
    exact h.trans hdetF
  exact (IsFractionRing.injective R F) (by rw [hmapdet, map_zero])

theorem width5_block_impossible_of_koszul
    {w : Fin 3 → MvPolynomial σ K} (hw : HasKoszulSyz12 w)
    (P₀ : Matrix (Fin 3) (Fin 5) (MvPolynomial σ K))
    (Q₀ : Matrix (Fin 5) (Fin 3) (MvPolynomial σ K))
    (α₀ β₀ : Fin 5 → MvPolynomial σ K)
    (hP1 : ∀ i j, (P₀ i j).IsHomogeneous 1)
    (hQ1 : ∀ i j, (Q₀ i j).IsHomogeneous 1)
    (hPQ : P₀ * Q₀ = 0)
    (hPβ : P₀ *ᵥ β₀ = w)
    (hαQ : α₀ ᵥ* Q₀ = w) :
    False := by
  let R := MvPolynomial σ K
  let F := FractionRing R
  let φ := algebraMap R F
  have hPQ_F : P₀.map φ * Q₀.map φ = 0 := by
    apply Matrix.ext; intro i j
    have hij := congrFun (congrFun hPQ i) j
    have hmap := congrArg φ hij
    simpa [Matrix.mul_apply, map_sum, map_mul] using hmap
  rcases rank_le_two_of_mul_eq_zero (P₀.map φ) (Q₀.map φ) hPQ_F with hrP | hrQ
  · exact theorem_A_of_all_minors3_zero hw P₀ hP1 β₀ hPβ
      (all_minors3_zero_of_rank_le_two P₀ hrP)
  · have hQt_map : (Q₀ᵀ).map φ = (Q₀.map φ)ᵀ := by apply Matrix.ext; intro i j; rfl
    rw [← hQt_map] at hrQ
    have hQα : Q₀ᵀ *ᵥ α₀ = w := by simpa [Matrix.mulVec_transpose] using hαQ
    exact theorem_A_of_all_minors3_zero hw Q₀ᵀ (fun i j => hQ1 j i) α₀ hQα
      (all_minors3_zero_of_rank_le_two Q₀ᵀ hrQ)

end TheoremA

end Perm4TheoremC
