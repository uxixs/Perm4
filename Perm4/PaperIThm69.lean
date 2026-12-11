import Mathlib
import Perm4.S1.PartA_Case1_V4
import Perm4.BidegreeAndAbsorption

open Matrix BigOperators MvPolynomial

namespace Perm4.PaperIThm69

noncomputable section

variable {K : Type*} [Field K]

/-- Alignment between `Perm4S2.TMat K` and `Perm4TheoremC.T_mat (X8 K) (Y8 K)`. -/
theorem TMat_eq_T_mat :
    Perm4S2.TMat K = Perm4TheoremC.T_mat (Perm4TheoremC.X8 K) (Perm4TheoremC.Y8 K) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Perm4S2.TMat, Perm4S2.x1, Perm4S2.x2, Perm4S2.x3, Perm4S2.x4,
          Perm4S2.y1, Perm4S2.y2, Perm4S2.y3, Perm4S2.y4,
          Perm4TheoremC.T_mat, Perm4TheoremC.X8, Perm4TheoremC.Y8,
          Perm4TheoremC.idxX, Perm4TheoremC.idxY, Fin.sum_univ_four]

/-- Any degree-1 homogeneous polynomial in `MvPolynomial (Fin 8) K` maps to a
    degree-1 homogeneous polynomial under `restrictV4 K`. -/
lemma restrictV4_isHomogeneous_one {p : MvPolynomial (Fin 8) K}
    (hp : p.IsHomogeneous 1) :
    (Perm4TheoremC.restrictV4 K p).IsHomogeneous 1 := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hsum : ∑ i ∈ d.support, d i = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hd)
  have hcard : d.support.card = 1 := by
    have hne : d.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum
    rcases hne with ⟨m, hm⟩
    have hpos : 1 ≤ d m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hsub : d.support = {m} := by
      ext k
      simp only [Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hkm
        have hkpos : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
        have hle : d m + d k ≤ ∑ i ∈ d.support, d i := by
          have hpair : ({m, k} : Finset (Fin 8)) ⊆ d.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.sum_le_sum_of_subset (f := fun i => d i) hpair
          simpa [Finset.sum_pair (Ne.symm hkm)] using this
        omega
      · rintro rfl; exact hm
    simp [hsub]
  rcases Finset.card_eq_one.mp hcard with ⟨m, hm⟩
  have hdm : d m = 1 := by
    simpa [hm] using hsum
  have hd_eq : d = Finsupp.single m 1 := by
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [hdm]
    · have hk : k ∉ d.support := by simp [hm, hkm]
      rw [Finsupp.notMem_support_iff.mp hk, Finsupp.single_eq_of_ne hkm]
  rw [hd_eq, ← MvPolynomial.C_mul_X_eq_monomial, map_mul]
  have hC : Perm4TheoremC.restrictV4 K (MvPolynomial.C (p.coeff (Finsupp.single m 1))) =
      MvPolynomial.C (p.coeff (Finsupp.single m 1)) := by
    simp [Perm4TheoremC.restrictV4]
  rw [hC]
  have hXm : (Perm4TheoremC.restrictV4 K (MvPolynomial.X m)).IsHomogeneous 1 := by
    fin_cases m <;>
      simp [Perm4TheoremC.restrictV4, MvPolynomial.isHomogeneous_X, MvPolynomial.isHomogeneous_zero]
  exact hXm.C_mul _

/-- Paper I Theorem 6.9: Over any field `K` with `2 ≠ 0`, `T` admits no width-5
    factorization `A * B = T` with entries homogeneous of degree 1 in `K[x₁..x₄, y₁..y₄]`. -/
theorem paperI_thm69_no_width5_T (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 8) K))
    (B : Matrix (Fin 5) (Fin 4) (MvPolynomial (Fin 8) K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r l, (B r l).IsHomogeneous 1)
    (hAB : A * B = Perm4S2.TMat K) : False := by
  let P₀ : Matrix (Fin 3) (Fin 5) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun i r => Perm4TheoremC.restrictV4 K (A i.castSucc r)
  let Q₀ : Matrix (Fin 5) (Fin 3) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun r l => Perm4TheoremC.restrictV4 K (B r l.castSucc)
  let α₀ : Fin 5 → MvPolynomial (Fin 6) K := fun r => Perm4TheoremC.restrictV4 K (A 3 r)
  let β₀ : Fin 5 → MvPolynomial (Fin 6) K := fun r => Perm4TheoremC.restrictV4 K (B r 3)
  have hrel : ∀ i l : Fin 4,
      Perm4TheoremC.restrictV4 K (Perm4TheoremC.T_mat (Perm4TheoremC.X8 K) (Perm4TheoremC.Y8 K) i l) =
      ∑ r : Fin 5, Perm4TheoremC.restrictV4 K (A i r) * Perm4TheoremC.restrictV4 K (B r l) := by
    intro i l
    have hij := congrArg (Perm4TheoremC.restrictV4 K) (congrFun (congrFun hAB i) l)
    rw [TMat_eq_T_mat] at hij
    simpa [Matrix.mul_apply, map_sum, map_mul] using hij.symm
  have hPQ : P₀ * Q₀ = 0 := by
    apply Matrix.ext; intro i l
    have h := (hrel i.castSucc l.castSucc).symm
    have hT0 : Perm4TheoremC.restrictV4 K
        (Perm4TheoremC.T_mat (Perm4TheoremC.X8 K) (Perm4TheoremC.Y8 K) i.castSucc l.castSucc) = 0 := by
      fin_cases i <;> fin_cases l <;>
        simp [Perm4TheoremC.T_mat, Fin.sum_univ_four, Perm4TheoremC.restrictV4,
              Perm4TheoremC.X8, Perm4TheoremC.Y8, Perm4TheoremC.idxX, Perm4TheoremC.idxY]
    simpa [P₀, Q₀, Matrix.mul_apply, hT0] using h
  have hPβ : P₀ *ᵥ β₀ = Perm4TheoremC.wV4 K := by
    funext i
    have h := (hrel i.castSucc 3).symm
    have hTw : Perm4TheoremC.restrictV4 K
        (Perm4TheoremC.T_mat (Perm4TheoremC.X8 K) (Perm4TheoremC.Y8 K) i.castSucc 3) =
        Perm4TheoremC.wV4 K i := by
      fin_cases i <;>
        simp [Perm4TheoremC.T_mat, Perm4TheoremC.wV4, Fin.sum_univ_four,
              Perm4TheoremC.restrictV4, Perm4TheoremC.X8, Perm4TheoremC.Y8,
              Perm4TheoremC.idxX, Perm4TheoremC.idxY]
    simpa [P₀, β₀, Matrix.mulVec, dotProduct, hTw] using h
  have hαQ : α₀ ᵥ* Q₀ = Perm4TheoremC.wV4 K := by
    funext l
    have h := (hrel 3 l.castSucc).symm
    have hTw : Perm4TheoremC.restrictV4 K
        (Perm4TheoremC.T_mat (Perm4TheoremC.X8 K) (Perm4TheoremC.Y8 K) 3 l.castSucc) =
        Perm4TheoremC.wV4 K l := by
      fin_cases l <;>
        simp [Perm4TheoremC.T_mat, Perm4TheoremC.wV4, Fin.sum_univ_four,
              Perm4TheoremC.restrictV4, Perm4TheoremC.X8, Perm4TheoremC.Y8,
              Perm4TheoremC.idxX, Perm4TheoremC.idxY]
    simpa [α₀, Q₀, Matrix.vecMul, dotProduct, hTw] using h
  exact Perm4TheoremC.width5_block_impossible_of_koszul
    (Perm4TheoremC.V4_hasKoszulSyz12 h2) P₀ Q₀ α₀ β₀
    (fun i r => restrictV4_isHomogeneous_one (hA1 i.castSucc r))
    (fun r l => restrictV4_isHomogeneous_one (hB1 r l.castSucc))
    hPQ hPβ hαQ

/-- Corollary 3.2 (Case 1) is impossible: if `ℓ₀ = μ₀ = 0` in a homogeneous `NormalForm5`,
    then `T` factors through width 5, contradicting Paper I Theorem 6.9. -/
theorem cor32_both_zero_impossible (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (ha0 : ∀ r, (N.a₀ r).IsHomogeneous 1)
    (hb0 : ∀ r, (N.b₀ r).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ = 0) (hμ : N.μ₀ = 0) : False := by
  have h11 : ∀ i j, (N.A₀ * N.B₀) i j +
      (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₁ i) * MvPolynomial.C (N.c₄ j) =
      Perm4S2.TMat K i j := by
    intro i j
    have := N.bideg_11 h i j
    simpa [hℓ, hμ] using this
  by_cases hc₁ : N.c₁ = 0
  · exact paperI_thm69_no_width5_T h2 N.A₀ N.B₀ hA0 hB0 (by
      apply Matrix.ext; intro i j; simpa [hc₁] using h11 i j)
  · by_cases hc₄ : N.c₄ = 0
    · exact paperI_thm69_no_width5_T h2 N.A₀ N.B₀ hA0 hB0 (by
        apply Matrix.ext; intro i j; simpa [hc₄] using h11 i j)
    · have hAb : N.A₀ *ᵥ N.b₀ = 0 := N.bideg_20_of_zero h hℓ hμ hc₁
      have haB : N.a₀ ᵥ* N.B₀ = 0 := N.bideg_02_of_zero h hℓ hμ hc₄
      let A' : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 8) K) :=
        N.A₀ + Matrix.vecMulVec ((MvPolynomial.C : K → MvPolynomial (Fin 8) K) ∘ N.c₁) N.a₀
      let B' : Matrix (Fin 5) (Fin 4) (MvPolynomial (Fin 8) K) :=
        N.B₀ + Matrix.vecMulVec N.b₀ ((MvPolynomial.C : K → MvPolynomial (Fin 8) K) ∘ N.c₄)
      have hA' : ∀ i r, (A' i r).IsHomogeneous 1 := fun i r => by
        simp only [A', Matrix.add_apply, Matrix.vecMulVec_apply, Function.comp_apply]
        exact (hA0 i r).add ((ha0 r).C_mul (N.c₁ i))
      have hB' : ∀ r j, (B' r j).IsHomogeneous 1 := fun r j => by
        simp only [B', Matrix.add_apply, Matrix.vecMulVec_apply, Function.comp_apply]
        exact (hB0 r j).add (by simpa [mul_comm] using (hb0 r).C_mul (N.c₄ j))
      have hAB' : A' * B' = Perm4S2.TMat K := by
        apply Matrix.ext; intro i j
        have hAb_i : (∑ l : Fin 5, N.A₀ i l * N.b₀ l) = 0 := congrFun hAb i
        have haB_j : (∑ l : Fin 5, N.a₀ l * N.B₀ l j) = 0 := congrFun haB j
        rw [← h11 i j]
        simp only [A', B', Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
                   Function.comp_apply]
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
        simp [dotProduct]
      exact paperI_thm69_no_width5_T h2 A' B' hA' hB' hAB'

end

end Perm4.PaperIThm69
