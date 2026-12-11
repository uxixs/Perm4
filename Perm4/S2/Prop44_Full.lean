import Mathlib
import Perm4.S2.Identities
import Perm4.S2.Irreducibility
import Perm4.S2.Gap2_Vk

open Matrix BigOperators

namespace Perm4S2

noncomputable section

variable {K : Type*} [Field K]

/-! ### 1. Gap 2: No Width-5 (hence no Width-3) Factorization on `V₄ = {x₄ = y₄ = 0}` -/

/-- On `V₄ = {x₄ = y₄ = 0}`, `TMat_V4 K` admits no width-5 homogeneous factorization
    `A * B = TMat_V4 K` in characteristic ≠ 2. -/
theorem gap2_V4_no_width5 (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 4) (Fin 5) (R6 K))
    (B : Matrix (Fin 5) (Fin 4) (R6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r l, (B r l).IsHomogeneous 1)
    (hAB : A * B = TMat_V4 K) : False := by
  let P₀ : Matrix (Fin 3) (Fin 5) (R6 K) := Matrix.of fun i r => A i.castSucc r
  let Q₀ : Matrix (Fin 5) (Fin 3) (R6 K) := Matrix.of fun r l => B r l.castSucc
  let α₀ : Fin 5 → R6 K := fun r => A 3 r
  let β₀ : Fin 5 → R6 K := fun r => B r 3
  have hPQ : P₀ * Q₀ = 0 := by
    apply Matrix.ext; intro i l
    have h := congrFun (congrFun hAB i.castSucc) l.castSucc
    have hT0 : TMat_V4 K i.castSucc l.castSucc = 0 := by
      fin_cases i <;> fin_cases l <;>
        simp [TMat_V4, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases]
    simpa [P₀, Q₀, Matrix.mul_apply, hT0] using h
  have hPβ : P₀ *ᵥ β₀ = Perm4TheoremC.wV4 K := by
    funext i
    have h := congrFun (congrFun hAB i.castSucc) 3
    have hTw : TMat_V4 K i.castSucc 3 = Perm4TheoremC.wV4 K i := by
      rw [← wVec_eq_wV4 K]
      fin_cases i <;> simp [TMat_V4, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases] <;> rfl
    simpa [P₀, β₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, hTw] using h
  have hαQ : α₀ ᵥ* Q₀ = Perm4TheoremC.wV4 K := by
    funext l
    have h := congrFun (congrFun hAB 3) l.castSucc
    have hTw : TMat_V4 K 3 l.castSucc = Perm4TheoremC.wV4 K l := by
      rw [← wVec_eq_wV4 K]
      fin_cases l <;> simp [TMat_V4, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases] <;> rfl
    simpa [α₀, Q₀, Matrix.vecMul, dotProduct, Matrix.mul_apply, hTw] using h
  exact Perm4TheoremC.width5_block_impossible_of_koszul
    (Perm4TheoremC.V4_hasKoszulSyz12 h2) P₀ Q₀ α₀ β₀
    (fun i r => hA1 i.castSucc r)
    (fun r l => hB1 r l.castSucc)
    hPQ hPβ hαQ

/-- Corollary: `TMat_V4 K` admits no width-3 homogeneous factorization either (pad by 0 to width 5). -/
theorem gap2_V4_no_width3 (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 4) (Fin 3) (R6 K))
    (B : Matrix (Fin 3) (Fin 4) (R6 K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r l, (B r l).IsHomogeneous 1)
    (hAB : A * B = TMat_V4 K) : False := by
  let A5 : Matrix (Fin 4) (Fin 5) (R6 K) := fun i r => if h : r.val < 3 then A i ⟨r.val, h⟩ else 0
  let B5 : Matrix (Fin 5) (Fin 4) (R6 K) := fun r l => if h : r.val < 3 then B ⟨r.val, h⟩ l else 0
  refine gap2_V4_no_width5 h2 A5 B5 (fun i r => ?_) (fun r l => ?_) ?_
  · dsimp only [A5]; split_ifs with h
    · exact hA1 i ⟨r.val, h⟩
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · dsimp only [B5]; split_ifs with h
    · exact hB1 ⟨r.val, h⟩ l
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [← hAB]; apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three]
    simp [A5, B5]

/-! ### 2. Proposition 4.4 (Part 1): No Width-3 Factorization of `TMat_S K` on `S = {x₁ = x₂ = 0}` -/

/-- Orthogonal kernel obstruction for `2 × 3` by `3 × 2` over any field `F`:
    if `A * B` is `2 × 2` with nonzero `vR, vL : Fin 3 → F` such that
    `A *ᵥ vR = 0`, `vL ᵥ* B = 0`, and `vL ⬝ᵥ vR = 0`, then `(A * B).det = 0`. -/
lemma orth_kernel_det_zero_2x3 {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 3) F) (B : Matrix (Fin 3) (Fin 2) F)
    (vR vL : Fin 3 → F)
    (hvR : vR ≠ 0) (hvL : vL ≠ 0)
    (hAvR : A *ᵥ vR = 0) (hvLB : vL ᵥ* B = 0)
    (horth : vL ⬝ᵥ vR = 0) :
    (A * B).det = 0 := by
  by_contra hdet
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hABu : (A * B) *ᵥ u = 0 := by
      rw [← Matrix.mulVec_mulVec]; change A *ᵥ (B.mulVecLin u) = 0; rw [hu, Matrix.mulVec_zero]
    have hadj : (A * B).det • u = 0 := by
      calc (A * B).det • u = ((A * B).det • (1 : Matrix (Fin 2) (Fin 2) F)) *ᵥ u := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = ((A * B).adjugate * (A * B)) *ᵥ u := by rw [Matrix.adjugate_mul]
        _ = (A * B).adjugate *ᵥ ((A * B) *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hABu, Matrix.mulVec_zero]
    funext i
    exact (mul_eq_zero.mp (by simpa using congrFun hadj i)).resolve_left hdet
  let φ : (Fin 3 → F) →ₗ[F] F :=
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
  have hrank_B : Module.finrank F (LinearMap.range B.mulVecLin) = 2 := by
    rw [LinearMap.finrank_range_of_inj hB_inj]; simp
  have hrank_ker : Module.finrank F (LinearMap.ker φ) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at hrn
    have h3 : Module.finrank F (Fin 3 → F) = 3 := by simp
    have h1 : Module.finrank F F = 1 := Module.finrank_self F
    rw [h3, h1] at hrn; omega
  have heq_sub : LinearMap.range B.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank_B, hrank_ker])
  have hvR_mem : vR ∈ LinearMap.range B.mulVecLin := by
    rw [heq_sub, LinearMap.mem_ker]; exact horth
  rcases hvR_mem with ⟨u, hu⟩
  have hu_ne : u ≠ 0 := fun hu0 => hvR (by subst hu0; simpa using hu.symm)
  have hABu : (A * B) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec]; change A *ᵥ (B.mulVecLin u) = 0; rw [hu, hAvR]
  have hadj : (A * B).det • u = 0 := by
    calc (A * B).det • u = ((A * B).det • (1 : Matrix (Fin 2) (Fin 2) F)) *ᵥ u := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((A * B).adjugate * (A * B)) *ᵥ u := by rw [Matrix.adjugate_mul]
      _ = (A * B).adjugate *ᵥ ((A * B) *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hABu, Matrix.mulVec_zero]
  apply hu_ne; funext i
  exact (mul_eq_zero.mp (by simpa using congrFun hadj i)).resolve_left hdet

/-- Restriction `R6S K →+* R4 K` setting `y₁ = y₂ = 0` (`X 4 ↦ 0, X 5 ↦ 0`). -/
def restrictY12Zero : R6S K →+* R4 K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 6 =>
    if h : i.val < 4 then MvPolynomial.X ⟨i.val, h⟩ else 0)

/-- Embed `R4 K →+* R6S K` on the first 4 variables (`y₄, x₃, x₄, y₃`). -/
def embedR4toR6S : R4 K →+* R6S K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 4 => MvPolynomial.X ⟨i.val, by omega⟩)

/-- Any degree-1 homogeneous polynomial in `MvPolynomial (Fin n) K` is a linear combination of `X i`. -/
private lemma homog1_eq_sum_X {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin n, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  apply MvPolynomial.ext; intro d
  rw [MvPolynomial.coeff_sum]
  by_cases hdeg : d.degree = 1
  · have hsum : ∑ i ∈ d.support, d i = 1 := by simpa [Finsupp.degree_apply] using hdeg
    have hne : d.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
    rcases hne with ⟨m, hm⟩
    have hpos : 1 ≤ d m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hsub : d.support = {m} := by
      ext k; simp only [Finset.mem_singleton]
      constructor
      · intro hk; by_contra hkm
        have hkpos : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
        have hpair : ({m, k} : Finset (Fin n)) ⊆ d.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun i => d i) hpair
        simp [Finset.sum_pair (Ne.symm hkm)] at hle; omega
      · rintro rfl; exact hm
    have hdm : d m = 1 := by simpa [hsub] using hsum
    have hd_eq : d = Finsupp.single m 1 := by
      ext k
      by_cases hkm : k = m
      · subst hkm; simp [hdm]
      · rw [Finsupp.notMem_support_iff.mp (by simp [hsub, hkm]), Finsupp.single_eq_of_ne hkm]
    rw [hd_eq, Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro i _ him
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, him]
    · intro h; exact absurd (Finset.mem_univ m) h
  · have hp0 : p.coeff d = 0 := by
      by_contra hne
      exact hdeg (by simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hp hne)
    rw [hp0]; symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    have hne : Finsupp.single i 1 ≠ d := fun h => hdeg (by rw [← h]; simp [Finsupp.degree_apply])
    simp [hne]

private lemma eval_zero_of_homog1 {n : ℕ} (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous 1) :
    MvPolynomial.eval (0 : Fin n → K) p = 0 := by
  rw [homog1_eq_sum_X p hp]
  simp

private lemma restrictY12Zero_homog1 (p : R6S K) (hp : p.IsHomogeneous 1) :
    (restrictY12Zero p).IsHomogeneous 1 := by
  rw [homog1_eq_sum_X p hp, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [map_mul]
  have hC : restrictY12Zero (MvPolynomial.C (p.coeff (Finsupp.single i 1))) =
      MvPolynomial.C (p.coeff (Finsupp.single i 1)) := by
    simp [restrictY12Zero]
  have hX : restrictY12Zero (MvPolynomial.X i : R6S K) =
      if h : i.val < 4 then MvPolynomial.X (⟨i.val, h⟩ : Fin 4) else 0 := by
    simp [restrictY12Zero]
  rw [hC, hX]
  by_cases h : i.val < 4
  · rw [dif_pos h]
    exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X K (⟨i.val, h⟩ : Fin 4)) _
  · rw [dif_neg h, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Every homogeneous degree-1 polynomial in `R6S K` decomposes uniquely as
    `embedR4toR6S p0 + C c1 * X 4 + C c2 * X 5`. -/
lemma split_homog1_R6S (p : R6S K) (hp : p.IsHomogeneous 1) :
    p = embedR4toR6S (restrictY12Zero p) +
        MvPolynomial.C (p.coeff (Finsupp.single 4 1)) * MvPolynomial.X 4 +
        MvPolynomial.C (p.coeff (Finsupp.single 5 1)) * MvPolynomial.X 5 := by
  have hp_sum := homog1_eq_sum_X p hp
  conv_lhs => rw [hp_sum]
  conv_rhs => rw [hp_sum]
  simp only [restrictY12Zero, embedR4toR6S, Fin.sum_univ_six, map_add, map_mul,
             MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
             show (0 : Fin 6).val < 4 by decide, show (1 : Fin 6).val < 4 by decide,
             show (2 : Fin 6).val < 4 by decide, show (3 : Fin 6).val < 4 by decide,
             show ¬((4 : Fin 6).val < 4) by decide, show ¬((5 : Fin 6).val < 4) by decide, show (5 : Fin 6) ≠ 4 by decide,
             ↓reduceDIte, mul_zero, add_zero]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
             Finsupp.single_eq_single_iff]
  simp

set_option maxHeartbeats 800000 in
/-- **Proposition 4.4 (Part 1)**: On `S = {x₁ = x₂ = 0}`, `TMat_S K` admits NO width-3
    homogeneous factorization `A * B = TMat_S K` over `R6S K` (any field `K`). -/
theorem prop44_part1_no_width3_TMat_S
    (A : Matrix (Fin 4) (Fin 3) (R6S K))
    (B : Matrix (Fin 3) (Fin 4) (R6S K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r l, (B r l).IsHomogeneous 1)
    (hAB : A * B = TMat_S K) : False := by
  let Atop0 : Matrix (Fin 2) (Fin 3) (R4 K) := fun i r => restrictY12Zero (A ⟨i.val, by omega⟩ r)
  let Abot0 : Matrix (Fin 2) (Fin 3) (R4 K) := fun i r => restrictY12Zero (A ⟨2 + i.val, by omega⟩ r)
  let Bleft0 : Matrix (Fin 3) (Fin 2) (R4 K) := fun r j => restrictY12Zero (B r ⟨j.val, by omega⟩)
  let Bright0 : Matrix (Fin 3) (Fin 2) (R4 K) := fun r j => restrictY12Zero (B r ⟨2 + j.val, by omega⟩)
  have hmul0 : ∀ i j : Fin 4,
      (∑ r : Fin 3, restrictY12Zero (A i r) * restrictY12Zero (B r j)) =
      restrictY12Zero (TMat_S K i j) := fun i j => by
    have h := congrArg restrictY12Zero (congrFun (congrFun hAB i) j)
    simpa [Matrix.mul_apply, map_sum, map_mul] using h
  have hU0 : Atop0 * Bleft0 = !![0, qPoly K; qPoly K, 0] := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have h := hmul0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    fin_cases i <;> fin_cases j <;>
      simpa [Atop0, Bleft0, TMat_S, UMat, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases,
             restrictY12Zero, qPoly] using h
  have hbot_left : Abot0 * Bleft0 = 0 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have h := hmul0 ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩
    fin_cases i <;> fin_cases j <;>
      simpa [Abot0, Bleft0, TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec,
             finSumFinEquiv, Fin.addCases, restrictY12Zero] using h
  have htop_right : Atop0 * Bright0 = 0 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have h := hmul0 ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩
    fin_cases i <;> fin_cases j <;>
      simpa [Atop0, Bright0, TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec,
             finSumFinEquiv, Fin.addCases, restrictY12Zero] using h
  have hbot_right : Abot0 * Bright0 = 0 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have h := hmul0 ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩
    fin_cases i <;> fin_cases j <;>
      simpa [Abot0, Bright0, TMat_S, Matrix.fromBlocks, finSumFinEquiv, Fin.addCases,
             restrictY12Zero] using h
  let ev1 : R6S K →+* R4 K := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun m : Fin 6 => if h : m.val < 4 then MvPolynomial.X ⟨m.val, h⟩ else if m = 4 then 1 else 0)
  let ev2 : R6S K →+* R4 K := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun m : Fin 6 => if h : m.val < 4 then MvPolynomial.X ⟨m.val, h⟩ else if m = 5 then 1 else 0)
  have hev1_e : ∀ p : R4 K, ev1 (embedR4toR6S p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev1, embedR4toR6S]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p k hp => rw [map_mul, map_mul, hp]; simp [ev1, embedR4toR6S, k.isLt]
  have hev2_e : ∀ p : R4 K, ev2 (embedR4toR6S p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev2, embedR4toR6S]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p k hp => rw [map_mul, map_mul, hp]; simp [ev2, embedR4toR6S, k.isLt]
  by_cases hBr0 : Bright0 = 0
  · let B1 : Matrix (Fin 3) (Fin 2) K := fun r j => (B r ⟨2 + j.val, by omega⟩).coeff (Finsupp.single 4 1)
    let B2 : Matrix (Fin 3) (Fin 2) K := fun r j => (B r ⟨2 + j.val, by omega⟩).coeff (Finsupp.single 5 1)
    have hB_split : ∀ (r : Fin 3) (j : Fin 2),
        B r ⟨2 + j.val, by omega⟩ =
        MvPolynomial.C (B1 r j) * MvPolynomial.X 4 + MvPolynomial.C (B2 r j) * MvPolynomial.X 5 := by
      intro r j
      have hs := split_homog1_R6S (B r ⟨2 + j.val, by omega⟩) (hB1 r ⟨2 + j.val, by omega⟩)
      have h0 : restrictY12Zero (B r ⟨2 + j.val, by omega⟩) = 0 := congrFun (congrFun hBr0 r) j
      simpa [B1, B2, h0] using hs
    have hAtop_B1 : Atop0 * B1.map (MvPolynomial.C : K → R4 K) = !![0, 0; MvPolynomial.X 2, MvPolynomial.X 1] := by
      apply Matrix.ext; intro i j
      have h := congrArg ev1 (congrFun (congrFun hAB ⟨i.val, by omega⟩) ⟨2 + j.val, by omega⟩)
      have hexp : ev1 ((A * B) ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩) =
          (∑ r : Fin 3, Atop0 i r * MvPolynomial.C (B1 r j)) +
          MvPolynomial.C (∑ r : Fin 3, (A ⟨i.val, by omega⟩ r).coeff (Finsupp.single 4 1) * B1 r j) := by
        rw [Matrix.mul_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [split_homog1_R6S (A ⟨i.val, by omega⟩ r) (hA1 ⟨i.val, by omega⟩ r), hB_split r j]
        simp only [map_add, map_mul, hev1_e, ev1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                   show ¬((4 : Fin 6).val < 4) by decide, show ¬((5 : Fin 6).val < 4) by decide, show (5 : Fin 6) ≠ 4 by decide,
                   ↓reduceDIte, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, Atop0, add_mul]
      rw [hexp] at h
      have hhom_sum : (∑ r : Fin 3, Atop0 i r * MvPolynomial.C (B1 r j)).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => by
          rw [mul_comm]; exact (restrictY12Zero_homog1 _ (hA1 ⟨i.val, by omega⟩ r)).C_mul _
      have hc0 : (∑ r : Fin 3, (A ⟨i.val, by omega⟩ r).coeff (Finsupp.single 4 1) * B1 r j) = 0 := by
        have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h
        have hp0 := eval_zero_of_homog1 _ hhom_sum
        have hT0 : MvPolynomial.eval (0 : Fin 4 → K) (ev1 (TMat_S K ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩)) = 0 := by
          fin_cases i <;> fin_cases j <;>
            simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev1]
        rw [map_add, hp0, hT0, MvPolynomial.eval_C, zero_add] at h0; exact h0
      rw [hc0, map_zero, add_zero] at h
      rw [Matrix.mul_apply]
      simpa [Matrix.map_apply] using h.trans (by
        fin_cases i <;> fin_cases j <;>
          simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev1])
    have hAtop_B2 : Atop0 * B2.map (MvPolynomial.C : K → R4 K) = !![MvPolynomial.X 2, MvPolynomial.X 1; 0, 0] := by
      apply Matrix.ext; intro i j
      have h := congrArg ev2 (congrFun (congrFun hAB ⟨i.val, by omega⟩) ⟨2 + j.val, by omega⟩)
      have hexp : ev2 ((A * B) ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩) =
          (∑ r : Fin 3, Atop0 i r * MvPolynomial.C (B2 r j)) +
          MvPolynomial.C (∑ r : Fin 3, (A ⟨i.val, by omega⟩ r).coeff (Finsupp.single 5 1) * B2 r j) := by
        rw [Matrix.mul_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [split_homog1_R6S (A ⟨i.val, by omega⟩ r) (hA1 ⟨i.val, by omega⟩ r), hB_split r j]
        simp only [map_add, map_mul, hev2_e, ev2, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                   show ¬((4 : Fin 6).val < 4) by decide, show ¬((5 : Fin 6).val < 4) by decide, show (5 : Fin 6) ≠ 4 by decide,
                   show (4 : Fin 6) ≠ 5 by decide, ↓reduceDIte, ↓reduceIte, mul_one, mul_zero,
                   zero_add, add_zero, Atop0, add_mul, zero_mul]
      rw [hexp] at h
      have hhom_sum : (∑ r : Fin 3, Atop0 i r * MvPolynomial.C (B2 r j)).IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => by
          rw [mul_comm]; exact (restrictY12Zero_homog1 _ (hA1 ⟨i.val, by omega⟩ r)).C_mul _
      have hc0 : (∑ r : Fin 3, (A ⟨i.val, by omega⟩ r).coeff (Finsupp.single 5 1) * B2 r j) = 0 := by
        have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h
        have hp0 := eval_zero_of_homog1 _ hhom_sum
        have hT0 : MvPolynomial.eval (0 : Fin 4 → K) (ev2 (TMat_S K ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩)) = 0 := by
          fin_cases i <;> fin_cases j <;>
            simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev2]
        rw [map_add, hp0, hT0, MvPolynomial.eval_C, zero_add] at h0; exact h0
      rw [hc0, map_zero, add_zero] at h
      rw [Matrix.mul_apply]
      simpa [Matrix.map_apply] using h.trans (by
        fin_cases i <;> fin_cases j <;>
          simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev2])
    let D : Matrix (Fin 3) (Fin 2 ⊕ Fin 2) K := Matrix.fromCols B1 B2
    have hnot_inj : ¬ Function.Injective D.mulVecLin := by
      intro hinj
      have hle : Module.finrank K (Fin 2 ⊕ Fin 2 → K) ≤ Module.finrank K (Fin 3 → K) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      simp [Module.finrank_pi_fintype] at hle
    have ⟨v, hv_ne, hv0⟩ : ∃ v : Fin 2 ⊕ Fin 2 → K, v ≠ 0 ∧ D *ᵥ v = 0 := by
      by_contra hall; push Not at hall
      exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun hne => hall v hne hv)
    let c1 : Fin 2 → K := fun j => v (Sum.inl j)
    let c2 : Fin 2 → K := fun j => v (Sum.inr j)
    have hsum : B1 *ᵥ c1 + B2 *ᵥ c2 = 0 := by
      funext r; simpa [D, c1, c2, Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type] using congrFun hv0 r
    have hlift : (B1.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c1) +
                 (B2.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c2) = 0 := by
      funext r
      have hr := congrArg (MvPolynomial.C : K → R4 K) (congrFun hsum r)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hr
    have hA0 : Atop0 *ᵥ ((B1.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c1)) +
               Atop0 *ᵥ ((B2.map (MvPolynomial.C : K → R4 K)) *ᵥ (MvPolynomial.C ∘ c2)) = 0 := by
      rw [← Matrix.mulVec_add, hlift, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAtop_B1, hAtop_B2] at hA0
    have hr0 : (MvPolynomial.X 2 * MvPolynomial.C (c2 0) + MvPolynomial.X 1 * MvPolynomial.C (c2 1) : R4 K) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA0 0
    have hr1 : (MvPolynomial.X 2 * MvPolynomial.C (c1 0) + MvPolynomial.X 1 * MvPolynomial.C (c1 1) : R4 K) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA0 1
    have hc20 : c2 0 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hr0
    have hc21 : c2 1 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hr0
    have hc10 : c1 0 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hr1
    have hc11 : c1 1 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hr1
    apply hv_ne; funext x; rcases x with j | j <;> fin_cases j <;> assumption
  · by_cases hAb0 : Abot0 = 0
    · let A1 : Matrix (Fin 2) (Fin 3) K := fun i r => (A ⟨2 + i.val, by omega⟩ r).coeff (Finsupp.single 4 1)
      let A2 : Matrix (Fin 2) (Fin 3) K := fun i r => (A ⟨2 + i.val, by omega⟩ r).coeff (Finsupp.single 5 1)
      have hA_split : ∀ (i : Fin 2) (r : Fin 3),
          A ⟨2 + i.val, by omega⟩ r =
          MvPolynomial.C (A1 i r) * MvPolynomial.X 4 + MvPolynomial.C (A2 i r) * MvPolynomial.X 5 := by
        intro i r
        have hs := split_homog1_R6S (A ⟨2 + i.val, by omega⟩ r) (hA1 ⟨2 + i.val, by omega⟩ r)
        have h0 : restrictY12Zero (A ⟨2 + i.val, by omega⟩ r) = 0 := congrFun (congrFun hAb0 i) r
        simpa [A1, A2, h0] using hs
      have hA1_Bleft : A1.map (MvPolynomial.C : K → R4 K) * Bleft0 = !![0, MvPolynomial.X 2; 0, MvPolynomial.X 1] := by
        apply Matrix.ext; intro i j
        have h := congrArg ev1 (congrFun (congrFun hAB ⟨2 + i.val, by omega⟩) ⟨j.val, by omega⟩)
        have hexp : ev1 ((A * B) ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩) =
            (∑ r : Fin 3, MvPolynomial.C (A1 i r) * Bleft0 r j) +
            MvPolynomial.C (∑ r : Fin 3, A1 i r * (B r ⟨j.val, by omega⟩).coeff (Finsupp.single 4 1)) := by
          rw [Matrix.mul_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [hA_split i r, split_homog1_R6S (B r ⟨j.val, by omega⟩) (hB1 r ⟨j.val, by omega⟩)]
          simp only [map_add, map_mul, hev1_e, ev1, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                     show ¬((4 : Fin 6).val < 4) by decide, show ¬((5 : Fin 6).val < 4) by decide, show (5 : Fin 6) ≠ 4 by decide,
                     ↓reduceDIte, ↓reduceIte, mul_one, mul_zero, add_zero, Bleft0, mul_add]
        rw [hexp] at h
        have hhom_sum : (∑ r : Fin 3, MvPolynomial.C (A1 i r) * Bleft0 r j).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => (restrictY12Zero_homog1 _ (hB1 r ⟨j.val, by omega⟩)).C_mul _
        have hc0 : (∑ r : Fin 3, A1 i r * (B r ⟨j.val, by omega⟩).coeff (Finsupp.single 4 1)) = 0 := by
          have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h
          have hp0 := eval_zero_of_homog1 _ hhom_sum
          have hT0 : MvPolynomial.eval (0 : Fin 4 → K) (ev1 (TMat_S K ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩)) = 0 := by
            fin_cases i <;> fin_cases j <;>
              simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev1]
          rw [map_add, hp0, hT0, MvPolynomial.eval_C, zero_add] at h0; exact h0
        rw [hc0, map_zero, add_zero] at h
        rw [Matrix.mul_apply]
        simpa [Matrix.map_apply] using h.trans (by
          fin_cases i <;> fin_cases j <;>
            simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev1])
      have hA2_Bleft : A2.map (MvPolynomial.C : K → R4 K) * Bleft0 = !![MvPolynomial.X 2, 0; MvPolynomial.X 1, 0] := by
        apply Matrix.ext; intro i j
        have h := congrArg ev2 (congrFun (congrFun hAB ⟨2 + i.val, by omega⟩) ⟨j.val, by omega⟩)
        have hexp : ev2 ((A * B) ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩) =
            (∑ r : Fin 3, MvPolynomial.C (A2 i r) * Bleft0 r j) +
            MvPolynomial.C (∑ r : Fin 3, A2 i r * (B r ⟨j.val, by omega⟩).coeff (Finsupp.single 5 1)) := by
          rw [Matrix.mul_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [hA_split i r, split_homog1_R6S (B r ⟨j.val, by omega⟩) (hB1 r ⟨j.val, by omega⟩)]
          simp only [map_add, map_mul, hev2_e, ev2, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                     show ¬((4 : Fin 6).val < 4) by decide, show ¬((5 : Fin 6).val < 4) by decide, show (5 : Fin 6) ≠ 4 by decide,
                     show (4 : Fin 6) ≠ 5 by decide, ↓reduceDIte, ↓reduceIte, mul_one, mul_zero,
                     zero_add, add_zero, Bleft0, mul_add]
        rw [hexp] at h
        have hhom_sum : (∑ r : Fin 3, MvPolynomial.C (A2 i r) * Bleft0 r j).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => (restrictY12Zero_homog1 _ (hB1 r ⟨j.val, by omega⟩)).C_mul _
        have hc0 : (∑ r : Fin 3, A2 i r * (B r ⟨j.val, by omega⟩).coeff (Finsupp.single 5 1)) = 0 := by
          have h0 := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h
          have hp0 := eval_zero_of_homog1 _ hhom_sum
          have hT0 : MvPolynomial.eval (0 : Fin 4 → K) (ev2 (TMat_S K ⟨2 + i.val, by omega⟩ ⟨j.val, by omega⟩)) = 0 := by
            fin_cases i <;> fin_cases j <;>
              simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev2]
          rw [map_add, hp0, hT0, MvPolynomial.eval_C, zero_add] at h0; exact h0
        rw [hc0, map_zero, add_zero] at h
        rw [Matrix.mul_apply]
        simpa [Matrix.map_apply] using h.trans (by
          fin_cases i <;> fin_cases j <;>
            simp [TMat_S, MMat, Matrix.fromBlocks, Matrix.vecMulVec, finSumFinEquiv, Fin.addCases, ev2])
      let D : Matrix (Fin 3) (Fin 2 ⊕ Fin 2) K := Matrix.fromCols A1ᵀ A2ᵀ
      have hnot_inj : ¬ Function.Injective D.mulVecLin := by
        intro hinj
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simp [Module.finrank_pi_fintype] at hle
      have ⟨v, hv_ne, hv0⟩ : ∃ v : Fin 2 ⊕ Fin 2 → K, v ≠ 0 ∧ D *ᵥ v = 0 := by
        by_contra hall; push Not at hall
        exact hnot_inj ((injective_iff_map_eq_zero _).mpr fun v hv => by_contra fun hne => hall v hne hv)
      let c1 : Fin 2 → K := fun j => v (Sum.inl j)
      let c2 : Fin 2 → K := fun j => v (Sum.inr j)
      have hsum : c1 ᵥ* A1 + c2 ᵥ* A2 = 0 := by
        funext r
        have hr := congrFun hv0 r
        simpa [D, c1, c2, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.fromCols,
               Fintype.sum_sum_type, mul_comm] using hr
      have hlift : (MvPolynomial.C ∘ c1) ᵥ* (A1.map (MvPolynomial.C : K → R4 K)) +
                   (MvPolynomial.C ∘ c2) ᵥ* (A2.map (MvPolynomial.C : K → R4 K)) = 0 := by
        funext r
        have hr := congrArg (MvPolynomial.C : K → R4 K) (congrFun hsum r)
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hr
      have hB0 : ((MvPolynomial.C ∘ c1) ᵥ* (A1.map (MvPolynomial.C : K → R4 K))) ᵥ* Bleft0 +
                 ((MvPolynomial.C ∘ c2) ᵥ* (A2.map (MvPolynomial.C : K → R4 K))) ᵥ* Bleft0 = 0 := by
        rw [← Matrix.add_vecMul, hlift, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hA1_Bleft, hA2_Bleft] at hB0
      have hr0 : (MvPolynomial.C (c2 0) * MvPolynomial.X 2 + MvPolynomial.C (c2 1) * MvPolynomial.X 1 : R4 K) = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] using congrFun hB0 0
      have hr1 : (MvPolynomial.C (c1 0) * MvPolynomial.X 2 + MvPolynomial.C (c1 1) * MvPolynomial.X 1 : R4 K) = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] using congrFun hB0 1
      have hc20 : c2 0 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hr0
      have hc21 : c2 1 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hr0
      have hc10 : c1 0 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 0, 1, 0] : Fin 4 → K)) hr1
      have hc11 : c1 1 = 0 := by simpa using congrArg (MvPolynomial.eval (![0, 1, 0, 0] : Fin 4 → K)) hr1
      apply hv_ne; funext x; rcases x with j | j <;> fin_cases j <;> assumption
    · let F := FractionRing (R4 K)
      let ι : R4 K →+* F := algebraMap (R4 K) F
      have hι_inj : Function.Injective ι := IsFractionRing.injective (R4 K) F
      have ⟨j0, hj0⟩ : ∃ j0 : Fin 2, (fun r => Bright0 r j0) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hBr0; apply Matrix.ext; intro r j; exact congrFun (hall j) r
      have ⟨i0, hi0⟩ : ∃ i0 : Fin 2, (fun r => Abot0 i0 r) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hAb0; apply Matrix.ext; intro i r; exact congrFun (hall i) r
      let vR : Fin 3 → F := fun r => ι (Bright0 r j0)
      let vL : Fin 3 → F := fun r => ι (Abot0 i0 r)
      have hvR_ne : vR ≠ 0 := fun h => hj0 (funext fun r => hι_inj (by simpa [vR] using congrFun h r))
      have hvL_ne : vL ≠ 0 := fun h => hi0 (funext fun r => hι_inj (by simpa [vL] using congrFun h r))
      have hAvR : Atop0.map ι *ᵥ vR = 0 := by
        funext i
        have h := congrArg ι (congrFun (congrFun htop_right i) j0)
        simpa [vR, Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum, map_mul] using h
      have hvLB : vL ᵥ* Bleft0.map ι = 0 := by
        funext j
        have h := congrArg ι (congrFun (congrFun hbot_left i0) j)
        simpa [vL, Matrix.vecMul, dotProduct, Matrix.mul_apply, map_sum, map_mul] using h
      have horth : vL ⬝ᵥ vR = 0 := by
        have h := congrArg ι (congrFun (congrFun hbot_right i0) j0)
        simpa [vL, vR, dotProduct, Matrix.mul_apply, map_sum, map_mul] using h
      have hdet0 := orth_kernel_det_zero_2x3 (Atop0.map ι) (Bleft0.map ι) vR vL hvR_ne hvL_ne hAvR hvLB horth
      have hmul_map : Atop0.map ι * Bleft0.map ι = (Atop0 * Bleft0).map ι := by
        apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hmul_map, hU0] at hdet0
      simp only [Matrix.det_fin_two, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
                 Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_zero,
                 zero_mul, zero_sub, neg_eq_zero, mul_self_eq_zero] at hdet0
      exact (qPoly_prime K).ne_zero (hι_inj (by simpa using hdet0))

end

end Perm4S2