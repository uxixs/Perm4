import Perm4.BidegreeAndAbsorption
import Perm4.PaperIThm69
import Perm4.S1.PartB_PureX_CaseIb

namespace Perm4.Bridge32ToThmC

open MvPolynomial Perm4TheoremC
open scoped Matrix

/-- Extract a `LinearForm8 K` from any homogeneous degree-1 polynomial in `MvPolynomial (Fin 8) K`. -/
noncomputable def ofHomog1 {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 8) K) : LinearForm8 K where
  α i := MvPolynomial.eval (Pi.single (idxX i) (1 : K)) p
  β j := MvPolynomial.eval (Pi.single (idxY j) (1 : K)) p

lemma ofHomog1_toPoly {K : Type*} [CommRing K]
    {p : MvPolynomial (Fin 8) K} (hp : p.IsHomogeneous 1) :
    (ofHomog1 p).toPoly = p := by
  classical
  have hsub : p.support ⊆ (Finset.univ : Finset (Fin 8)).image (fun m => Finsupp.single m 1) := by
    intro d hd
    have hdeg : ∑ i ∈ d.support, d i = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hd)
    have hpos : ∀ i ∈ d.support, 1 ≤ d i := fun i hi =>
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : d.support.card ≤ ∑ i ∈ d.support, d i := by
      simpa using Finset.card_nsmul_le_sum d.support (fun i => d i) 1 hpos
    have hne : d.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hdeg
    have hge : 1 ≤ d.support.card := Finset.Nonempty.card_pos hne
    have hcard : d.support.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard with ⟨m, hm⟩
    have hdm : d m = 1 := by
      simpa [hm] using hdeg
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [hdm]
    · have hk : k ∉ d.support := by simp [hm, hkm]
      simp [Finsupp.notMem_support_iff.mp hk, hkm]
  have hlin : ∃ c : Fin 8 → K, p = ∑ m : Fin 8, C (c m) * X m := by
    have hsum := MvPolynomial.as_sum p
    rw [Finset.sum_subset hsub] at hsum
    · rw [Finset.sum_image] at hsum
      · refine ⟨fun m => p.coeff (Finsupp.single m 1), hsum.trans (Finset.sum_congr rfl fun m _ => ?_)⟩
        simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
      · intro a _ b _ hab
        have := congrArg (fun f : Fin 8 →₀ ℕ => f a) hab
        by_contra hne
        simp [hne] at this
    · intro d _ hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
  rcases hlin with ⟨c, rfl⟩
  simp only [LinearForm8.toPoly, ofHomog1, X8, Y8, idxX, idxY, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

lemma ofHomog1_not_isZero {K : Type*} [CommRing K]
    {p : MvPolynomial (Fin 8) K} (hp : p.IsHomogeneous 1) (hne : p ≠ 0) :
    ¬ (ofHomog1 p).isZero := by
  intro h0
  apply hne
  rw [← ofHomog1_toPoly hp]
  simp [LinearForm8.toPoly, h0.1, h0.2]

/-- Any width-5 degree-1 factorization of `T` modulo `ℓ.toPoly` contradicts `theorem_C_full`. -/
theorem false_of_quotient_width5 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (ℓ : LinearForm8 K) (hℓ : ¬ ℓ.isZero)
    (A : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 8) K))
    (B : Matrix (Fin 5) (Fin 4) (MvPolynomial (Fin 8) K))
    (hA1 : ∀ i r, (A i r).IsHomogeneous 1)
    (hB1 : ∀ r l, (B r l).IsHomogeneous 1)
    (hmod :
      let π := Ideal.Quotient.mk (Ideal.span ({ℓ.toPoly} : Set (MvPolynomial (Fin 8) K)))
      A.map π * B.map π = (Perm4S2.TMat K).map π) : False := by
  refine (theorem_C_full h2 ℓ hℓ).false ⟨fun i r => ofHomog1 (A i r), fun r l => ofHomog1 (B r l), ?_⟩
  intro i l
  have hij := congrFun (congrFun hmod i) l
  simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum] at hij
  have hmem :
      Perm4S2.TMat K i l - ∑ r : Fin 5, A i r * B r l ∈
        Ideal.span ({ℓ.toPoly} : Set (MvPolynomial (Fin 8) K)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hij.symm
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [← Perm4.PaperIThm69.TMat_eq_T_mat]
  simpa [ofHomog1_toPoly (hA1 _ _), ofHomog1_toPoly (hB1 _ _)] using hq

/-- Corollary 3.2 (one-zero or proportional `ℓ₀, μ₀`) is impossible by Theorem C. -/
theorem cor32_one_zero_or_prop_impossible {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0)
    (hdep : N.μ₀ = 0 ∨ ∃ lam : K, lam ≠ 0 ∧ N.μ₀ = MvPolynomial.C lam * N.ℓ₀) : False := by
  let ℓ : LinearForm8 K := ofHomog1 N.ℓ₀
  have hℓpoly : ℓ.toPoly = N.ℓ₀ := ofHomog1_toPoly hℓ1
  have hℓne : ¬ ℓ.isZero := ofHomog1_not_isZero hℓ1 hℓ
  let π := Ideal.Quotient.mk (Ideal.span ({ℓ.toPoly} : Set (MvPolynomial (Fin 8) K)))
  have hπ : π N.ℓ₀ = 0 := by
    rw [← hℓpoly, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  exact false_of_quotient_width5 h2 ℓ hℓne N.A₀ N.B₀ hA0 hB0
    (N.cor32_one_zero_or_prop h hℓ hdep π hπ)


/-- Corollary 3.2 (symmetric case `ℓ₀ = 0`, `μ₀ ≠ 0`) is impossible by Theorem C. -/
theorem cor32_ell_zero_mu_ne_impossible {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (hμ1 : N.μ₀.IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ = 0) (hμ : N.μ₀ ≠ 0) : False := by
  let μ : LinearForm8 K := ofHomog1 N.μ₀
  have hμpoly : μ.toPoly = N.μ₀ := ofHomog1_toPoly hμ1
  have hμne : ¬ μ.isZero := ofHomog1_not_isZero hμ1 hμ
  let π := Ideal.Quotient.mk (Ideal.span ({μ.toPoly} : Set (MvPolynomial (Fin 8) K)))
  have hπμ : π N.μ₀ = 0 := by
    rw [← hμpoly, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hπℓ : π N.ℓ₀ = 0 := by simp [hℓ]
  have hab_c4 : ∀ j : Fin 4, (N.a₀ ⬝ᵥ N.b₀) * MvPolynomial.C (N.c₄ j) = 0 := by
    intro j
    have h01 := congrFun (N.bideg_01 h) j
    simp only [hℓ, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
               Pi.zero_apply] at h01
    exact (mul_eq_zero.mp h01).resolve_left hμ
  have hmod : N.A₀.map π * N.B₀.map π = (Perm4S2.TMat K).map π := by
    apply Matrix.ext; intro i j
    have h11 := congrArg π (N.bideg_11 h i j)
    have hmap_mul : π ((N.A₀ * N.B₀) i j) = (N.A₀.map π * N.B₀.map π) i j := by
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [map_add, map_add, map_add, map_add, hmap_mul] at h11
    simp only [map_mul, hπℓ, hπμ, zero_mul, add_zero] at h11
    have hab_ij : π (N.a₀ ⬝ᵥ N.b₀) * π (MvPolynomial.C (N.c₁ i)) * π (MvPolynomial.C (N.c₄ j)) = 0 := by
      have hc := congrArg π (hab_c4 j)
      rw [map_mul, map_zero] at hc
      calc π (N.a₀ ⬝ᵥ N.b₀) * π (MvPolynomial.C (N.c₁ i)) * π (MvPolynomial.C (N.c₄ j))
          = (π (N.a₀ ⬝ᵥ N.b₀) * π (MvPolynomial.C (N.c₄ j))) * π (MvPolynomial.C (N.c₁ i)) := by ring
        _ = 0 * π (MvPolynomial.C (N.c₁ i)) := by rw [hc]
        _ = 0 := by ring
    rw [hab_ij, add_zero] at h11
    simpa using h11
  exact false_of_quotient_width5 h2 μ hμne N.A₀ N.B₀ hA0 hB0 hmod


/-- Lemma 4.1 (absorption case `b₀ = ℓ₀ • C v₁`) is impossible by Theorem C. -/
theorem lemma41_absorption_impossible {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1)
    (hμ1 : N.μ₀.IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (v₁ : Fin 5 → K)
    (hb₀ : N.b₀ = N.ℓ₀ • (fun r => MvPolynomial.C (v₁ r))) : False := by
  let ℓ : LinearForm8 K := ofHomog1 N.ℓ₀
  have hℓpoly : ℓ.toPoly = N.ℓ₀ := ofHomog1_toPoly hℓ1
  have hℓne : ¬ ℓ.isZero := ofHomog1_not_isZero hℓ1 hℓ
  let π := Ideal.Quotient.mk (Ideal.span ({ℓ.toPoly} : Set (MvPolynomial (Fin 8) K)))
  have hπ : π N.ℓ₀ = 0 := by
    rw [← hℓpoly, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let w₁ : Fin 5 → MvPolynomial (Fin 8) K := fun r => MvPolynomial.C (v₁ r)
  have hab0 : N.a₀ ⬝ᵥ N.b₀ = 0 := by
    have h00 := N.bideg_00 h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right hμ)).resolve_left hℓ
  have h10_mod : ∀ i : Fin 4,
      π ((N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i) =
        - π ((N.A₀ *ᵥ w₁) i) := by
    intro i
    have h10 := congrFun (N.bideg_10 h) i
    simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               Pi.zero_apply] at h10
    have hfact : N.μ₀ * N.ℓ₀ *
        ((N.A₀ *ᵥ w₁) i + N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ w₁) i +
          (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i) = 0 := by
      have hAw : (N.A₀ *ᵥ N.b₀) i = N.ℓ₀ * (N.A₀ *ᵥ w₁) i := by
        simp [hb₀, w₁, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      have hA1w : (N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i =
          N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ w₁) i := by
        simp [hb₀, w₁, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hAw, hA1w] at h10
      linear_combination h10
    have hsum0 : (N.A₀ *ᵥ w₁) i + N.ℓ₀ * (N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ w₁) i +
        (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i = 0 :=
      (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hμ hℓ)
    have hπ0 := congrArg π hsum0
    simp only [map_add, map_mul, hπ, zero_mul, add_zero, map_zero] at hπ0
    exact eq_neg_of_add_eq_zero_right hπ0
  let Btilde : Matrix (Fin 5) (Fin 4) (MvPolynomial (Fin 8) K) := fun r j =>
    N.B₀ r j + N.μ₀ * MvPolynomial.C (N.Bt4 r j - v₁ r * N.c₄ j)
  have hBtilde1 : ∀ r j, (Btilde r j).IsHomogeneous 1 := fun r j =>
    (hB0 r j).add (by simpa using hμ1.mul (MvPolynomial.isHomogeneous_C (Fin 8) (N.Bt4 r j - v₁ r * N.c₄ j)))
  have hmod : N.A₀.map π * Btilde.map π = (Perm4S2.TMat K).map π := by
    apply Matrix.ext; intro i j
    have h11 := congrArg π (N.bideg_11 h i j)
    have hπb : ∀ l, π (N.b₀ l) = 0 := fun l => by simp [hb₀, hπ]
    have hA4b : π ((N.A₄ j).map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) i ⬝ᵥ N.b₀) = 0 := by
      simp [dotProduct, map_sum, map_mul, hπb]
    have hA1b : π ((N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i) = 0 := by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul, hπb]
    simp only [hab0, zero_mul, add_zero, map_add, map_mul, hπ, hA4b, hA1b, h10_mod,
               zero_add] at h11
    rw [Matrix.map_apply, ← h11, Matrix.mul_apply]
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    simp only [Btilde, w₁, map_add, map_mul, map_sub]
    ring
  exact false_of_quotient_width5 h2 ℓ hℓne N.A₀ Btilde hA0 hBtilde1 hmod


/-- Lemma 4.1 (symmetric absorption case `a₀ = μ₀ • C z₂`) is impossible by Theorem C. -/
theorem lemma41_absorption_a0_impossible {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1)
    (hμ1 : N.μ₀.IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (z₂ : Fin 5 → K)
    (ha₀ : N.a₀ = N.μ₀ • (fun r => MvPolynomial.C (z₂ r))) : False := by
  let μ : LinearForm8 K := ofHomog1 N.μ₀
  have hμpoly : μ.toPoly = N.μ₀ := ofHomog1_toPoly hμ1
  have hμne : ¬ μ.isZero := ofHomog1_not_isZero hμ1 hμ
  let π := Ideal.Quotient.mk (Ideal.span ({μ.toPoly} : Set (MvPolynomial (Fin 8) K)))
  have hπ : π N.μ₀ = 0 := by
    rw [← hμpoly, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let w₂ : Fin 5 → MvPolynomial (Fin 8) K := fun r => MvPolynomial.C (z₂ r)
  have hab0 : N.a₀ ⬝ᵥ N.b₀ = 0 := by
    have h00 := N.bideg_00 h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right hμ)).resolve_left hℓ
  have h01_mod : ∀ j : Fin 4,
      π ((N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j) =
        - π ((w₂ ᵥ* N.B₀) j) := by
    intro j
    have h01 := congrFun (N.bideg_01 h) j
    simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               Pi.zero_apply] at h01
    have hfact : N.ℓ₀ * N.μ₀ *
        ((w₂ ᵥ* N.B₀) j + N.μ₀ * (w₂ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j +
          (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j) = 0 := by
      have hwB : (N.a₀ ᵥ* N.B₀) j = N.μ₀ * (w₂ ᵥ* N.B₀) j := by
        simp [ha₀, w₂, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      have hwB4 : (N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j =
          N.μ₀ * (w₂ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j := by
        simp [ha₀, w₂, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hwB, hwB4] at h01
      linear_combination h01
    have hsum0 : (w₂ ᵥ* N.B₀) j + N.μ₀ * (w₂ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j +
        (N.b₀ ᵥ* N.At4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j = 0 :=
      (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hℓ hμ)
    have hπ0 := congrArg π hsum0
    simp only [map_add, map_mul, hπ, zero_mul, add_zero, map_zero] at hπ0
    exact eq_neg_of_add_eq_zero_right hπ0
  let Atilde : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 8) K) := fun i r =>
    N.A₀ i r + N.ℓ₀ * MvPolynomial.C (N.At1 i r - N.c₁ i * z₂ r)
  have hAtilde1 : ∀ i r, (Atilde i r).IsHomogeneous 1 := fun i r =>
    (hA0 i r).add (by simpa using hℓ1.mul (MvPolynomial.isHomogeneous_C (Fin 8) (N.At1 i r - N.c₁ i * z₂ r)))
  have hmod : Atilde.map π * N.B₀.map π = (Perm4S2.TMat K).map π := by
    apply Matrix.ext; intro i j
    have h11 := congrArg π (N.bideg_11 h i j)
    have hπa : ∀ l, π (N.a₀ l) = 0 := fun l => by simp [ha₀, hπ]
    have haB1 : π (N.a₀ ⬝ᵥ ((N.B₁ i).map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) · j)) = 0 := by
      simp [dotProduct, map_sum, map_mul, hπa]
    have haB4 : π ((N.a₀ ᵥ* N.Bt4.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K)) j) = 0 := by
      simp [Matrix.vecMul, dotProduct, map_sum, map_mul, hπa]
    simp only [hab0, zero_mul, add_zero, map_add, map_mul, hπ, haB1, haB4, h01_mod,
               zero_add] at h11
    rw [Matrix.map_apply, ← h11, Matrix.mul_apply]
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_five]
    simp only [Atilde, w₂, map_add, map_mul, map_sub]
    ring
  exact false_of_quotient_width5 h2 μ hμne Atilde N.B₀ hAtilde1 hB0 hmod

end Perm4.Bridge32ToThmC







