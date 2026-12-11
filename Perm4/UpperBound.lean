import Mathlib
import Perm4.OuterNormalization

open Matrix BigOperators

namespace Perm4

noncomputable section

variable (K : Type*) [CommRing K]

/-- Linear form for entry `(r, c)` in `MvPolynomial (Fin 16) K`. -/
private def Xrc (r c : Fin 4) : MvPolynomial (Fin 16) K :=
  MvPolynomial.X ⟨4 * r.val + c.val, by omega⟩

/-- Width-6 ABP for `perm₄` via subset-DP (`4 -> 6 -> 4` layers padded to `Fin 6`). -/
def abp6_u : Fin 6 → MvPolynomial (Fin 16) K
  | 0 => Xrc K 0 0
  | 1 => Xrc K 0 1
  | 2 => Xrc K 0 2
  | 3 => Xrc K 0 3
  | 4 => 0
  | 5 => 0

private def m1Entry (i j : Fin 6) : MvPolynomial (Fin 16) K :=
  if i = 0 ∧ j = 0 then Xrc K 1 1
  else if i = 0 ∧ j = 1 then Xrc K 1 2
  else if i = 0 ∧ j = 2 then Xrc K 1 3
  else if i = 1 ∧ j = 0 then Xrc K 1 0
  else if i = 1 ∧ j = 3 then Xrc K 1 2
  else if i = 1 ∧ j = 4 then Xrc K 1 3
  else if i = 2 ∧ j = 1 then Xrc K 1 0
  else if i = 2 ∧ j = 3 then Xrc K 1 1
  else if i = 2 ∧ j = 5 then Xrc K 1 3
  else if i = 3 ∧ j = 2 then Xrc K 1 0
  else if i = 3 ∧ j = 4 then Xrc K 1 1
  else if i = 3 ∧ j = 5 then Xrc K 1 2
  else 0

def abp6_M1 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 16) K) :=
  Matrix.of (m1Entry K)

private def m2Entry (j k : Fin 6) : MvPolynomial (Fin 16) K :=
  if j = 0 ∧ k = 2 then Xrc K 2 3
  else if j = 0 ∧ k = 3 then Xrc K 2 2
  else if j = 1 ∧ k = 1 then Xrc K 2 3
  else if j = 1 ∧ k = 3 then Xrc K 2 1
  else if j = 2 ∧ k = 1 then Xrc K 2 2
  else if j = 2 ∧ k = 2 then Xrc K 2 1
  else if j = 3 ∧ k = 0 then Xrc K 2 3
  else if j = 3 ∧ k = 3 then Xrc K 2 0
  else if j = 4 ∧ k = 0 then Xrc K 2 2
  else if j = 4 ∧ k = 2 then Xrc K 2 0
  else if j = 5 ∧ k = 0 then Xrc K 2 1
  else if j = 5 ∧ k = 1 then Xrc K 2 0
  else 0

def abp6_M2 : Matrix (Fin 6) (Fin 6) (MvPolynomial (Fin 16) K) :=
  Matrix.of (m2Entry K)

def abp6_v : Fin 6 → MvPolynomial (Fin 16) K
  | 0 => Xrc K 3 0
  | 1 => Xrc K 3 1
  | 2 => Xrc K 3 2
  | 3 => Xrc K 3 3
  | 4 => 0
  | 5 => 0

private def pairIdx (a b : Fin 4) : Fin 6 :=
  let lo := min a b
  let hi := max a b
  if lo = 0 then
    if hi = 1 then 0 else if hi = 2 then 1 else 2
  else if lo = 1 then
    if hi = 2 then 3 else 4
  else 5

private def pairLeft : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2

private def pairRight : Fin 6 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3

private def permTrip (σ : Equiv.Perm (Fin 4)) : Fin 6 × Fin 6 × Fin 6 :=
  (⟨(σ 0).val, by omega⟩, pairIdx (σ 0) (σ 1), ⟨(σ 3).val, by omega⟩)

private def isValidTrip (t : Fin 6 × Fin 6 × Fin 6) : Prop :=
  t.1.val < 4 ∧ t.2.2.val < 4 ∧
    (t.1.val = (pairLeft t.2.1).val ∨ t.1.val = (pairRight t.2.1).val) ∧
    t.2.2.val ≠ (pairLeft t.2.1).val ∧ t.2.2.val ≠ (pairRight t.2.1).val

private lemma pairIdx_spec : ∀ a b : Fin 4, a ≠ b →
    (pairLeft (pairIdx a b) = a ∧ pairRight (pairIdx a b) = b) ∨
    (pairLeft (pairIdx a b) = b ∧ pairRight (pairIdx a b) = a) := by
  decide

private lemma pairIdx_unique : ∀ (a b : Fin 4) (j : Fin 6), a ≠ b →
    ((pairLeft j = a ∧ pairRight j = b) ∨ (pairLeft j = b ∧ pairRight j = a)) →
    pairIdx a b = j := by
  decide

private lemma m1Entry_eq_Xrc (a b : Fin 4) (hab : a ≠ b) :
    m1Entry K ⟨a.val, by omega⟩ (pairIdx a b) = Xrc K 1 b := by
  revert a b hab
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [m1Entry, pairIdx]

private lemma m2Entry_eq_Xrc (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    m2Entry K (pairIdx a b) ⟨d.val, by omega⟩ = Xrc K 2 c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
    | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
    | simp [m2Entry, pairIdx]

private lemma m1Entry_eq_zero_of_not_pair (i j : Fin 6)
    (h : i.val ≠ (pairLeft j).val ∧ i.val ≠ (pairRight j).val) :
    m1Entry K i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [pairLeft, pairRight] at h <;> simp [m1Entry]

private lemma m2Entry_eq_zero_of_mem_pair (j k : Fin 6)
    (h : k.val = (pairLeft j).val ∨ k.val = (pairRight j).val) :
    m2Entry K j k = 0 := by
  fin_cases j <;> fin_cases k <;> simp [pairLeft, pairRight] at h <;> simp [m2Entry]

private lemma exists_fourth_fin4 (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ c ≠ d := by
  revert a b d hab had hbd; decide

/-- **Upper Bound (`w(perm₄) ≤ 6`)**: The explicit width-6 ABP computes `perm₄` over any commutative ring `K`. -/
theorem width6_abp_computes_perm4 :
    (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      abp6_u K i * abp6_M1 K i j * abp6_M2 K j k * abp6_v K k) =
    OuterNorm.permN (OuterNorm.varMat16 K) := by
  classical
  let term : Fin 6 × Fin 6 × Fin 6 → MvPolynomial (Fin 16) K := fun t =>
    abp6_u K t.1 * abp6_M1 K t.1 t.2.1 * abp6_M2 K t.2.1 t.2.2 * abp6_v K t.2.2
  have hL : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      abp6_u K i * abp6_M1 K i j * abp6_M2 K j k * abp6_v K k) =
      ∑ t : Fin 6 × Fin 6 × Fin 6, term t := by
    simp only [term, Fintype.sum_prod_type]
  have hzero : ∀ t : Fin 6 × Fin 6 × Fin 6, ¬ isValidTrip t → term t = 0 := by
    rintro ⟨i, j, k⟩ hnv
    simp only [isValidTrip, not_and_or, not_or, not_ne_iff] at hnv
    rcases hnv with hi | hk | ⟨hL', hR'⟩ | hkL | hkR
    · have hu : abp6_u K i = 0 := by fin_cases i <;> first | exact absurd (by decide) hi | rfl
      simp [term, hu]
    · have hv : abp6_v K k = 0 := by fin_cases k <;> first | exact absurd (by decide) hk | rfl
      simp [term, hv]
    · have hm1 : abp6_M1 K i j = 0 := by
        simp [abp6_M1, m1Entry_eq_zero_of_not_pair K i j ⟨hL', hR'⟩]
      simp [term, hm1]
    · have hm2 : abp6_M2 K j k = 0 := by
        simp [abp6_M2, m2Entry_eq_zero_of_mem_pair K j k (Or.inl hkL)]
      simp [term, hm2]
    · have hm2 : abp6_M2 K j k = 0 := by
        simp [abp6_M2, m2Entry_eq_zero_of_mem_pair K j k (Or.inr hkR)]
      simp [term, hm2]
  rw [hL, ← Finset.sum_filter_of_ne (p := isValidTrip) (fun t _ ht => by by_contra h; exact ht (hzero t h))]
  unfold OuterNorm.permN
  symm
  refine Finset.sum_bij (fun σ _ => permTrip σ) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
    have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
    have hp := pairIdx_spec (σ 0) (σ 1) h01
    refine ⟨(σ 0).isLt, (σ 3).isLt, ?_, ?_, ?_⟩
    · rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; simp [permTrip, h1]
      · right; simp [permTrip, h2]
    · rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp [permTrip, h1, Fin.val_ne_of_ne h30]
      · simp [permTrip, h1, Fin.val_ne_of_ne h31]
    · rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
      · simp [permTrip, h2, Fin.val_ne_of_ne h31]
      · simp [permTrip, h2, Fin.val_ne_of_ne h30]
  · intro σ₁ _ σ₂ _ heq
    simp only [permTrip, Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨h0v, hj, h3v⟩
    have h0 : σ₁ 0 = σ₂ 0 := Fin.ext h0v
    have h3 : σ₁ 3 = σ₂ 3 := Fin.ext h3v
    have h01₁ : σ₁ 0 ≠ σ₁ 1 := σ₁.injective.ne (by decide)
    have h01₂ : σ₂ 0 ≠ σ₂ 1 := σ₂.injective.ne (by decide)
    have hp₁ := pairIdx_spec (σ₁ 0) (σ₁ 1) h01₁
    have hp₂ := pairIdx_spec (σ₂ 0) (σ₂ 1) h01₂
    rw [← hj] at hp₂
    have h1 : σ₁ 1 = σ₂ 1 := by
      rcases hp₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact b1.symm.trans b2
      · exact absurd (h0.trans (b2.symm.trans b1)) h01₁
      · exact absurd (h0.trans (a2.symm.trans a1)) h01₁
      · exact a1.symm.trans a2
    have h2 : σ₁ 2 = σ₂ 2 := by
      have hne0 : σ₂.symm (σ₁ 2) ≠ 0 := fun h =>
        σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 0) (by simpa [← h0] using congrArg σ₂ h)
      have hne1 : σ₂.symm (σ₁ 2) ≠ 1 := fun h =>
        σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 1) (by simpa [← h1] using congrArg σ₂ h)
      have hne3 : σ₂.symm (σ₁ 2) ≠ 3 := fun h =>
        σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 3) (by simpa [← h3] using congrArg σ₂ h)
      have h2eq : σ₂.symm (σ₁ 2) = 2 := by
        match h : σ₂.symm (σ₁ 2) with
        | 0 => exact absurd h hne0
        | 1 => exact absurd h hne1
        | 2 => rfl
        | 3 => exact absurd h hne3
      simpa using congrArg σ₂ h2eq
    apply Equiv.ext; intro x; fin_cases x <;> assumption
  · rintro ⟨i, j, k⟩ ht
    rw [Finset.mem_filter] at ht
    rcases ht.2 with ⟨hi, hk, hiLR, hkL, hkR⟩
    let a : Fin 4 := ⟨i.val, hi⟩
    let d : Fin 4 := ⟨k.val, hk⟩
    have hLR : pairLeft j ≠ pairRight j := by fin_cases j <;> decide
    let b : Fin 4 := if a = pairLeft j then pairRight j else pairLeft j
    have haLR : a = pairLeft j ∨ a = pairRight j := by
      rcases hiLR with h | h <;> [left; right] <;> exact Fin.ext h
    have hab : a ≠ b := by rcases haLR with ha | ha <;> simp [b, ha, hLR, hLR.symm]
    have hdL : d ≠ pairLeft j := fun h => hkL (congrArg Fin.val h)
    have hdR : d ≠ pairRight j := fun h => hkR (congrArg Fin.val h)
    have had : a ≠ d := by rcases haLR with ha | ha <;> rw [ha] <;> [exact hdL.symm; exact hdR.symm]
    have hbd : b ≠ d := by rcases haLR with ha | ha <;> simp [b, ha, hLR.symm, hdL.symm, hdR.symm]
    rcases exists_fourth_fin4 a b d hab had hbd with ⟨c, hca, hcb, hcd⟩
    let f : Fin 4 → Fin 4 := ![a, b, c, d]
    have hfinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy <;>
        first | rfl | exact absurd hxy hab | exact absurd hxy hab.symm
              | exact absurd hxy hca | exact absurd hxy hca.symm
              | exact absurd hxy had | exact absurd hxy had.symm
              | exact absurd hxy hcb | exact absurd hxy hcb.symm
              | exact absurd hxy hbd | exact absurd hxy hbd.symm
              | exact absurd hxy hcd | exact absurd hxy hcd.symm
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, Finset.mem_univ σ, ?_⟩
    have hj_eq : pairIdx a b = j := by
      apply pairIdx_unique a b j hab
      rcases haLR with ha | ha
      · left; exact ⟨ha.symm, by simp [b, ha]⟩
      · right; exact ⟨by simp [b, ha, hLR.symm], ha.symm⟩
    simp only [permTrip, Prod.mk.injEq]
    refine ⟨Fin.ext rfl, ?_, Fin.ext rfl⟩
    change pairIdx a b = j
    exact hj_eq
  · intro σ _
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
    have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    have hu_all : ∀ a : Fin 4, abp6_u K ⟨a.val, by omega⟩ = Xrc K 0 a := fun a => by fin_cases a <;> rfl
    have hv_all : ∀ d : Fin 4, abp6_v K ⟨d.val, by omega⟩ = Xrc K 3 d := fun d => by fin_cases d <;> rfl
    have hu := hu_all (σ 0)
    have hv := hv_all (σ 3)
    have hm1 : abp6_M1 K ⟨(σ 0).val, by omega⟩ (pairIdx (σ 0) (σ 1)) = Xrc K 1 (σ 1) :=
      m1Entry_eq_Xrc K (σ 0) (σ 1) h01
    have hm2 : abp6_M2 K (pairIdx (σ 0) (σ 1)) ⟨(σ 3).val, by omega⟩ = Xrc K 2 (σ 2) :=
      m2Entry_eq_Xrc K (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23
    rw [Fin.prod_univ_four]
    simp only [term, permTrip, hu, hv, hm1, hm2, Xrc, OuterNorm.varMat16]

end

end Perm4
