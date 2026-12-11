-- import Mathlib
import Perm4.ModelAgreement
import Perm4.NonOrthogonal
import Perm4.BidegreeAndAbsorption
import Perm4.OuterNormalization
import Perm4.S1.Core
import Perm4.S1.SwapAndSymmetry
import Perm4.S1.TheoremA
import Perm4.S1.PartA_Case1_V4
import Perm4.S1.TheoremC
import Perm4.S2.Identities
import Perm4.S2.Irreducibility
import Perm4.S2.Prop43_F8Zero
import Perm4.S2.Gap2_Vk
import Perm4.S2.Prop44_Part1_and_Ranks
import Perm4.S2.Prop44_Rk1Closure
import Perm4.S2.Prop44_Part2
import Perm4.S3.KerSpan
import Perm4.S3.QIrred
import Perm4.S3.R4
import Perm4.S3.Case33
import Perm4.S3.Case33I
import Perm4.S3.Prop4_5

open scoped BigOperators
open Perm4.ModelAgreement

noncomputable section

abbrev Perm4Poly := MvPolynomial (Fin 16) ℂ
abbrev Perm4Coefficients := Fin 16 → ℂ

def perm4 {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M i (σ i)

def genericMatrix4 : Matrix (Fin 4) (Fin 4) Perm4Poly := fun i j =>
  MvPolynomial.X ⟨4 * i.val + j.val, by omega⟩

def genericPerm4 : Perm4Poly := perm4 genericMatrix4

def linearPolynomial (c : Perm4Coefficients) : Perm4Poly :=
  ∑ i : Fin 16, MvPolynomial.C (c i) * MvPolynomial.X i

def abp4Value {w : ℕ}
    (u v : Fin w → Perm4Coefficients)
    (A B : Matrix (Fin w) (Fin w) Perm4Coefficients) : Perm4Poly :=
  ∑ i : Fin w, ∑ j : Fin w, ∑ k : Fin w,
    linearPolynomial (u i) * linearPolynomial (A i j) *
      linearPolynomial (B j k) * linearPolynomial (v k)

def HasHomogeneousABP4 (w : ℕ) (f : Perm4Poly) : Prop :=
  ∃ u v : Fin w → Perm4Coefficients,
    ∃ A B : Matrix (Fin w) (Fin w) Perm4Coefficients,
      abp4Value u v A B = f

def perm4EntryIndex (r c : Fin 4) : Fin 16 :=
  ⟨4 * r.val + c.val, by omega⟩

def perm4UnitCoefficient (n : Fin 16) : Perm4Coefficients := fun i =>
  if i = n then 1 else 0

def perm4ZeroCoefficient : Perm4Coefficients := fun _ => 0

theorem linearPolynomial_unit (n : Fin 16) :
    linearPolynomial (perm4UnitCoefficient n) = MvPolynomial.X n := by
  classical
  unfold linearPolynomial
  calc
    (∑ i : Fin 16,
      MvPolynomial.C (perm4UnitCoefficient n i) * MvPolynomial.X i) =
        MvPolynomial.C (perm4UnitCoefficient n n) * MvPolynomial.X n := by
      apply Finset.sum_eq_single n
      · intro i hi hne
        simp [perm4UnitCoefficient, hne]
      · simp
    _ = MvPolynomial.X n := by simp [perm4UnitCoefficient]

theorem linearPolynomial_zero :
    linearPolynomial perm4ZeroCoefficient = 0 := by
  simp [linearPolynomial, perm4ZeroCoefficient]

theorem linearPolynomial_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (c : ι → Perm4Coefficients) :
    linearPolynomial (∑ j ∈ s, c j) = ∑ j ∈ s, linearPolynomial (c j) := by
  classical
  simp only [linearPolynomial, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

def nisanPairLeft (p : Fin 6) : Fin 4 :=
  if p.val < 3 then ⟨0, by omega⟩
  else if p.val < 5 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

def nisanPairRight (p : Fin 6) : Fin 4 :=
  if p.val = 0 then ⟨1, by omega⟩
  else if p.val = 1 then ⟨2, by omega⟩
  else if p.val = 3 then ⟨2, by omega⟩
  else ⟨3, by omega⟩

theorem nisanPairLeft_lt_right (p : Fin 6) :
    nisanPairLeft p < nisanPairRight p := by
  fin_cases p <;> norm_num [nisanPairLeft, nisanPairRight]

def nisanSource (i : Fin 6) : Perm4Coefficients :=
  if h : i.val < 4 then
    perm4UnitCoefficient (perm4EntryIndex ⟨0, by omega⟩ ⟨i.val, h⟩)
  else perm4ZeroCoefficient

def nisanMiddle1 (i j : Fin 6) : Perm4Coefficients :=
  if h : i.val < 4 then
    let c : Fin 4 := ⟨i.val, h⟩
    if c = nisanPairLeft j then
      perm4UnitCoefficient (perm4EntryIndex ⟨1, by omega⟩ (nisanPairRight j))
    else if c = nisanPairRight j then
      perm4UnitCoefficient (perm4EntryIndex ⟨1, by omega⟩ (nisanPairLeft j))
    else perm4ZeroCoefficient
  else perm4ZeroCoefficient

def nisanMiddle2 (j k : Fin 6) : Perm4Coefficients :=
  if h : k.val < 4 then
    let omitted : Fin 4 := ⟨k.val, h⟩
    if nisanPairLeft j ≠ omitted ∧ nisanPairRight j ≠ omitted then
      ∑ c : Fin 4,
        if c ≠ omitted ∧ c ≠ nisanPairLeft j ∧ c ≠ nisanPairRight j then
          perm4UnitCoefficient (perm4EntryIndex ⟨2, by omega⟩ c)
        else perm4ZeroCoefficient
    else perm4ZeroCoefficient
  else perm4ZeroCoefficient

def nisanSink (k : Fin 6) : Perm4Coefficients :=
  if h : k.val < 4 then
    perm4UnitCoefficient (perm4EntryIndex ⟨3, by omega⟩ ⟨k.val, h⟩)
  else perm4ZeroCoefficient

def nisanWidthSixA : Matrix (Fin 6) (Fin 6) Perm4Coefficients :=
  fun i j => nisanMiddle1 i j

def nisanWidthSixB : Matrix (Fin 6) (Fin 6) Perm4Coefficients :=
  fun j k => nisanMiddle2 j k

def nisanWidthSixValue : Perm4Poly :=
  abp4Value nisanSource nisanSink nisanWidthSixA nisanWidthSixB

private def nisanPairIndex (a b : Fin 4) : Fin 6 :=
  let lo := min a b
  let hi := max a b
  if lo = 0 then
    if hi = 1 then 0 else if hi = 2 then 1 else 2
  else if lo = 1 then
    if hi = 2 then 3 else 4
  else 5

private lemma nisanPair_of_ne : ∀ a b : Fin 4, a ≠ b →
    (nisanPairLeft (nisanPairIndex a b) = a ∧ nisanPairRight (nisanPairIndex a b) = b) ∨
    (nisanPairLeft (nisanPairIndex a b) = b ∧ nisanPairRight (nisanPairIndex a b) = a) := by
  decide

private lemma nisanPairIndex_eq_of_pair : ∀ (a b : Fin 4) (p : Fin 6), a ≠ b →
    ((nisanPairLeft p = a ∧ nisanPairRight p = b) ∨
     (nisanPairLeft p = b ∧ nisanPairRight p = a)) →
    nisanPairIndex a b = p := by
  decide

private def permToTriple (σ : Equiv.Perm (Fin 4)) : Fin 6 × Fin 6 × Fin 6 :=
  (⟨(σ 0).val, by omega⟩, nisanPairIndex (σ 0) (σ 1), ⟨(σ 3).val, by omega⟩)

private def nisanValid (t : Fin 6 × Fin 6 × Fin 6) : Prop :=
  t.1.val < 4 ∧ t.2.2.val < 4 ∧
    (t.1.val = (nisanPairLeft t.2.1).val ∨ t.1.val = (nisanPairRight t.2.1).val) ∧
    t.2.2.val ≠ (nisanPairLeft t.2.1).val ∧ t.2.2.val ≠ (nisanPairRight t.2.1).val

private lemma fin4_fourth (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ c ≠ d := by
  revert a b d hab had hbd
  decide

theorem nisanWidthSixValue_eq_genericPerm4 :
    nisanWidthSixValue = genericPerm4 := by
  classical
  let term : Fin 6 × Fin 6 × Fin 6 → Perm4Poly := fun t =>
    linearPolynomial (nisanSource t.1) * linearPolynomial (nisanMiddle1 t.1 t.2.1) *
      linearPolynomial (nisanMiddle2 t.2.1 t.2.2) * linearPolynomial (nisanSink t.2.2)
  have hL : nisanWidthSixValue = ∑ t : Fin 6 × Fin 6 × Fin 6, term t := by
    simp only [nisanWidthSixValue, abp4Value, nisanWidthSixA, nisanWidthSixB, term,
      Fintype.sum_prod_type]
  have hzero : ∀ t : Fin 6 × Fin 6 × Fin 6, ¬ nisanValid t → term t = 0 := by
    rintro ⟨i, j, k⟩ hnv
    simp only [nisanValid, not_and_or, not_or, not_ne_iff] at hnv
    rcases hnv with hi | hk | ⟨hL', hR'⟩ | hkL | hkR
    · have hs : nisanSource i = perm4ZeroCoefficient := by
        simp [nisanSource, hi]
      simp [term, hs, linearPolynomial_zero]
    · have hs : nisanSink k = perm4ZeroCoefficient := by
        simp [nisanSink, hk]
      simp [term, hs, linearPolynomial_zero]
    · have hm : nisanMiddle1 i j = perm4ZeroCoefficient := by
        dsimp only [nisanMiddle1]
        split_ifs with h1 h2 h3
        · exact absurd (congr_arg Fin.val h2) hL'
        · exact absurd (congr_arg Fin.val h3) hR'
        · rfl
        · rfl
      simp [term, hm, linearPolynomial_zero]
    · have hm : nisanMiddle2 j k = perm4ZeroCoefficient := by
        dsimp only [nisanMiddle2]
        split_ifs with h1 h2
        · exact absurd (Fin.ext hkL.symm) h2.1
        · rfl
        · rfl
      simp [term, hm, linearPolynomial_zero]
    · have hm : nisanMiddle2 j k = perm4ZeroCoefficient := by
        dsimp only [nisanMiddle2]
        split_ifs with h1 h2
        · exact absurd (Fin.ext hkR.symm) h2.2
        · rfl
        · rfl
      simp [term, hm, linearPolynomial_zero]
  rw [hL, ← Finset.sum_filter_of_ne (p := nisanValid) (fun t _ ht => by by_contra h; exact ht (hzero t h))]
  unfold genericPerm4 perm4
  symm
  refine Finset.sum_bij (fun σ _ => permToTriple σ) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
    have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
    have hp := nisanPair_of_ne (σ 0) (σ 1) h01
    refine ⟨(σ 0).isLt, (σ 3).isLt, ?_, ?_, ?_⟩
    · rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; simp [permToTriple, h1]
      · right; simp [permToTriple, h2]
    · rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp [permToTriple, h1, Fin.val_ne_of_ne h30]
      · simp [permToTriple, h1, Fin.val_ne_of_ne h31]
    · rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
      · simp [permToTriple, h2, Fin.val_ne_of_ne h31]
      · simp [permToTriple, h2, Fin.val_ne_of_ne h30]
  · intro σ₁ _ σ₂ _ heq
    simp only [permToTriple, Prod.mk.injEq, Fin.mk.injEq] at heq
    rcases heq with ⟨h0v, hj, h3v⟩
    have h0 : σ₁ 0 = σ₂ 0 := Fin.ext h0v
    have h3 : σ₁ 3 = σ₂ 3 := Fin.ext h3v
    have h01₁ : σ₁ 0 ≠ σ₁ 1 := σ₁.injective.ne (by decide)
    have h01₂ : σ₂ 0 ≠ σ₂ 1 := σ₂.injective.ne (by decide)
    have hp₁ := nisanPair_of_ne (σ₁ 0) (σ₁ 1) h01₁
    have hp₂ := nisanPair_of_ne (σ₂ 0) (σ₂ 1) h01₂
    rw [← hj] at hp₂
    have h1 : σ₁ 1 = σ₂ 1 := by
      rcases hp₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hp₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact b1.symm.trans b2
      · exact absurd (h0.trans (b2.symm.trans b1)) h01₁
      · exact absurd (h0.trans (a2.symm.trans a1)) h01₁
      · exact a1.symm.trans a2
    have h2 : σ₁ 2 = σ₂ 2 := by
      have hne0 : σ₂.symm (σ₁ 2) ≠ 0 := by
        intro h; have := congr_arg σ₂ h; simp only [Equiv.apply_symm_apply, ← h0] at this
        exact σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 0) this
      have hne1 : σ₂.symm (σ₁ 2) ≠ 1 := by
        intro h; have := congr_arg σ₂ h; simp only [Equiv.apply_symm_apply, ← h1] at this
        exact σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 1) this
      have hne3 : σ₂.symm (σ₁ 2) ≠ 3 := by
        intro h; have := congr_arg σ₂ h; simp only [Equiv.apply_symm_apply, ← h3] at this
        exact σ₁.injective.ne (by decide : (2 : Fin 4) ≠ 3) this
      have h2eq : σ₂.symm (σ₁ 2) = 2 := by
        match h : σ₂.symm (σ₁ 2) with
        | 0 => exact absurd h hne0
        | 1 => exact absurd h hne1
        | 2 => rfl
        | 3 => exact absurd h hne3
      have := congr_arg σ₂ h2eq
      simpa using this
    apply Equiv.ext
    intro x
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro ⟨i, j, k⟩ ht
    rw [Finset.mem_filter] at ht
    rcases ht.2 with ⟨hi, hk, hiLR, hkL, hkR⟩
    let a : Fin 4 := ⟨i.val, hi⟩
    let d : Fin 4 := ⟨k.val, hk⟩
    have hLR : nisanPairLeft j ≠ nisanPairRight j := ne_of_lt (nisanPairLeft_lt_right j)
    let b : Fin 4 := if a = nisanPairLeft j then nisanPairRight j else nisanPairLeft j
    have haLR : a = nisanPairLeft j ∨ a = nisanPairRight j := by
      rcases hiLR with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    have hab : a ≠ b := by
      dsimp only [b]
      rcases haLR with ha | ha
      · simp [ha, hLR]
      · simp [ha, hLR.symm]
    have hdL : d ≠ nisanPairLeft j := fun h => hkL (congr_arg Fin.val h)
    have hdR : d ≠ nisanPairRight j := fun h => hkR (congr_arg Fin.val h)
    have had : a ≠ d := by
      rcases haLR with ha | ha <;> rw [ha]
      · exact hdL.symm
      · exact hdR.symm
    have hbd : b ≠ d := by
      dsimp only [b]
      split_ifs
      · exact hdR.symm
      · exact hdL.symm
    obtain ⟨c, hca, hcb, hcd⟩ := fin4_fourth a b d hab had hbd
    let f : Fin 4 → Fin 4 := ![a, b, c, d]
    have hfinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp [f] at hxy <;>
        first | rfl | exact absurd hxy hab | exact absurd hxy hab.symm
              | exact absurd hxy had | exact absurd hxy had.symm
              | exact absurd hxy hbd | exact absurd hxy hbd.symm
              | exact absurd hxy hca | exact absurd hxy hca.symm
              | exact absurd hxy hcb | exact absurd hxy hcb.symm
              | exact absurd hxy hcd | exact absurd hxy hcd.symm
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    have hσ0 : σ 0 = a := rfl
    have hσ1 : σ 1 = b := rfl
    have hσ3 : σ 3 = d := rfl
    simp only [permToTriple, hσ0, hσ1, hσ3, Prod.mk.injEq]
    refine ⟨Fin.ext rfl, ?_, Fin.ext rfl⟩
    apply nisanPairIndex_eq_of_pair a b j hab
    dsimp only [b]
    rcases haLR with ha | ha
    · left; simp [ha]
    · right; simp [ha, hLR.symm]
  · intro σ _
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
    have h31 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
    have h20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
    have h21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
    have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
    have hp := nisanPair_of_ne (σ 0) (σ 1) h01
    have hsrc : nisanSource (permToTriple σ).1 = perm4UnitCoefficient (perm4EntryIndex 0 (σ 0)) := by
      simp [permToTriple, nisanSource, (σ 0).isLt]
    have hsnk : nisanSink (permToTriple σ).2.2 = perm4UnitCoefficient (perm4EntryIndex 3 (σ 3)) := by
      simp [permToTriple, nisanSink, (σ 3).isLt]
    have hm1 : nisanMiddle1 (permToTriple σ).1 (permToTriple σ).2.1 =
        perm4UnitCoefficient (perm4EntryIndex 1 (σ 1)) := by
      dsimp only [nisanMiddle1, permToTriple]
      simp only [(σ 0).isLt, ↓reduceDIte, Fin.eta]
      rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · simp [hL, hR]
      · simp [hL, hR, h01]
    have hm2 : nisanMiddle2 (permToTriple σ).2.1 (permToTriple σ).2.2 =
        perm4UnitCoefficient (perm4EntryIndex 2 (σ 2)) := by
      dsimp only [nisanMiddle2, permToTriple]
      simp only [(σ 3).isLt, ↓reduceDIte, Fin.eta]
      have hcond : nisanPairLeft (nisanPairIndex (σ 0) (σ 1)) ≠ σ 3 ∧
          nisanPairRight (nisanPairIndex (σ 0) (σ 1)) ≠ σ 3 := by
        rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [hL, hR]
        · exact ⟨h30.symm, h31.symm⟩
        · exact ⟨h31.symm, h30.symm⟩
      split_ifs with h
      swap
      · exact absurd hcond h
      rw [Finset.sum_eq_single (σ 2)]
      · have h2cond : σ 2 ≠ σ 3 ∧
            σ 2 ≠ nisanPairLeft (nisanPairIndex (σ 0) (σ 1)) ∧
            σ 2 ≠ nisanPairRight (nisanPairIndex (σ 0) (σ 1)) := by
          rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> rw [hL, hR]
          · exact ⟨h23, h20, h21⟩
          · exact ⟨h23, h21, h20⟩
        simp [h2cond]
      · intro c _ hc
        have hnot : ¬ (c ≠ σ 3 ∧
            c ≠ nisanPairLeft (nisanPairIndex (σ 0) (σ 1)) ∧
            c ≠ nisanPairRight (nisanPairIndex (σ 0) (σ 1))) := by
          rintro ⟨hc3, hcL, hcR⟩
          have hc0 : c ≠ σ 0 := by rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> [exact hL ▸ hcL; exact hR ▸ hcR]
          have hc1 : c ≠ σ 1 := by rcases hp with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> [exact hR ▸ hcR; exact hL ▸ hcL]
          have hinv : σ.symm c = 2 := by
            match h : σ.symm c with
            | 0 => exact absurd (by simpa using congr_arg σ h) hc0
            | 1 => exact absurd (by simpa using congr_arg σ h) hc1
            | 2 => rfl
            | 3 => exact absurd (by simpa using congr_arg σ h) hc3
          exact hc (by simpa using congr_arg σ hinv)
        simp [hnot]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [term, hsrc, hsnk, hm1, hm2, linearPolynomial_unit, Fin.prod_univ_four,
      genericMatrix4, perm4EntryIndex]

theorem hasHomogeneousABP4_width6 : HasHomogeneousABP4 6 genericPerm4 := by
  refine ⟨nisanSource, nisanSink, nisanWidthSixA, nisanWidthSixB, ?_⟩
  exact nisanWidthSixValue_eq_genericPerm4

def ExactWidthSixTarget : Prop :=
  HasHomogeneousABP4 6 genericPerm4 ∧
    ∀ w : ℕ, w ≤ 5 → ¬ HasHomogeneousABP4 w genericPerm4

theorem coefficients_vanish_of_skew_pairing
    {K : Type*} [Field K] {γ α β : K}
    (hγ : γ ≠ 0)
    (h₁ : γ * β = 0)
    (h₂ : -γ * α = 0) :
    α = 0 ∧ β = 0 := by
  constructor
  · have h : γ * α = 0 := by linear_combination -h₂
    exact (mul_eq_zero.mp h).resolve_left hγ
  · exact (mul_eq_zero.mp h₁).resolve_left hγ

def coordinatePairing {K : Type*} [CommSemiring K]
    (a b : Fin 5 → K) : K :=
  ∑ i : Fin 5, a i * b i

theorem skew_pairing_vectors_independent
    {K : Type*} [Field K]
    (z₁ z₂ v₁ v₂ : Fin 5 → K) (γ : K) (hγ : γ ≠ 0)
    (h₁₁ : coordinatePairing z₁ v₁ = 0)
    (h₁₂ : coordinatePairing z₁ v₂ = γ)
    (h₂₁ : coordinatePairing z₂ v₁ = -γ)
    (h₂₂ : coordinatePairing z₂ v₂ = 0) :
    ∀ α β : K, (∀ i, α * v₁ i + β * v₂ i = 0) → α = 0 ∧ β = 0 := by
  intro α β hrel
  have hsum₁ :
      ∑ i : Fin 5, z₁ i * (α * v₁ i + β * v₂ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hrel i]
    simp
  have hsum₂ :
      ∑ i : Fin 5, z₂ i * (α * v₁ i + β * v₂ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hrel i]
    simp
  have heq₁ : α * coordinatePairing z₁ v₁ + β * coordinatePairing z₁ v₂ = 0 := by
    calc
      α * coordinatePairing z₁ v₁ + β * coordinatePairing z₁ v₂ =
          ∑ i : Fin 5, z₁ i * (α * v₁ i + β * v₂ i) := by
            simp [coordinatePairing, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := hsum₁
  have heq₂ : α * coordinatePairing z₂ v₁ + β * coordinatePairing z₂ v₂ = 0 := by
    calc
      α * coordinatePairing z₂ v₁ + β * coordinatePairing z₂ v₂ =
          ∑ i : Fin 5, z₂ i * (α * v₁ i + β * v₂ i) := by
            simp [coordinatePairing, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := hsum₂
  have hβ : γ * β = 0 := by
    have h : β * γ = 0 := by simpa [h₁₁, h₁₂] using heq₁
    simpa [mul_comm] using h
  have hα : -γ * α = 0 := by
    have h : α * (-γ) = 0 := by simpa [h₂₁, h₂₂] using heq₂
    simpa [mul_comm] using h
  apply coefficients_vanish_of_skew_pairing hγ
  · exact hβ
  · exact hα

theorem s1_final_sign_clash
    {K : Type*} [Field K] (hTwo : (2 : K) ≠ 0)
    (q₁₁ q₁₂ γ₁ γ₂ : K)
    (hq : q₁₁ - q₁₂ = 1)
    (hγ₂ : γ₂ = q₁₁) (hγ₁ : γ₁ = q₁₂)
    (hlast : γ₂ - γ₁ = -1) : False := by
  have h : (1 : K) = -1 := by
    calc
      (1 : K) = q₁₁ - q₁₂ := hq.symm
      _ = γ₂ - γ₁ := by rw [hγ₂, hγ₁]
      _ = -1 := hlast
  have hzero : (2 : K) = 0 := by linear_combination h
  exact hTwo hzero

end
