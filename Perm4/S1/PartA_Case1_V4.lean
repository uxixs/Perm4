import Mathlib
import Perm4.S1.Core
import Perm4.S1.SwapAndSymmetry
import Perm4.S1.TheoremA

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PartA_Combinatorics

theorem exists_good_index_mixed (Sα Sβ : Finset (Fin 4))
    (hα : Sα.Nonempty) (hβ : Sβ.Nonempty) (h2 : 2 ≤ (Sα ∪ Sβ).card) :
    ∃ k : Fin 4,
      (Sα.erase k).Nonempty ∧
      (Sβ.erase k).Nonempty ∧
      2 ≤ ((Sα ∪ Sβ).erase k).card := by
  revert Sα Sβ hα hβ h2
  decide

end PartA_Combinatorics

section V4Koszul

noncomputable section

variable {K : Type*} [Field K]

def deg6 (a0 a1 a2 b0 b1 b2 : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 a0 + Finsupp.single 1 a1 + Finsupp.single 2 a2 +
  Finsupp.single 3 b0 + Finsupp.single 4 b1 + Finsupp.single 5 b2

def deg6_xy (a b : Fin 3) : Fin 6 →₀ ℕ :=
  Finsupp.single ⟨a.val, by omega⟩ 1 + Finsupp.single ⟨b.val + 3, by omega⟩ 1

def xdeg6 (d : Fin 6 →₀ ℕ) : ℕ := d 0 + d 1 + d 2
def ydeg6 (d : Fin 6 →₀ ℕ) : ℕ := d 3 + d 4 + d 5

lemma degree_eq_xdeg_add_ydeg (d : Fin 6 →₀ ℕ) :
    d.degree = xdeg6 d + ydeg6 d := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ d.support) (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
    Fin.sum_univ_six]
  unfold xdeg6 ydeg6
  omega

lemma deg6_sub_0 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 0 1 = deg6 (a0 - 1) a1 a2 b0 b1 b2 := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_sub_1 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 1 1 = deg6 a0 (a1 - 1) a2 b0 b1 b2 := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_sub_2 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 2 1 = deg6 a0 a1 (a2 - 1) b0 b1 b2 := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_sub_3 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 3 1 = deg6 a0 a1 a2 (b0 - 1) b1 b2 := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_sub_4 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 4 1 = deg6 a0 a1 a2 b0 (b1 - 1) b2 := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_sub_5 (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 - Finsupp.single 5 1 = deg6 a0 a1 a2 b0 b1 (b2 - 1) := by
  ext m; fin_cases m <;> simp [deg6]

lemma deg6_apply (a0 a1 a2 b0 b1 b2 : ℕ) :
    deg6 a0 a1 a2 b0 b1 b2 0 = a0 ∧ deg6 a0 a1 a2 b0 b1 b2 1 = a1 ∧
    deg6 a0 a1 a2 b0 b1 b2 2 = a2 ∧ deg6 a0 a1 a2 b0 b1 b2 3 = b0 ∧
    deg6 a0 a1 a2 b0 b1 b2 4 = b1 ∧ deg6 a0 a1 a2 b0 b1 b2 5 = b2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [deg6]

lemma deg6_xy_eq_deg6 (a b : Fin 3) :
    deg6_xy a b = deg6 (if a = 0 then 1 else 0) (if a = 1 then 1 else 0) (if a = 2 then 1 else 0)
                       (if b = 0 then 1 else 0) (if b = 1 then 1 else 0) (if b = 2 then 1 else 0) := by
  ext m; fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [deg6, deg6_xy]

def wV4 (K : Type*) [CommRing K] : Fin 3 → MvPolynomial (Fin 6) K :=
  ![X 1 * X 5 + X 2 * X 4,
    X 0 * X 5 + X 2 * X 3,
    X 0 * X 4 + X 1 * X 3]

lemma coeff_mul_XX_ne {a b : Fin 6} (hab : a ≠ b)
    (m : Fin 6 →₀ ℕ) (p : MvPolynomial (Fin 6) K) :
    (p * (X a * X b)).coeff m =
      if 0 < m a ∧ 0 < m b then p.coeff (m - Finsupp.single a 1 - Finsupp.single b 1) else 0 := by
  rw [← mul_assoc, MvPolynomial.coeff_mul_X']
  by_cases hb : b ∈ m.support
  · have hmb : 0 < m b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
    simp only [hb, ↓reduceIte, MvPolynomial.coeff_mul_X']
    have ha_iff : a ∈ (m - Finsupp.single b 1).support ↔ 0 < m a := by
      simp [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply, hab.symm,
        Nat.pos_iff_ne_zero]
    by_cases ha : 0 < m a
    · simp [ha, hmb, ha_iff.mpr ha, tsub_right_comm]
    · simp [ha, hmb, mt ha_iff.mp ha]
  · have hmb : ¬ 0 < m b := by
      simp [Finsupp.mem_support_iff] at hb; omega
    simp [hb, hmb]

lemma pureX_syz_zero_V4 (h2 : (2 : K) ≠ 0)
    (f : Fin 3 → MvPolynomial (Fin 6) K)
    (hf : ∀ i d, d ∈ (f i).support → ydeg6 d = 0)
    (hsyz : dotProduct f (wV4 K) = 0) :
    f = 0 := by
  have eval_y : ∀ k : Fin 3,
      let φ : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
        MvPolynomial.aeval fun m =>
          if m.val < 3 then X m
          else if m.val = k.val + 3 then 1 else 0
      ∀ i, φ (f i) = f i := by
    intro k φ i
    conv_lhs => rw [MvPolynomial.as_sum (f i)]
    conv_rhs => rw [MvPolynomial.as_sum (f i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hy0 := hf i d hd
    have hy3 : d 3 = 0 := by unfold ydeg6 at hy0; omega
    have hy4 : d 4 = 0 := by unfold ydeg6 at hy0; omega
    have hy5 : d 5 = 0 := by unfold ydeg6 at hy0; omega
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : φ (C ((f i).coeff d)) = C ((f i).coeff d) := by simp [φ]
    rw [hC, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_six, Fin.prod_univ_six]
    simp [φ, hy3, hy4, hy5]
  have e2 : f 0 * X 1 + f 1 * X 0 = 0 := by
    have h := congrArg (MvPolynomial.aeval fun m : Fin 6 =>
      if m.val < 3 then (X m : MvPolynomial (Fin 6) K)
      else if m.val = (2 : Fin 3).val + 3 then 1 else 0) hsyz
    simp only [dotProduct, wV4, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_add, map_mul, map_zero] at h
    rw [eval_y 2 0, eval_y 2 1, eval_y 2 2] at h
    simpa using h
  have e1 : f 0 * X 2 + f 2 * X 0 = 0 := by
    have h := congrArg (MvPolynomial.aeval fun m : Fin 6 =>
      if m.val < 3 then (X m : MvPolynomial (Fin 6) K)
      else if m.val = (1 : Fin 3).val + 3 then 1 else 0) hsyz
    simp only [dotProduct, wV4, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_add, map_mul, map_zero] at h
    rw [eval_y 1 0, eval_y 1 1, eval_y 1 2] at h
    simpa using h
  have e0 : f 1 * X 2 + f 2 * X 1 = 0 := by
    have h := congrArg (MvPolynomial.aeval fun m : Fin 6 =>
      if m.val < 3 then (X m : MvPolynomial (Fin 6) K)
      else if m.val = (0 : Fin 3).val + 3 then 1 else 0) hsyz
    simp only [dotProduct, wV4, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      map_add, map_mul, map_zero] at h
    rw [eval_y 0 0, eval_y 0 1, eval_y 0 2] at h
    simpa using h
  have h2C : (C (2 : K) : MvPolynomial (Fin 6) K) ≠ 0 := by
    simpa [map_ofNat] using (MvPolynomial.C_injective (Fin 6) K).ne h2
  have hX0 : (X 0 : MvPolynomial (Fin 6) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1 : (X 1 : MvPolynomial (Fin 6) K) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX2 : (X 2 : MvPolynomial (Fin 6) K) ≠ 0 := MvPolynomial.X_ne_zero 2
  have hf0 : f 0 = 0 := by
    have h : C (2 : K) * f 0 * X 1 * X 2 = 0 := by
      rw [map_ofNat]; linear_combination X 2 * e2 + X 1 * e1 - X 0 * e0
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact (mul_eq_zero.mp h).resolve_left h2C
      · exact absurd h hX1
    · exact absurd h hX2
  have hf1 : f 1 = 0 := by
    have h : f 1 * X 0 = 0 := by rw [hf0, zero_mul, zero_add] at e2; exact e2
    exact (mul_eq_zero.mp h).resolve_right hX0
  have hf2 : f 2 = 0 := by
    have h : f 2 * X 0 = 0 := by rw [hf0, zero_mul, zero_add] at e1; exact e1
    exact (mul_eq_zero.mp h).resolve_right hX0
  funext i; fin_cases i <;> assumption

lemma pureY_syz_zero_V4 (h2 : (2 : K) ≠ 0)
    (f : Fin 3 → MvPolynomial (Fin 6) K)
    (hf : ∀ i d, d ∈ (f i).support → xdeg6 d = 0)
    (hsyz : dotProduct f (wV4 K) = 0) :
    f = 0 := by
  let sw : Equiv.Perm (Fin 6) :=
    ⟨fun m => if h : m.val < 3 then ⟨m.val + 3, by omega⟩ else ⟨m.val - 3, by omega⟩,
     fun m => if h : m.val < 3 then ⟨m.val + 3, by omega⟩ else ⟨m.val - 3, by omega⟩,
     fun m => by fin_cases m <;> rfl,
     fun m => by fin_cases m <;> rfl⟩
  have hsw_w : ∀ i, MvPolynomial.rename sw (wV4 K i) = wV4 K i := by
    intro i; fin_cases i <;> simp [wV4, sw] <;> ring
  let f' : Fin 3 → MvPolynomial (Fin 6) K := fun i => MvPolynomial.rename sw (f i)
  have hf' : ∀ i d, d ∈ (f' i).support → ydeg6 d = 0 := by
    intro i d hd
    have hmem : (Finsupp.mapDomain sw.symm d) ∈ (f i).support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      have hmap : Finsupp.mapDomain sw (Finsupp.mapDomain sw.symm d) = d := by
        ext x; simp [Finsupp.mapDomain_equiv_apply]
      rw [← hmap, MvPolynomial.coeff_rename_mapDomain sw sw.injective] at hd
      exact hd
    have hx := hf i _ hmem
    simp only [xdeg6, ydeg6, Finsupp.mapDomain_equiv_apply] at hx ⊢
    simpa [sw] using hx
  have hsyz' : dotProduct f' (wV4 K) = 0 := by
    have h := congrArg (MvPolynomial.rename sw) hsyz
    simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, map_zero, hsw_w] at h
    simpa [f', dotProduct, Fin.sum_univ_three] using h
  have hf'0 := pureX_syz_zero_V4 h2 f' hf' hsyz'
  funext i
  have h1 : MvPolynomial.rename sw (f i) = 0 := congrFun hf'0 i
  have h2' := congrArg (MvPolynomial.rename sw.symm) h1
  simpa [MvPolynomial.rename_rename] using h2'

noncomputable def bidegPart (p q : ℕ) (f : MvPolynomial (Fin 6) K) : MvPolynomial (Fin 6) K :=
  ∑ d ∈ f.support.filter (fun d => xdeg6 d = p ∧ ydeg6 d = q), monomial d (f.coeff d)

lemma coeff_bidegPart (p q : ℕ) (f : MvPolynomial (Fin 6) K) (d : Fin 6 →₀ ℕ) :
    (bidegPart p q f).coeff d = if xdeg6 d = p ∧ ydeg6 d = q then f.coeff d else 0 := by
  classical
  simp only [bidegPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : xdeg6 d = p ∧ ydeg6 d = q
  · by_cases hd : d ∈ f.support
    · simp [h, hd]
    · have h0 : f.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
      simp [h, hd, h0]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    have hne : x ≠ d := fun hxd => h (hxd ▸ hx.2)
    simp [hne]

lemma bidegPart_syz (p q : ℕ) (c : Fin 3 → MvPolynomial (Fin 6) K)
    (hsyz : dotProduct c (wV4 K) = 0) :
    dotProduct (fun i => bidegPart p q (c i)) (wV4 K) = 0 := by
  ext m
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  simp only [dotProduct, wV4, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    mul_add, MvPolynomial.coeff_add]
  have hstep : ∀ (a b : Fin 6) (ha : a.val < 3) (hb : 3 ≤ b.val) (i : Fin 3),
      (bidegPart p q (c i) * (X a * X b)).coeff m =
        if xdeg6 m = p + 1 ∧ ydeg6 m = q + 1 then (c i * (X a * X b)).coeff m else 0 := by
    intro a b ha hb i
    have hab : a ≠ b := fun h => by subst h; omega
    rw [coeff_mul_XX_ne hab, coeff_mul_XX_ne hab]
    by_cases hpos : 0 < m a ∧ 0 < m b
    · simp only [hpos, ↓reduceIte, coeff_bidegPart]
      have hx : xdeg6 (m - Finsupp.single a 1 - Finsupp.single b 1) + 1 = xdeg6 m := by
        unfold xdeg6; fin_cases a <;> fin_cases b <;>
          simp [Finsupp.tsub_apply, Finsupp.single_apply] at ha hb hpos ⊢ <;> omega
      have hy : ydeg6 (m - Finsupp.single a 1 - Finsupp.single b 1) + 1 = ydeg6 m := by
        unfold ydeg6; fin_cases a <;> fin_cases b <;>
          simp [Finsupp.tsub_apply, Finsupp.single_apply] at ha hb hpos ⊢ <;> omega
      have hiff : (xdeg6 (m - Finsupp.single a 1 - Finsupp.single b 1) = p ∧
          ydeg6 (m - Finsupp.single a 1 - Finsupp.single b 1) = q) ↔
          (xdeg6 m = p + 1 ∧ ydeg6 m = q + 1) := by omega
      simp [hiff]
    · simp [hpos]
  rw [hstep 1 5 (by decide) (by decide) 0, hstep 2 4 (by decide) (by decide) 0,
      hstep 0 5 (by decide) (by decide) 1, hstep 2 3 (by decide) (by decide) 1,
      hstep 0 4 (by decide) (by decide) 2, hstep 1 3 (by decide) (by decide) 2]
  by_cases hm : xdeg6 m = p + 1 ∧ ydeg6 m = q + 1
  · simp only [hm, ↓reduceIte]
    have h0 := congrArg (fun p => p.coeff m) hsyz
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add] using h0
  · simp [hm]

theorem V4_w_syz1 (h2 : (2 : K) ≠ 0) :
    ∀ ℓ : Fin 3 → MvPolynomial (Fin 6) K,
      (∀ i, (ℓ i).IsHomogeneous 1) → dotProduct ℓ (wV4 K) = 0 → ℓ = 0 := by
  intro ℓ hℓ1 hsyz
  have hpx : (fun i => bidegPart 1 0 (ℓ i)) = 0 :=
    pureX_syz_zero_V4 h2 _ (fun i d hd => by
      rw [MvPolynomial.mem_support_iff, coeff_bidegPart] at hd
      by_contra hne
      simp [hne] at hd) (bidegPart_syz 1 0 ℓ hsyz)
  have hpy : (fun i => bidegPart 0 1 (ℓ i)) = 0 :=
    pureY_syz_zero_V4 h2 _ (fun i d hd => by
      rw [MvPolynomial.mem_support_iff, coeff_bidegPart] at hd
      by_contra hne
      simp [hne] at hd) (bidegPart_syz 0 1 ℓ hsyz)
  ext i d
  simp only [Pi.zero_apply, MvPolynomial.coeff_zero]
  by_cases hd : d.degree = 1
  · rw [degree_eq_xdeg_add_ydeg] at hd
    have hcases : (xdeg6 d = 1 ∧ ydeg6 d = 0) ∨ (xdeg6 d = 0 ∧ ydeg6 d = 1) := by omega
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have := congrArg (fun p => p.coeff d) (congrFun hpx i)
      simpa [coeff_bidegPart, hx, hy] using this
    · have := congrArg (fun p => p.coeff d) (congrFun hpy i)
      simpa [coeff_bidegPart, hx, hy] using this
  · exact MvPolynomial.IsHomogeneous.coeff_eq_zero (hℓ1 i) hd

private lemma coeff_cross3_wV4_deg6_xy (κ : Fin 3 → K) (i a b : Fin 3) :
    (cross3 (fun r => C (κ r)) (wV4 K) i).coeff (deg6_xy a b) =
      match i.val, a.val, b.val with
      | 0, 0, 1 => κ 1
      | 0, 1, 0 => κ 1
      | 0, 0, 2 => -κ 2
      | 0, 2, 0 => -κ 2
      | 1, 1, 2 => κ 2
      | 1, 2, 1 => κ 2
      | 1, 0, 1 => -κ 0
      | 1, 1, 0 => -κ 0
      | 2, 0, 2 => κ 0
      | 2, 2, 0 => κ 0
      | 2, 1, 2 => -κ 1
      | 2, 2, 1 => -κ 1
      | _, _, _ => 0 := by
  have hXX : ∀ (u v : Fin 6) (m : Fin 6 →₀ ℕ), u ≠ v →
      ((X u * X v : MvPolynomial (Fin 6) K)).coeff m =
        if 0 < m u ∧ 0 < m v then
          (1 : MvPolynomial (Fin 6) K).coeff (m - Finsupp.single u 1 - Finsupp.single v 1)
        else 0 := fun u v m huv => by
    rw [← one_mul (X u * X v), coeff_mul_XX_ne huv]
  have h1 : ∀ a0 a1 a2 b0 b1 b2 : ℕ,
      (1 : MvPolynomial (Fin 6) K).coeff (deg6 a0 a1 a2 b0 b1 b2) =
        if a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 then 1 else 0 := by
    intro a0 a1 a2 b0 b1 b2
    rw [MvPolynomial.coeff_one]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      have h0 := congrArg (fun f => f 0) h1
      have h1' := congrArg (fun f => f 1) h1
      have h2' := congrArg (fun f => f 2) h1
      have h3 := congrArg (fun f => f 3) h1
      have h4 := congrArg (fun f => f 4) h1
      have h5 := congrArg (fun f => f 5) h1
      simp only [deg6_apply, Finsupp.coe_zero, Pi.zero_apply] at h0 h1' h2' h3 h4 h5
      omega
    · exfalso; apply h1
      rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ext k; fin_cases k <;> simp [deg6_apply]
    · rfl
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [cross3, wV4, MvPolynomial.coeff_C_mul, hXX, deg6_xy_eq_deg6,
      deg6_apply, deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, h1]

theorem V4_w_syz2 (h2 : (2 : K) ≠ 0) :
    ∀ c : Fin 3 → MvPolynomial (Fin 6) K,
      (∀ i, (c i).IsHomogeneous 2) → dotProduct c (wV4 K) = 0 →
      ∃ κ : Fin 3 → K, c = cross3 (fun i => C (κ i)) (wV4 K) := by
  intro c hc2 hsyz
  have hpx : (fun i => bidegPart 2 0 (c i)) = 0 :=
    pureX_syz_zero_V4 h2 _ (fun i d hd => by
      rw [MvPolynomial.mem_support_iff, coeff_bidegPart] at hd
      by_contra hne; simp [hne] at hd) (bidegPart_syz 2 0 c hsyz)
  have hpy : (fun i => bidegPart 0 2 (c i)) = 0 :=
    pureY_syz_zero_V4 h2 _ (fun i d hd => by
      rw [MvPolynomial.mem_support_iff, coeff_bidegPart] at hd
      by_contra hne; simp [hne] at hd) (bidegPart_syz 0 2 c hsyz)
  let g : Fin 3 → Fin 3 → Fin 3 → K := fun i a b => (c i).coeff (deg6_xy a b)
  have ceq : ∀ a0 a1 a2 b0 b1 b2 : ℕ,
      (dotProduct c (wV4 K)).coeff (deg6 a0 a1 a2 b0 b1 b2) = 0 := fun _ _ _ _ _ _ => by
    rw [hsyz]; simp
  have e_002011 : g 0 2 2 = 0 := by
    have h := ceq 0 0 2 0 1 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_002020 : g 0 2 1 = 0 := by
    have h := ceq 0 0 2 0 2 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_002101 : g 1 2 2 = 0 := by
    have h := ceq 0 0 2 1 0 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_002200 : g 1 2 0 = 0 := by
    have h := ceq 0 0 2 2 0 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_011011 : g 0 1 2 + g 0 2 1 = 0 := by
    have h := ceq 0 1 1 0 1 1
    rw [add_comm]
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_011020 : g 0 1 1 = 0 := by
    have h := ceq 0 1 1 0 2 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_020110 : g 2 1 1 = 0 := by
    have h := ceq 0 2 0 1 1 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_020200 : g 2 1 0 = 0 := by
    have h := ceq 0 2 0 2 0 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_101020 : g 0 0 1 + g 2 2 1 = 0 := by
    have h := ceq 1 0 1 0 2 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_101101 : g 1 0 2 + g 1 2 0 = 0 := by
    have h := ceq 1 0 1 1 0 1
    rw [add_comm]
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_101200 : g 1 0 0 = 0 := by
    have h := ceq 1 0 1 2 0 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_110002 : g 0 0 2 + g 1 1 2 = 0 := by
    have h := ceq 1 1 0 0 0 2
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_110110 : g 2 0 1 + g 2 1 0 = 0 := by
    have h := ceq 1 1 0 1 1 0
    rw [add_comm]
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_110200 : g 2 0 0 = 0 := by
    have h := ceq 1 1 0 2 0 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_200011 : g 1 0 1 + g 2 0 2 = 0 := by
    have h := ceq 2 0 0 0 1 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_002110 : g 0 2 0 + g 1 2 1 = 0 := by
    have h := ceq 0 0 2 1 1 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_011101 : g 0 2 0 + g 1 1 2 + g 2 2 2 = 0 := by
    have h := ceq 0 1 1 1 0 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_101011 : g 0 0 2 + g 1 2 1 + g 2 2 2 = 0 := by
    have h := ceq 1 0 1 0 1 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_020101 : g 0 1 0 + g 2 1 2 = 0 := by
    have h := ceq 0 2 0 1 0 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_011110 : g 0 1 0 + g 1 1 1 + g 2 2 1 = 0 := by
    have h := ceq 0 1 1 1 1 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_110011 : g 0 0 1 + g 1 1 1 + g 2 1 2 = 0 := by
    have h := ceq 1 1 0 0 1 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_011200 : g 1 1 0 + g 2 2 0 = 0 := by
    have h := ceq 0 1 1 2 0 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_101110 : g 0 0 0 + g 1 0 1 + g 2 2 0 = 0 := by
    have h := ceq 1 0 1 1 1 0
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have e_110101 : g 0 0 0 + g 1 1 0 + g 2 0 2 = 0 := by
    have h := ceq 1 1 0 1 0 1
    simpa [dotProduct, wV4, Fin.sum_univ_three, mul_add, coeff_mul_XX_ne, deg6_apply,
      deg6_sub_0, deg6_sub_1, deg6_sub_2, deg6_sub_3, deg6_sub_4, deg6_sub_5, deg6_xy_eq_deg6, g] using h
  have hg222 : g 2 2 2 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * g 2 2 2 = 0 by
      linear_combination e_011101 + e_101011 - e_002110 - e_110002)).resolve_left h2
  have hg111 : g 1 1 1 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * g 1 1 1 = 0 by
      linear_combination e_011110 + e_110011 - e_020101 - e_101020)).resolve_left h2
  have hg000 : g 0 0 0 = 0 :=
    (mul_eq_zero.mp (show (2 : K) * g 0 0 0 = 0 by
      linear_combination e_101110 + e_110101 - e_011200 - e_200011)).resolve_left h2
  refine ⟨![g 2 0 2, g 0 0 1, g 1 1 2], ?_⟩
  ext i d
  by_cases hd : d.degree = 2
  · rw [degree_eq_xdeg_add_ydeg] at hd
    have hsplit : (xdeg6 d = 2 ∧ ydeg6 d = 0) ∨
                  (xdeg6 d = 0 ∧ ydeg6 d = 2) ∨
                  (xdeg6 d = 1 ∧ ydeg6 d = 1) := by omega
    have hXX0 : ∀ a b : Fin 6, (d a = 0 ∨ d b = 0) →
        ((X a * X b : MvPolynomial (Fin 6) K)).coeff d = 0 := by
      intro a b hab
      rw [MvPolynomial.coeff_mul_X']
      by_cases hb : b ∈ d.support
      · have hmb : d b ≠ 0 := Finsupp.mem_support_iff.mp hb
        have hma : d a = 0 := hab.resolve_right hmb
        simp only [hb, ↓reduceIte, MvPolynomial.coeff_X]
        split_ifs with h
        · have := congrArg (fun f => f a) h
          simp [Finsupp.tsub_apply, hma] at this
        · rfl
      · simp [hb]
    rcases hsplit with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hl : (c i).coeff d = 0 := by
        have := congrArg (fun p => p.coeff d) (congrFun hpx i)
        simpa [coeff_bidegPart, hx, hy] using this
      rw [hl]
      have hy0 : d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 0 := by unfold ydeg6 at hy; omega
      fin_cases i <;>
        simp [cross3, wV4, MvPolynomial.coeff_C_mul, hXX0, hy0.1, hy0.2.1, hy0.2.2]
    · have hl : (c i).coeff d = 0 := by
        have := congrArg (fun p => p.coeff d) (congrFun hpy i)
        simpa [coeff_bidegPart, hx, hy] using this
      rw [hl]
      have hx0 : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by unfold xdeg6 at hx; omega
      fin_cases i <;>
        simp [cross3, wV4, MvPolynomial.coeff_C_mul, hXX0, hx0.1, hx0.2.1, hx0.2.2]
    · have hab : ∃ a b : Fin 3, d = deg6_xy a b := by
        have hx' : (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
                   (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
                   (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by unfold xdeg6 at hx; omega
        have hy' : (d 3 = 1 ∧ d 4 = 0 ∧ d 5 = 0) ∨
                   (d 3 = 0 ∧ d 4 = 1 ∧ d 5 = 0) ∨
                   (d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 1) := by unfold ydeg6 at hy; omega
        rcases hx' with ⟨h0,h1,h2'⟩ | ⟨h0,h1,h2'⟩ | ⟨h0,h1,h2'⟩
        · rcases hy' with ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩
          · exact ⟨0, 0, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨0, 1, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨0, 2, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
        · rcases hy' with ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩
          · exact ⟨1, 0, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨1, 1, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨1, 2, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
        · rcases hy' with ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩
          · exact ⟨2, 0, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨2, 1, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
          · exact ⟨2, 2, Finsupp.ext fun m => by fin_cases m <;> simp [deg6_xy, h0, h1, h2', h3, h4, h5]⟩
      rcases hab with ⟨a, b, rfl⟩
      change g i a b = (cross3 (fun r => C (![g 2 0 2, g 0 0 1, g 1 1 2] r)) (wV4 K) i).coeff (deg6_xy a b)
      rw [coeff_cross3_wV4_deg6_xy]
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] <;>
        (try rfl)
      · exact hg000
      · linear_combination e_110002
      · linear_combination e_011110 - e_101020 - hg111
      · exact e_011020
      · linear_combination e_011011 - e_002020
      · linear_combination e_011101 - hg222
      · exact e_002020
      · exact e_002011
      · exact e_101200
      · linear_combination e_200011
      · linear_combination e_101101 - e_002200
      · linear_combination e_110101 - hg000
      · exact hg111
      · exact e_002200
      · linear_combination e_101011 - e_110002 - hg222
      · exact e_002101
      · exact e_110200
      · linear_combination e_110110 - e_020200
      · exact e_020200
      · exact e_020110
      · linear_combination e_110011 - hg111
      · linear_combination e_101110 - e_200011 - hg000
      · linear_combination e_101020
      · exact hg222
  · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero (hc2 i) hd]
    have hdeg2 : (cross3 (fun r => C (![g 2 0 2, g 0 0 1, g 1 1 2] r)) (wV4 K) i).IsHomogeneous 2 := by
      have hw2 : ∀ r, (wV4 K r).IsHomogeneous 2 := fun r => by
        fin_cases r <;>
          exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).add
                ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _))
      fin_cases i <;>
        simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
        exact ((hw2 _).C_mul _).sub ((hw2 _).C_mul _)
    exact (MvPolynomial.IsHomogeneous.coeff_eq_zero hdeg2 hd).symm

theorem V4_hasKoszulSyz12 (h2 : (2 : K) ≠ 0) : HasKoszulSyz12 (wV4 K) :=
  ⟨V4_w_syz1 h2, V4_w_syz2 h2⟩

noncomputable def restrictV4 (K : Type*) [Field K] :
    MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 6) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 0 => X 0
    | 1 => X 1
    | 2 => X 2
    | 4 => X 3
    | 5 => X 4
    | 6 => X 5
    | _ => 0

lemma restrictV4_linearForm_homog1 (ℓ : LinearForm8 K) :
    (restrictV4 K ℓ.toPoly).IsHomogeneous 1 := by
  rw [LinearForm8.toPoly, map_add, map_sum, map_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [map_mul, restrictV4, X8, Y8, idxX, idxY, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  refine ((((((MvPolynomial.isHomogeneous_X K 0).C_mul _).add
             ((MvPolynomial.isHomogeneous_X K 1).C_mul _)).add
            ((MvPolynomial.isHomogeneous_X K 2).C_mul _)).add
           (by simp [MvPolynomial.isHomogeneous_zero])).add ?_)
  exact ((((MvPolynomial.isHomogeneous_X K 3).C_mul _).add
          ((MvPolynomial.isHomogeneous_X K 4).C_mul _)).add
         ((MvPolynomial.isHomogeneous_X K 5).C_mul _)).add
        (by simp [MvPolynomial.isHomogeneous_zero])

theorem theorem_C_partA_case1_singlePair (h2 : (2 : K) ≠ 0)
    (ℓ : LinearForm8 K) (k : Fin 4)
    (hα : ∀ i ≠ k, ℓ.α i = 0) (hβ : ∀ j ≠ k, ℓ.β j = 0) :
    IsEmpty (Width5Factorization K ℓ) := by
  refine ⟨fun F => ?_⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap k 3
  let F' := F.perm σ
  have hℓ'_zero : restrictV4 K (LinearForm8.mk (ℓ.α ∘ σ) (ℓ.β ∘ σ)).toPoly = 0 := by
    have hα' : ∀ i : Fin 4, i ≠ 3 → (ℓ.α ∘ σ) i = 0 := fun i hi =>
      hα (σ i) (fun heq => hi (by
        have h := congrArg σ heq
        simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h
        exact h))
    have hβ' : ∀ j : Fin 4, j ≠ 3 → (ℓ.β ∘ σ) j = 0 := fun j hj =>
      hβ (σ j) (fun heq => hj (by
        have h := congrArg σ heq
        simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h
        exact h))
    simp only [LinearForm8.toPoly, X8, Y8, Fin.sum_univ_four,
      hα' 0 (by decide), hα' 1 (by decide), hα' 2 (by decide),
      hβ' 0 (by decide), hβ' 1 (by decide), hβ' 2 (by decide),
      map_zero, zero_mul, zero_add, add_zero, map_add, map_mul,
      restrictV4, idxX, idxY, MvPolynomial.aeval_X, mul_zero]
  let P₀ : Matrix (Fin 3) (Fin 5) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun i r => restrictV4 K (F'.A i.castSucc r).toPoly
  let Q₀ : Matrix (Fin 5) (Fin 3) (MvPolynomial (Fin 6) K) :=
    Matrix.of fun r l => restrictV4 K (F'.B r l.castSucc).toPoly
  let α₀ : Fin 5 → MvPolynomial (Fin 6) K := fun r => restrictV4 K (F'.A 3 r).toPoly
  let β₀ : Fin 5 → MvPolynomial (Fin 6) K := fun r => restrictV4 K (F'.B r 3).toPoly
  have hrel : ∀ i l : Fin 4,
      restrictV4 K (T_mat (X8 K) (Y8 K) i l) =
      ∑ r : Fin 5, restrictV4 K (F'.A i r).toPoly * restrictV4 K (F'.B r l).toPoly := by
    intro i l
    rcases F'.factor_mod_ell i l with ⟨q, hq⟩
    have h := congrArg (restrictV4 K) hq
    simp only [map_sub, map_sum, map_mul, hℓ'_zero, zero_mul] at h
    exact sub_eq_zero.mp h
  have hPQ : P₀ * Q₀ = 0 := by
    apply Matrix.ext; intro i l
    have h := (hrel i.castSucc l.castSucc).symm
    have hT0 : restrictV4 K (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc) = 0 := by
      fin_cases i <;> fin_cases l <;>
        simp [T_mat, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    simpa [P₀, Q₀, Matrix.mul_apply, hT0] using h
  have hPβ : P₀ *ᵥ β₀ = wV4 K := by
    funext i
    have h := (hrel i.castSucc 3).symm
    have hTw : restrictV4 K (T_mat (X8 K) (Y8 K) i.castSucc 3) = wV4 K i := by
      fin_cases i <;>
        simp [T_mat, wV4, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    simpa [P₀, β₀, Matrix.mulVec, dotProduct, hTw] using h
  have hαQ : α₀ ᵥ* Q₀ = wV4 K := by
    funext l
    have h := (hrel 3 l.castSucc).symm
    have hTw : restrictV4 K (T_mat (X8 K) (Y8 K) 3 l.castSucc) = wV4 K l := by
      fin_cases l <;>
        simp [T_mat, wV4, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    simpa [α₀, Q₀, Matrix.vecMul, dotProduct, hTw] using h
  exact width5_block_impossible_of_koszul (V4_hasKoszulSyz12 h2) P₀ Q₀ α₀ β₀
    (fun i r => restrictV4_linearForm_homog1 _)
    (fun r l => restrictV4_linearForm_homog1 _)
    hPQ hPβ hαQ

end

end V4Koszul

end Perm4TheoremC
