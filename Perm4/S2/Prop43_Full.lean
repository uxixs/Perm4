import Mathlib
import Perm4.S2.Identities
import Perm4.S2.Irreducibility
import Perm4.S2.Prop43_F8Zero

open BigOperators MvPolynomial

namespace Perm4S2

noncomputable section

set_option maxHeartbeats 1000000

variable {K : Type*} [Field K]

/-! ### 1. Elementary Algebraic Helpers over an Infinite Field -/

/-- Eliminate coordinate `k` using the affine-linear relation `∑ i, c i * X i + d = 0` (`c k ≠ 0`). -/
def elimCoord {n : ℕ} (c : Fin n → K) (d : K) (k : Fin n) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i =>
    if i = k then
      -(C (c k)⁻¹) * ((∑ j ∈ Finset.univ.erase k, C (c j) * X j) + C d)
    else X i

lemma linAff_dvd_sub_elimCoord {n : ℕ} (c : Fin n → K) (d : K) (k : Fin n) (hc : c k ≠ 0)
    (p : MvPolynomial (Fin n) K) :
    ((∑ i : Fin n, C (c i) * X i) + C d) ∣ (p - elimCoord c d k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [elimCoord]
  | add p q hp hq =>
    rw [map_add, show p + q - (elimCoord c d k p + elimCoord c d k q) =
      (p - elimCoord c d k p) + (q - elimCoord c d k q) by ring]
    exact dvd_add hp hq
  | mul_X p m hp =>
    rw [map_mul]
    have hsplit : p * X m - elimCoord c d k p * elimCoord c d k (X m) =
        (p - elimCoord c d k p) * X m +
        elimCoord c d k p * (X m - elimCoord c d k (X m)) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hm : m = k
    · subst hm
      refine ⟨C (c m)⁻¹, ?_⟩
      simp only [elimCoord, MvPolynomial.aeval_X, ↓reduceIte]
      have hsum : (∑ i : Fin n, C (c i) * X i) =
          C (c m) * X m + ∑ j ∈ Finset.univ.erase m, C (c j) * X j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hinv : (C (c m) : MvPolynomial (Fin n) K) * C (c m)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      rw [hsum]
      calc (X m : MvPolynomial (Fin n) K) -
            -(C (c m)⁻¹) * ((∑ j ∈ Finset.univ.erase m, C (c j) * X j) + C d)
          = (C (c m) * C (c m)⁻¹) * X m +
            C (c m)⁻¹ * ((∑ j ∈ Finset.univ.erase m, C (c j) * X j) + C d) := by rw [hinv]; ring
        _ = (C (c m) * X m + (∑ j ∈ Finset.univ.erase m, C (c j) * X j) + C d) * C (c m)⁻¹ := by ring
    · simp [elimCoord, hm]

/-- Over an infinite field `K`, if `p : MvPolynomial (Fin n) K` vanishes on the affine hyperplane
    `{∑ i, c i * v i + d = 0}` with `c k ≠ 0`, then `(∑ i, C (c i) * X i + C d) ∣ p`. -/
lemma eval_aeval_apply {σ τ : Type*} (f : σ → MvPolynomial τ K) (y : τ → K)
    (p : MvPolynomial σ K) :
    MvPolynomial.eval y (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval y (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p m hp =>
      simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
        MvPolynomial.eval_mul]

theorem linAff_dvd_of_eval_zero [Infinite K] {n : ℕ}
    (c : Fin n → K) (d : K) (k : Fin n) (hc : c k ≠ 0)
    (p : MvPolynomial (Fin n) K)
    (hvan : ∀ v : Fin n → K, (∑ i : Fin n, c i * v i) + d = 0 → MvPolynomial.eval v p = 0) :
    ((∑ i : Fin n, C (c i) * X i) + C d) ∣ p := by
  have helim : elimCoord c d k p = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_zero]
    let wk : K := -(c k)⁻¹ * ((∑ j ∈ Finset.univ.erase k, c j * w j) + d)
    let v : Fin n → K := Function.update w k wk
    have hv_eq : MvPolynomial.eval w (elimCoord c d k p) = MvPolynomial.eval v p := by
      rw [elimCoord, eval_aeval_apply]
      apply congrArg (fun f : Fin n → K => MvPolynomial.eval f p)
      funext i
      by_cases hi : i = k
      · subst i
        simp [v, wk, Function.update_self]
      · simp [v, hi]
    rw [hv_eq]
    apply hvan v
    have hsum : (∑ i : Fin n, c i * v i) = c k * wk + ∑ j ∈ Finset.univ.erase k, c j * w j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · simp [v]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        simp [v, hjk]
    rw [hsum]
    dsimp only [wk]
    have hinv : c k * -(c k)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hc]
    calc c k * (-(c k)⁻¹ * ((∑ j ∈ Finset.univ.erase k, c j * w j) + d)) +
          (∑ j ∈ Finset.univ.erase k, c j * w j) + d
        = (c k * -(c k)⁻¹) * ((∑ j ∈ Finset.univ.erase k, c j * w j) + d) +
          ((∑ j ∈ Finset.univ.erase k, c j * w j) + d) := by ring
      _ = 0 := by rw [hinv]; ring
  simpa [helim] using linAff_dvd_sub_elimCoord c d k hc p

lemma totalDegree_sum_le {σ : Type*} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ K) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self _ _))
              (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma totalDegree_mul_eq_add {n : ℕ} {a b : MvPolynomial (Fin n) K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  have htop_ne : ∀ f : MvPolynomial (Fin n) K, f ≠ 0 →
      MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
    intro f hf
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    rcases Finset.exists_mem_eq_sup' hne (fun e => e.sum fun _ m => m) with ⟨e, he, hsup⟩
    have hedeg : e.degree = f.totalDegree := by
      rw [Finsupp.degree_apply, MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hne]
      exact hsup.symm
    intro h0
    have := congrArg (fun p => p.coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hedeg, MvPolynomial.coeff_zero] at this
    exact MvPolynomial.mem_support_iff.mp he this
  apply le_antisymm (MvPolynomial.totalDegree_mul a b)
  have hcomp_eq : MvPolynomial.homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      MvPolynomial.homogeneousComponent a.totalDegree a *
      MvPolynomial.homogeneousComponent b.totalDegree b := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with hd
    · refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hdeg_sum : xy.1.degree + xy.2.degree = d.degree := by
        rw [← map_add Finsupp.degree, hxy]
      by_cases ha_mem : a.coeff xy.1 = 0
      · simp [ha_mem, MvPolynomial.coeff_homogeneousComponent]
      · by_cases hb_mem : b.coeff xy.2 = 0
        · simp [hb_mem, MvPolynomial.coeff_homogeneousComponent]
        · have h1 : xy.1.degree ≤ a.totalDegree :=
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha_mem)
          have h2 : xy.2.degree ≤ b.totalDegree :=
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hb_mem)
          have hx1 : xy.1.degree = a.totalDegree := by omega
          have hx2 : xy.2.degree = b.totalDegree := by omega
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
              if_pos hx1, if_pos hx2]
    · symm
      refine Finset.sum_eq_zero fun xy hxy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hdeg_sum : xy.1.degree + xy.2.degree = d.degree := by
        rw [← map_add Finsupp.degree, hxy]
      by_cases hx1 : xy.1.degree = a.totalDegree
      · have hx2 : xy.2.degree ≠ b.totalDegree := by omega
        simp only [MvPolynomial.coeff_homogeneousComponent]
        simp [hx2]
      · simp only [MvPolynomial.coeff_homogeneousComponent]
        simp [hx1]
  have hne_prod : MvPolynomial.homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) ≠ 0 := by
    rw [hcomp_eq]
    exact mul_ne_zero (htop_ne a ha0) (htop_ne b hb0)
  rcases MvPolynomial.support_nonempty.mpr hne_prod with ⟨d, hd⟩
  have hc := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_homogeneousComponent] at hc
  split_ifs at hc with hdd
  · rw [← hdd]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  · exact absurd rfl hc

lemma mv_isUnit_iff_eq_C {n : ℕ} {f : MvPolynomial (Fin n) K} :
    IsUnit f ↔ ∃ a : K, a ≠ 0 ∧ f = C a := by
  constructor
  · intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨g, hfg⟩
    have hf0 : f ≠ 0 := hu.ne_zero
    have hg0 : g ≠ 0 := by intro h; rw [h, mul_zero] at hfg; exact zero_ne_one hfg
    have hdeg : (f * g).totalDegree = f.totalDegree + g.totalDegree := totalDegree_mul_eq_add hf0 hg0
    rw [hfg, MvPolynomial.totalDegree_one] at hdeg
    have hfdeg : f.totalDegree = 0 := by omega
    have hfeq : f = C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hfdeg
    have ha0 : f.coeff 0 ≠ 0 := by
      intro h0; apply hf0; rw [hfeq, h0, map_zero]
    exact ⟨f.coeff 0, ha0, hfeq⟩
  · rintro ⟨a, ha, rfl⟩
    exact (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C

/-- A nonconstant affine-linear polynomial is irreducible (hence prime) in `MvPolynomial (Fin n) K`. -/
lemma linAff_irreducible {n : ℕ} (c : Fin n → K) (d : K) (k : Fin n) (hc : c k ≠ 0) :
    Irreducible ((∑ i : Fin n, C (c i) * X i) + C d) := by
  let L : MvPolynomial (Fin n) K := (∑ i : Fin n, C (c i) * X i) + C d
  have hdegL : L.totalDegree = 1 := by
    apply le_antisymm
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine totalDegree_sum_le Finset.univ _ 1 fun i _ => ?_
      calc (C (c i) * X i).totalDegree
          ≤ (C (c i) : MvPolynomial (Fin n) K).totalDegree + (X i : MvPolynomial (Fin n) K).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
        _ = 1 := by omega
    · have hcoeff : L.coeff (Finsupp.single k 1) = c k := by
        simp only [L, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X', MvPolynomial.coeff_C]
        have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        rw [if_neg hne0, add_zero]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik
          have : Finsupp.single i 1 ≠ Finsupp.single k 1 := fun h => hik (by
            have := congrArg (fun f => f i) h; simp [hik] at this)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hmem : Finsupp.single k 1 ∈ L.support := MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ hc)
      have hle := MvPolynomial.le_totalDegree hmem
      simpa [Finsupp.sum_single_index] using hle
  have hne0 : L ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hdegL; omega
  dsimp only [L] at hdegL hne0
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rcases mv_isUnit_iff_eq_C.mp hu with ⟨a, _, ha⟩
    rw [ha, MvPolynomial.totalDegree_C] at hdegL
    omega
  · have ha0 : a ≠ 0 := by
      intro h
      apply hne0
      simpa [L, hab, h]
    have hb0 : b ≠ 0 := by
      intro h
      apply hne0
      simpa [L, hab, h]
    have hdeg_add := totalDegree_mul_eq_add ha0 hb0
    rw [← hab, hdegL] at hdeg_add
    have h0 : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
    rcases h0 with ha | hb
    · left
      rw [mv_isUnit_iff_eq_C]
      have hfeq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
      exact ⟨a.coeff 0, fun h => ha0 (by rw [hfeq, h, map_zero]), hfeq⟩
    · right
      rw [mv_isUnit_iff_eq_C]
      have hfeq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
      exact ⟨b.coeff 0, fun h => hb0 (by rw [hfeq, h, map_zero]), hfeq⟩

/-- Subspace avoidance over an infinite field: if a subspace `W ≤ (Fin 4 → K)` is not contained
    in any coordinate hyperplane `{x_k = 0}`, then `W` contains a point in `(Kˣ)⁴`. -/
lemma exists_torus_mem_of_not_subset_coord [Infinite K]
    (W : Submodule K (Fin 4 → K))
    (hnot : ∀ k : Fin 4, ∃ w ∈ W, w k ≠ 0) :
    ∃ x ∈ W, ∀ k : Fin 4, x k ≠ 0 := by
  classical
  suffices h : ∀ S : Finset (Fin 4), ∃ x ∈ W, ∀ k ∈ S, x k ≠ 0 from by
    rcases h Finset.univ with ⟨x, hxW, hx⟩
    exact ⟨x, hxW, fun k => hx k (Finset.mem_univ k)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases ih with ⟨u, huW, hu⟩
    rcases hnot a with ⟨v, hvW, hva⟩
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

/-! ### 2. `F8` at a Torus Point `x° ∈ (Kˣ)⁴` is Irreducible of Degree 4 -/

/-- `F8(x°, y)` as a polynomial in `y₁, y₂, y₃, y₄`. -/
def F8AtX (x : Fin 4 → K) : MvPolynomial (Fin 4) K :=
  (X 0 * C (x 1 * x 2 * x 3) + X 1 * C (x 0 * x 2 * x 3) +
   X 2 * C (x 0 * x 1 * x 3) + X 3 * C (x 0 * x 1 * x 2)) *
  (C (x 0) * X 1 * X 2 * X 3 + C (x 1) * X 0 * X 2 * X 3 +
   C (x 2) * X 0 * X 1 * X 3 + C (x 3) * X 0 * X 1 * X 2) -
  C (4 * x 0 * x 1 * x 2 * x 3) * (X 0 * X 1 * X 2 * X 3)

lemma eval_F8AtX (x y : Fin 4 → K) :
    MvPolynomial.eval y (F8AtX x) =
      MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩) (F8 K) := by
  simp [F8AtX, F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_sub] <;> ring

lemma F8AtX_irreducible (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) (hx : ∀ i, x i ≠ 0) :
    Irreducible (F8AtX x) := by
  let φ : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun i : Fin 4 => C (x i) * X i)
      (MvPolynomial.aeval fun i : Fin 4 => C (x i)⁻¹ * X i)
      (by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
        calc
          C (x i)⁻¹ * (C (x i) * X i) = (C (x i)⁻¹ * C (x i)) * X i := by ring
          _ = X i := by rw [← map_mul, inv_mul_cancel₀ (hx i), map_one, one_mul])
      (by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C]
        calc
          C (x i) * (C (x i)⁻¹ * X i) = (C (x i) * C (x i)⁻¹) * X i := by ring
          _ = X i := by rw [← map_mul, mul_inv_cancel₀ (hx i), map_one, one_mul])
  have hmap : φ (F8AtX x) = C ((x 0 * x 1 * x 2 * x 3) ^ 2) * gPoly4 K := by
    simp only [φ, F8AtX, gPoly4, y4_1, y4_2, y4_3, y4_4,
      AlgEquiv.ofAlgHom_apply, map_sub, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
    ring
  have hunit : IsUnit (C ((x 0 * x 1 * x 2 * x 3) ^ 2) : MvPolynomial (Fin 4) K) := by
    have hne : (x 0 * x 1 * x 2 * x 3) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2)) (hx 3))
    exact (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C
  have hirr_phi : Irreducible (φ (F8AtX x)) := by
    rw [hmap]
    exact (irreducible_isUnit_mul hunit).mpr (gPoly4_irreducible K h2)
  exact (MulEquiv.irreducible_iff φ.toMulEquiv).mp hirr_phi

lemma F8AtX_totalDegree (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) (hx : ∀ i, x i ≠ 0) :
    (F8AtX x).totalDegree = 4 := by
  have hhom : (F8AtX x).IsHomogeneous 4 := by
    have h1 : ∀ (c : K) (i : Fin 4), (X i * C c : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
      fun c i => by simpa [mul_comm] using (MvPolynomial.isHomogeneous_X K i).C_mul c
    have h3 : ∀ (c : K) (i j k : Fin 4), (C c * X i * X j * X k : MvPolynomial (Fin 4) K).IsHomogeneous 3 :=
      fun c i j k => by
        rw [mul_assoc, mul_assoc]
        exact ((MvPolynomial.isHomogeneous_X K i).mul
          ((MvPolynomial.isHomogeneous_X K j).mul (MvPolynomial.isHomogeneous_X K k))).C_mul c
    have hterm : ∀ (a b c d : Fin 4), ((X a : MvPolynomial (Fin 4) K) * X b * X c * X d).IsHomogeneous 4 :=
      fun a b c d => (((MvPolynomial.isHomogeneous_X K a).mul (MvPolynomial.isHomogeneous_X K b)).mul
        (MvPolynomial.isHomogeneous_X K c)).mul (MvPolynomial.isHomogeneous_X K d)
    have hF : F8AtX x =
        (X 0 * C (x 1 * x 2 * x 3) + X 1 * C (x 0 * x 2 * x 3) +
         X 2 * C (x 0 * x 1 * x 3) + X 3 * C (x 0 * x 1 * x 2)) *
        (C (x 0) * X 1 * X 2 * X 3 + C (x 1) * X 0 * X 2 * X 3 +
         C (x 2) * X 0 * X 1 * X 3 + C (x 3) * X 0 * X 1 * X 2) -
        C (4 * x 0 * x 1 * x 2 * x 3) * (X 0 * X 1 * X 2 * X 3) := by
      rfl
    rw [hF]
    have ha : (X 0 * C (x 1 * x 2 * x 3) + X 1 * C (x 0 * x 2 * x 3) +
        X 2 * C (x 0 * x 1 * x 3) + X 3 * C (x 0 * x 1 * x 2) : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
      (((h1 _ 0).add (h1 _ 1)).add (h1 _ 2)).add (h1 _ 3)
    have hb : (C (x 0) * X 1 * X 2 * X 3 + C (x 1) * X 0 * X 2 * X 3 +
        C (x 2) * X 0 * X 1 * X 3 + C (x 3) * X 0 * X 1 * X 2 : MvPolynomial (Fin 4) K).IsHomogeneous 3 :=
      (((h3 _ 1 2 3).add (h3 _ 0 2 3)).add (h3 _ 0 1 3)).add (h3 _ 0 1 2)
    exact (ha.mul hb).sub ((hterm 0 1 2 3).C_mul _)
  exact hhom.totalDegree (F8AtX_irreducible h2 x hx).ne_zero

/-- No nonconstant affine-linear polynomial in `y₁..y₄` can divide `F8(x°, y)` for `x° ∈ (Kˣ)⁴`. -/
theorem not_linAff_dvd_F8AtX (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) (hx : ∀ i, x i ≠ 0)
    (b : Fin 4 → K) (d : K) (k : Fin 4) (hb : b k ≠ 0)
    (hdvd : ((∑ i : Fin 4, C (b i) * X i) + C d) ∣ F8AtX x) : False := by
  let L : MvPolynomial (Fin 4) K := (∑ i : Fin 4, C (b i) * X i) + C d
  have hL_irr : Irreducible L := linAff_irreducible b d k hb
  rcases hdvd with ⟨q, hq⟩
  have hF_irr : Irreducible (F8AtX x) := F8AtX_irreducible h2 x hx
  rcases hF_irr.isUnit_or_isUnit hq with hLu | hqu
  · exact hL_irr.not_isUnit hLu
  · rcases mv_isUnit_iff_eq_C.mp hqu with ⟨a, _, ha⟩
    have hdegL : L.totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
      refine totalDegree_sum_le Finset.univ _ 1 fun i _ => ?_
      calc (C (b i) * X i).totalDegree
          ≤ (C (b i) : MvPolynomial (Fin 4) K).totalDegree + (X i : MvPolynomial (Fin 4) K).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
        _ = 1 := by omega
    have hdegF : (F8AtX x).totalDegree ≤ 1 := by
      rw [hq, ha]
      calc (L * C a).totalDegree ≤ L.totalDegree + (C a : MvPolynomial (Fin 4) K).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 1 + 0 := by simp [hdegL]
        _ = 1 := by omega
    have h4 := F8AtX_totalDegree h2 x hx
    omega

/-! ### 3. Symmetries of `F8` and Main Proposition 4.3 (Prop 6.11) -/

/-- `F8` is invariant under `x ↔ y` swap. -/
lemma eval_F8_swap (x y : Fin 4 → K) :
    MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then y ⟨i.val, h⟩ else x ⟨i.val - 4, by omega⟩) (F8 K) =
    MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩) (F8 K) := by
  simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]
  ring

/-- `F8` is invariant under simultaneous `S₄` permutation of `(x, y)`. -/
lemma eval_F8_perm (σ : Equiv.Perm (Fin 4)) (x y : Fin 4 → K) :
    MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then x (σ ⟨i.val, h⟩) else y (σ ⟨i.val - 4, by omega⟩)) (F8 K) =
    MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩) (F8 K) := by
  -- Use `det_TMat_eq`: `F8` is `-4⁻¹ * det(TMat)`, OR directly prove `aPoly, bPoly, prod` are S4-invariant!
  have ha :
      (y (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) + y (σ 1) * x (σ 0) * x (σ 2) * x (σ 3) +
       y (σ 2) * x (σ 0) * x (σ 1) * x (σ 3) + y (σ 3) * x (σ 0) * x (σ 1) * x (σ 2)) =
      (y 0 * x 1 * x 2 * x 3 + y 1 * x 0 * x 2 * x 3 +
       y 2 * x 0 * x 1 * x 3 + y 3 * x 0 * x 1 * x 2) := by
      have hsum : ∀ (u v : Fin 4 → K),
          u 0 * v 1 * v 2 * v 3 + u 1 * v 0 * v 2 * v 3 +
          u 2 * v 0 * v 1 * v 3 + u 3 * v 0 * v 1 * v 2 =
          ∑ i : Fin 4, u i * ∏ j ∈ Finset.univ.erase i, v j := by
        intro u v
        have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
        have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
        have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
        have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
        simp [Fin.sum_univ_four, h0, h1, h2, h3, Finset.prod_insert,
          Finset.prod_singleton]
        ring
      have hleft :
        y (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) + y (σ 1) * x (σ 0) * x (σ 2) * x (σ 3) +
        y (σ 2) * x (σ 0) * x (σ 1) * x (σ 3) + y (σ 3) * x (σ 0) * x (σ 1) * x (σ 2) =
        ∑ i, (y ∘ σ) i * ∏ j ∈ Finset.univ.erase i, (x ∘ σ) j := by
        simpa [Function.comp_apply] using hsum (y ∘ σ) (x ∘ σ)
      have hright :
        y 0 * x 1 * x 2 * x 3 + y 1 * x 0 * x 2 * x 3 + y 2 * x 0 * x 1 * x 3 +
        y 3 * x 0 * x 1 * x 2 = ∑ i, y i * ∏ j ∈ Finset.univ.erase i, x j := hsum y x
      rw [hleft, hright]
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      congr 1
      apply Finset.prod_equiv σ
      · intro a
        simp only [Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, _⟩
          constructor
          · intro hs
            exact h (by simpa using congrArg σ.symm hs)
          · trivial
        · rintro ⟨h, _⟩
          constructor
          · intro hs
            exact h (by simpa using congrArg σ hs)
          · trivial
      · intro a ha
        rfl
  have hb :
      (x (σ 0) * y (σ 1) * y (σ 2) * y (σ 3) + x (σ 1) * y (σ 0) * y (σ 2) * y (σ 3) +
       x (σ 2) * y (σ 0) * y (σ 1) * y (σ 3) + x (σ 3) * y (σ 0) * y (σ 1) * y (σ 2)) =
      (x 0 * y 1 * y 2 * y 3 + x 1 * y 0 * y 2 * y 3 +
       x 2 * y 0 * y 1 * y 3 + x 3 * y 0 * y 1 * y 2) := by
      have hsum : ∀ (u v : Fin 4 → K),
          u 0 * v 1 * v 2 * v 3 + u 1 * v 0 * v 2 * v 3 +
          u 2 * v 0 * v 1 * v 3 + u 3 * v 0 * v 1 * v 2 =
          ∑ i : Fin 4, u i * ∏ j ∈ Finset.univ.erase i, v j := by
        intro u v
        have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
        have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
        have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
        have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
        simp [Fin.sum_univ_four, h0, h1, h2, h3, Finset.prod_insert,
          Finset.prod_singleton]
        ring
      have hleft :
        x (σ 0) * y (σ 1) * y (σ 2) * y (σ 3) + x (σ 1) * y (σ 0) * y (σ 2) * y (σ 3) +
        x (σ 2) * y (σ 0) * y (σ 1) * y (σ 3) + x (σ 3) * y (σ 0) * y (σ 1) * y (σ 2) =
        ∑ i, (x ∘ σ) i * ∏ j ∈ Finset.univ.erase i, (y ∘ σ) j := by
        simpa [Function.comp_apply] using hsum (x ∘ σ) (y ∘ σ)
      have hright :
        x 0 * y 1 * y 2 * y 3 + x 1 * y 0 * y 2 * y 3 + x 2 * y 0 * y 1 * y 3 +
        x 3 * y 0 * y 1 * y 2 = ∑ i, x i * ∏ j ∈ Finset.univ.erase i, y j := hsum x y
      rw [hleft, hright]
      rw [← Equiv.sum_comp σ.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      congr 1
      apply Finset.prod_equiv σ
      · intro a
        simp only [Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, _⟩
          constructor
          · intro hs
            exact h (by simpa using congrArg σ.symm hs)
          · trivial
        · rintro ⟨h, _⟩
          constructor
          · intro hs
            exact h (by simpa using congrArg σ hs)
          · trivial
      · intro a ha
        rfl
  have hpx : x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) = x 0 * x 1 * x 2 * x 3 := by
    have := Equiv.prod_comp σ x
    simpa [Fin.prod_univ_four, mul_assoc] using this
  have hpy : y (σ 0) * y (σ 1) * y (σ 2) * y (σ 3) = y 0 * y 1 * y 2 * y 3 := by
    have := Equiv.prod_comp σ y
    simpa [Fin.prod_univ_four, mul_assoc] using this
  simp only [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4,
    map_sub, map_add, map_mul, map_ofNat, MvPolynomial.eval_X]
  simp only [show (0 : Fin 8).val < 4 by decide, show (1 : Fin 8).val < 4 by decide,
    show (2 : Fin 8).val < 4 by decide, show (3 : Fin 8).val < 4 by decide,
    show ¬((4 : Fin 8).val < 4) by decide, show ¬((5 : Fin 8).val < 4) by decide,
    show ¬((6 : Fin 8).val < 4) by decide, show ¬((7 : Fin 8).val < 4) by decide,
    ↓reduceDIte]
  change (y (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) + y (σ 1) * x (σ 0) * x (σ 2) * x (σ 3) +
          y (σ 2) * x (σ 0) * x (σ 1) * x (σ 3) + y (σ 3) * x (σ 0) * x (σ 1) * x (σ 2)) *
         (x (σ 0) * y (σ 1) * y (σ 2) * y (σ 3) + x (σ 1) * y (σ 0) * y (σ 2) * y (σ 3) +
          x (σ 2) * y (σ 0) * y (σ 1) * y (σ 3) + x (σ 3) * y (σ 0) * y (σ 1) * y (σ 2)) -
         4 * x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) * y (σ 0) * y (σ 1) * y (σ 2) * y (σ 3) =
         (y 0 * x 1 * x 2 * x 3 + y 1 * x 0 * x 2 * x 3 +
          y 2 * x 0 * x 1 * x 3 + y 3 * x 0 * x 1 * x 2) *
         (x 0 * y 1 * y 2 * y 3 + x 1 * y 0 * y 2 * y 3 +
          x 2 * y 0 * y 1 * y 3 + x 3 * y 0 * y 1 * y 2) -
         4 * x 0 * x 1 * x 2 * x 3 * y 0 * y 1 * y 2 * y 3
  rw [ha, hb]
  calc _ = (y 0 * x 1 * x 2 * x 3 + y 1 * x 0 * x 2 * x 3 +
            y 2 * x 0 * x 1 * x 3 + y 3 * x 0 * x 1 * x 2) *
           (x 0 * y 1 * y 2 * y 3 + x 1 * y 0 * y 2 * y 3 +
            x 2 * y 0 * y 1 * y 3 + x 3 * y 0 * y 1 * y 2) -
           4 * (x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3)) * (y (σ 0) * y (σ 1) * y (σ 2) * y (σ 3)) := by ring
    _ = _ := by rw [hpx, hpy]; ring

/-- Case (1, 0) core obstruction: on `{x_0 = 0}`, no mixed linear form `m_x(x_1,x_2,x_3) + m_y(y_0..y_3)`
    can divide `F8|_{x_0 = 0}`! -/
lemma case10_mixed_impossible [Infinite K]
    (mx : Fin 3 → K) (my : Fin 4 → K)
    (hmx : ∃ i : Fin 3, mx i ≠ 0) (hmy : ∃ j : Fin 4, my j ≠ 0)
    (hvan : ∀ (x : Fin 4 → K) (y : Fin 4 → K),
      x 0 = 0 →
      (mx 0 * x 1 + mx 1 * x 2 + mx 2 * x 3 +
       my 0 * y 0 + my 1 * y 1 + my 2 * y 2 + my 3 * y 3 = 0) →
      MvPolynomial.eval (fun i : Fin 8 => if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩) (F8 K) = 0) :
    False := by
  -- Work in 7-variable ring `MvPolynomial (Fin 7) K` with `0..2 ↦ x1..x3`, `3..6 ↦ y0..y3`.
  -- `F8|_{x_0 = 0} = y0^2 * x1 * x2 * x3 * (x1 y2 y3 + x2 y1 y3 + x3 y1 y2)`.
  let c : Fin 7 → K := ![mx 0, mx 1, mx 2, my 0, my 1, my 2, my 3]
  rcases hmx with ⟨i0, hi0⟩
  rcases hmy with ⟨j0, hj0⟩
  let L : MvPolynomial (Fin 7) K := ∑ i : Fin 7, C (c i) * X i
  have hck : c ⟨i0.val, by omega⟩ ≠ 0 := by fin_cases i0 <;> simpa [c] using hi0
  have hL_prime : Prime L :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (by
      simpa [L] using linAff_irreducible c 0 ⟨i0.val, by omega⟩ hck)
  let h3_7 : MvPolynomial (Fin 7) K :=
    X 0 * X 5 * X 6 + X 1 * X 4 * X 6 + X 2 * X 4 * X 5
  let F7 : MvPolynomial (Fin 7) K := X 3 ^ 2 * X 0 * X 1 * X 2 * h3_7
  have hdvd : L ∣ F7 := by
    have h := linAff_dvd_of_eval_zero c 0 ⟨i0.val, by omega⟩ hck F7 (fun v hv => by
      let x : Fin 4 → K := ![0, v 0, v 1, v 2]
      let y : Fin 4 → K := ![v 3, v 4, v 5, v 6]
      have hv' : mx 0 * x 1 + mx 1 * x 2 + mx 2 * x 3 +
          my 0 * y 0 + my 1 * y 1 + my 2 * y 2 + my 3 * y 3 = 0 := by
        simpa [c, x, y, Fin.sum_univ_seven, add_assoc] using hv
      have hF0 := hvan x y rfl hv'
      have hF0' : (y 0 * x 1 * x 2 * x 3) * (x 1 * y 0 * y 2 * y 3 + x 2 * y 0 * y 1 * y 3 + x 3 * y 0 * y 1 * y 2) = 0 := by
        simpa [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4, x, y] using hF0
      have hF7_eq : MvPolynomial.eval v F7 =
          (y 0 * x 1 * x 2 * x 3) * (x 1 * y 0 * y 2 * y 3 + x 2 * y 0 * y 1 * y 3 + x 3 * y 0 * y 1 * y 2) := by
        simp [F7, h3_7, x, y]; ring
      rw [hF7_eq, hF0'])
    simpa [L] using h
  -- `L` cannot divide any single variable `X m` (since `L` has ≥ 2 nonzero coeffs: `i0` and `j0 + 3`):
  have hnot_var : ∀ m : Fin 7, ¬ (L ∣ X m) := by
    intro m ⟨r, hr⟩
    have hr_unit : IsUnit r := by
      have hXirr : Irreducible (X m : MvPolynomial (Fin 7) K) := (prime_X_mv K m).irreducible
      rcases hXirr.isUnit_or_isUnit hr with hLu | hru
      · exact absurd hLu hL_prime.not_unit
      · exact hru
    rcases mv_isUnit_iff_eq_C.mp hr_unit with ⟨a, ha0, ha⟩
    rw [ha] at hr
    -- Pick a coordinate `p ≠ m` with `c p ≠ 0`:
    have hp_ex : ∃ p : Fin 7, p ≠ m ∧ c p ≠ 0 := by
      by_cases hm : m = ⟨i0.val, by omega⟩
      · refine ⟨⟨j0.val + 3, by omega⟩, ?_, ?_⟩
        · rw [hm]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · fin_cases j0 <;> simpa [c] using hj0
      · exact ⟨⟨i0.val, by omega⟩, Ne.symm hm, hck⟩
    rcases hp_ex with ⟨p, hpm, hcp⟩
    have hc_eq := congrArg (fun f : MvPolynomial (Fin 7) K => f.coeff (Finsupp.single p 1)) hr
    have hlhs : (X m : MvPolynomial (Fin 7) K).coeff (Finsupp.single p 1) = 0 := by
      rw [MvPolynomial.coeff_X']
      have : Finsupp.single m 1 ≠ Finsupp.single p 1 := fun h => hpm (by
        have := congrArg (fun f => f m) h; simp [hpm] at this)
      simp [this]
    have hrhs : (L * C a).coeff (Finsupp.single p 1) = c p * a := by
      rw [mul_comm L (C a), MvPolynomial.coeff_C_mul]
      simp [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X', Finsupp.single_eq_single_iff, Finset.sum_ite_eq']
      ring
    rw [hlhs, hrhs] at hc_eq
    exact mul_ne_zero hcp ha0 hc_eq.symm
  -- Since `L` is prime and divides `X 3 ^ 2 * X 0 * X 1 * X 2 * h3_7`, `L` must divide `h3_7`:
  have hdvd_h3 : L ∣ h3_7 := by
    have h1 := hL_prime.dvd_or_dvd hdvd
    rcases h1 with h1 | hh3
    · exfalso
      rcases hL_prime.dvd_or_dvd h1 with h1 | h2
      · rcases hL_prime.dvd_or_dvd h1 with h1 | h1'
        · rcases hL_prime.dvd_or_dvd h1 with h3sq | h0
          · exact hnot_var 3 (hL_prime.dvd_of_dvd_pow h3sq)
          · exact hnot_var 0 h0
        · exact hnot_var 1 h1'
      · exact hnot_var 2 h2
    · exact hh3
  -- `h3_7` is just `h3Poly K` embedded in 7 variables (independent of `X 3`), so `L` dividing `h3_7`
  -- contradicts `h3_irreducible K`!
  -- Restrict `X 3 ↦ 0` to `MvPolynomial (Fin 6) K` (where `0..2 ↦ X 0..2`, `4..6 ↦ X 3..5`):
  let π6 : MvPolynomial (Fin 7) K →ₐ[K] MvPolynomial (Fin 6) K :=
    MvPolynomial.aeval fun m =>
      match m.val with
      | 0 => X 0
      | 1 => X 1
      | 2 => X 2
      | 3 => 0
      | 4 => X 3
      | 5 => X 4
      | _ => X 5
  have hπ6_h3 : π6 h3_7 = h3Poly K := by
    simp [π6, h3_7, h3Poly]
  have hπ6_L_dvd : π6 L ∣ h3Poly K := by
    rcases hdvd_h3 with ⟨q, hq⟩
    exact ⟨π6 q, by rw [← hπ6_h3, hq, map_mul]⟩
  -- `π6 L` has coeff `mx i0 ≠ 0` at `i0`, so `π6 L` is a nonzero degree-1 homogeneous polynomial!
  have hπ6_L_ne : π6 L ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MvPolynomial (Fin 6) K => f.coeff (Finsupp.single ⟨i0.val, by omega⟩ 1)) h0
    fin_cases i0 <;>
      simp [π6, L, c, Fin.sum_univ_seven, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc <;>
      exact hi0 hc
  have hπ6_L_hom1 : (π6 L).IsHomogeneous 1 := by
    have hX : ∀ m : Fin 7, (π6 (X m)).IsHomogeneous 1 := fun m => by
      fin_cases m <;> simp [π6, MvPolynomial.isHomogeneous_X, MvPolynomial.isHomogeneous_zero]
    have hC : ∀ a : K, π6 (C a) = C a := fun a => by simp [π6]
    have hsum : π6 L = ∑ m : Fin 7, C (c m) * π6 (X m) := by
      simp [L, map_sum, map_mul, hC]
    rw [hsum]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ => (hX m).C_mul _
  have hπ6_L_deg : (π6 L).totalDegree = 1 := hπ6_L_hom1.totalDegree hπ6_L_ne
  rcases hπ6_L_dvd with ⟨r, hr⟩
  rcases (h3_irreducible K).isUnit_or_isUnit hr with hLu | hru
  · rcases mv_isUnit_iff_eq_C.mp hLu with ⟨a, _, ha⟩
    rw [ha, MvPolynomial.totalDegree_C] at hπ6_L_deg; omega
  · rcases mv_isUnit_iff_eq_C.mp hru with ⟨a, _, ha⟩
    have hX0 : (X 0 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 0
    have hX1 : (X 1 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 1
    have hX2 : (X 2 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 2
    have hX3 : (X 3 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 3
    have hX4 : (X 4 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 4
    have hX5 : (X 5 : MvPolynomial (Fin 6) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K 5
    have hh3_hom : (h3Poly K).IsHomogeneous 3 := by
      simpa [h3Poly, add_assoc] using
        (((hX0.mul hX4).mul hX5).add (((hX1.mul hX3).mul hX5).add ((hX2.mul hX3).mul hX4)))
    have hh3_deg : (h3Poly K).totalDegree = 3 := hh3_hom.totalDegree (h3_irreducible K).ne_zero
    have hle : (h3Poly K).totalDegree ≤ 1 := by
      rw [hr, ha]
      calc (π6 L * C a).totalDegree ≤ (π6 L).totalDegree + (C a : MvPolynomial (Fin 6) K).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = 1 := by simp [hπ6_L_deg]
    omega

end

end Perm4S2
