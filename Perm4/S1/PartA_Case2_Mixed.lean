import Mathlib
import Perm4.S1.PartA_Case1_V4
import Perm4.S2.Irreducibility

open Matrix BigOperators MvPolynomial

namespace Perm4TheoremC

section PartA_Case2_Mixed

noncomputable section

variable {K : Type*} [Field K]

/-! ### 1. Evaluation maps on `K[x₀, x₁, x₂, y₀, y₁, y₂]` -/

def evalX0 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 3 => X 0
    | 4 => X 1
    | 5 => X 2
    | _ => 0

def evalY0 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 0 => X 0
    | 1 => X 1
    | 2 => X 2
    | _ => 0

/-- Kill `(x_i, y_i)` and map the remaining two pairs onto `R4 K` so that
    `wV4 K i ↦ Perm4S2.qPoly K = X 1 * X 0 + X 2 * X 3`. -/
def evalI0 (K : Type*) [CommRing K] (i : Fin 3) :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 4) K :=
  match i with
  | 0 => MvPolynomial.aeval fun m =>
      match m.val with
      | 1 => X 1
      | 2 => X 2
      | 4 => X 3
      | 5 => X 0
      | _ => 0
  | 1 => MvPolynomial.aeval fun m =>
      match m.val with
      | 0 => X 1
      | 2 => X 2
      | 3 => X 3
      | 5 => X 0
      | _ => 0
  | 2 => MvPolynomial.aeval fun m =>
      match m.val with
      | 0 => X 1
      | 1 => X 2
      | 3 => X 3
      | 4 => X 0
      | _ => 0

/-- Map `R4 K → K[s, t, u]` killing `Perm4S2.qPoly K = X 1 * X 0 + X 2 * X 3`. -/
def evalQZero (K : Type*) [CommRing K] :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 0 => -(X 1 * X 2)
    | 1 => X 0
    | 2 => X 1
    | _ => X 0 * X 2

lemma evalQZero_qPoly : evalQZero K (Perm4S2.qPoly K) = 0 := by
  simp [evalQZero, Perm4S2.qPoly]
  ring

lemma evalX0_wV4 (r : Fin 3) : evalX0 K (wV4 K r) = 0 := by
  fin_cases r <;> simp [evalX0, wV4]

lemma evalY0_wV4 (r : Fin 3) : evalY0 K (wV4 K r) = 0 := by
  fin_cases r <;> simp [evalY0, wV4]

lemma evalI0_wV4 (i r : Fin 3) :
    evalI0 K i (wV4 K r) = if r = i then Perm4S2.qPoly K else 0 := by
  fin_cases i <;> fin_cases r <;> simp [evalI0, wV4, Perm4S2.qPoly]

lemma evalX0_monomial_xdeg_pos (d : Fin 6 →₀ ℕ) (c : K) (hx : xdeg6 d ≠ 0) :
    evalX0 K (monomial d c) = 0 := by
  rw [evalX0, MvPolynomial.aeval_monomial, Finsupp.prod]
  have hmem : ∃ m ∈ d.support, m.val < 3 := by
    by_contra h
    push Not at h
    have h0 : d 0 = 0 := by
      by_contra hne
      have := h 0 (Finsupp.mem_support_iff.mpr hne); omega
    have h1 : d 1 = 0 := by
      by_contra hne
      have := h 1 (Finsupp.mem_support_iff.mpr hne); omega
    have h2 : d 2 = 0 := by
      by_contra hne
      have := h 2 (Finsupp.mem_support_iff.mpr hne); omega
    exact hx (by unfold xdeg6; omega)
  rcases hmem with ⟨m, hm, hmlt⟩
  have hzero : (match m.val with | 3 => (X 0 : MvPolynomial (Fin 3) K) | 4 => X 1 | 5 => X 2 | _ => 0) ^ d m = 0 := by
    have hdm : d m ≠ 0 := Finsupp.mem_support_iff.mp hm
    fin_cases m <;> simp_all [zero_pow]
  have hprod0 : ∏ i ∈ d.support,
      (match i.val with | 3 => (X 0 : MvPolynomial (Fin 3) K) | 4 => X 1 | 5 => X 2 | _ => 0) ^ d i = 0 :=
    Finset.prod_eq_zero hm hzero
  simpa [evalX0, hprod0]

lemma evalY0_monomial_ydeg_pos (d : Fin 6 →₀ ℕ) (c : K) (hy : ydeg6 d ≠ 0) :
    evalY0 K (monomial d c) = 0 := by
  rw [evalY0, MvPolynomial.aeval_monomial, Finsupp.prod]
  have hmem : ∃ m ∈ d.support, 3 ≤ m.val := by
    by_contra h
    push Not at h
    have h3 : d 3 = 0 := by
      by_contra hne
      have := h 3 (Finsupp.mem_support_iff.mpr hne); omega
    have h4 : d 4 = 0 := by
      by_contra hne
      have := h 4 (Finsupp.mem_support_iff.mpr hne); omega
    have h5 : d 5 = 0 := by
      by_contra hne
      have := h 5 (Finsupp.mem_support_iff.mpr hne); omega
    exact hy (by unfold ydeg6; omega)
  rcases hmem with ⟨m, hm, hmge⟩
  have hzero : (match m.val with | 0 => (X 0 : MvPolynomial (Fin 3) K) | 1 => X 1 | 2 => X 2 | _ => 0) ^ d m = 0 := by
    have hdm : d m ≠ 0 := Finsupp.mem_support_iff.mp hm
    fin_cases m <;> simp_all [zero_pow]
  have hprod0 : ∏ i ∈ d.support,
      (match i.val with | 0 => (X 0 : MvPolynomial (Fin 3) K) | 1 => X 1 | 2 => X 2 | _ => 0) ^ d i = 0 :=
    Finset.prod_eq_zero hm hzero
  simpa [evalY0, hprod0]

lemma coeff_eq_zero_of_evalX0_eq_zero {q : MvPolynomial (Fin 6) K}
    (hq : evalX0 K q = 0) {d : Fin 6 →₀ ℕ} (hx : xdeg6 d = 0) :
    q.coeff d = 0 := by
  have hd0 : d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 := by unfold xdeg6 at hx; omega
  let e : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (d 3) + Finsupp.single 1 (d 4) + Finsupp.single 2 (d 5)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff e) hq
  rw [q.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
  have hterm : ∀ m ∈ q.support, (evalX0 K (monomial m (q.coeff m))).coeff e =
      if m = d then q.coeff d else 0 := by
    intro m _
    by_cases hmx : xdeg6 m = 0
    · have hm0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by unfold xdeg6 at hmx; omega
      have hmon : evalX0 K (monomial m (q.coeff m)) =
          monomial (Finsupp.single 0 (m 3) + Finsupp.single 1 (m 4) + Finsupp.single 2 (m 5)) (q.coeff m) := by
        rw [evalX0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod : m.prod (fun i k =>
            (match i.val with | 3 => (X 0 : MvPolynomial (Fin 3) K) | 4 => X 1 | 5 => X 2 | _ => 0) ^ k) =
            X 0 ^ m 3 * X 1 ^ m 4 * X 2 ^ m 5 := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_six]
          simp [hm0.1, hm0.2.1, hm0.2.2, mul_assoc]
        rw [hprod]
        simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          Finsupp.smul_single, smul_eq_mul]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 3) (m 3) + Finsupp.single 1 (m 4) + Finsupp.single 2 (m 5) = e) ↔ m = d := by
        constructor
        · intro heq
          ext i
          fin_cases i
          · exact hm0.1.trans hd0.1.symm
          · exact hm0.2.1.trans hd0.2.1.symm
          · exact hm0.2.2.trans hd0.2.2.symm
          · simpa [e] using congrArg (fun f => f 0) heq
          · simpa [e] using congrArg (fun f => f 1) heq
          · simpa [e] using congrArg (fun f => f 2) heq
        · rintro rfl; rfl
      by_cases hmd : m = d
      · subst hmd; simp [hiff]
      · have : ¬ (Finsupp.single (0 : Fin 3) (m 3) + Finsupp.single 1 (m 4) + Finsupp.single 2 (m 5) = e) :=
          mt hiff.mp hmd
        simp [hmd, this]
    · rw [evalX0_monomial_xdeg_pos m (q.coeff m) hmx, MvPolynomial.coeff_zero]
      have hmd : m ≠ d := fun h => hmx (h ▸ hx)
      simp [hmd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  by_cases hd : d ∈ q.support
  · simpa [hd] using hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd

lemma coeff_eq_zero_of_evalY0_eq_zero {q : MvPolynomial (Fin 6) K}
    (hq : evalY0 K q = 0) {d : Fin 6 →₀ ℕ} (hy : ydeg6 d = 0) :
    q.coeff d = 0 := by
  have hd0 : d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 0 := by unfold ydeg6 at hy; omega
  let e : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff e) hq
  rw [q.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
  have hterm : ∀ m ∈ q.support, (evalY0 K (monomial m (q.coeff m))).coeff e =
      if m = d then q.coeff d else 0 := by
    intro m _
    by_cases hmy : ydeg6 m = 0
    · have hm0 : m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by unfold ydeg6 at hmy; omega
      have hmon : evalY0 K (monomial m (q.coeff m)) =
          monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2)) (q.coeff m) := by
        rw [evalY0, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod : m.prod (fun i k =>
            (match i.val with | 0 => (X 0 : MvPolynomial (Fin 3) K) | 1 => X 1 | 2 => X 2 | _ => 0) ^ k) =
            X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_six]
          simp [hm0.1, hm0.2.1, hm0.2.2, mul_assoc]
        rw [hprod]
        simp only [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
          Finsupp.smul_single, smul_eq_mul]
      rw [hmon, MvPolynomial.coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) = e) ↔ m = d := by
        constructor
        · intro heq
          ext i
          fin_cases i
          · simpa [e] using congrArg (fun f => f 0) heq
          · simpa [e] using congrArg (fun f => f 1) heq
          · simpa [e] using congrArg (fun f => f 2) heq
          · exact hm0.1.trans hd0.1.symm
          · exact hm0.2.1.trans hd0.2.1.symm
          · exact hm0.2.2.trans hd0.2.2.symm
        · rintro rfl; rfl
      by_cases hmd : m = d
      · subst hmd; simp [hiff]
      · have : ¬ (Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) = e) :=
          mt hiff.mp hmd
        simp [hmd, this]
    · rw [evalY0_monomial_ydeg_pos m (q.coeff m) hmy, MvPolynomial.coeff_zero]
      have hmd : m ≠ d := fun h => hmy (h ▸ hy)
      simp [hmd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
  by_cases hd : d ∈ q.support
  · simpa [hd] using hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd

/-! ### 2. Radicality of `(w₀, w₁, w₂)` in degrees 2 and 3 -/

lemma monomial_deg6 (a0 a1 a2 b0 b1 b2 : ℕ) (c : K) :
    monomial (deg6 a0 a1 a2 b0 b1 b2) c =
      C c * X 0 ^ a0 * X 1 ^ a1 * X 2 ^ a2 * X 3 ^ b0 * X 4 ^ b1 * X 5 ^ b2 := by
  simp only [deg6, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    Finsupp.smul_single, smul_eq_mul]

lemma deg6_eq_iff {a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2' : ℕ} :
    deg6 a0 a1 a2 b0 b1 b2 = deg6 a0' a1' a2' b0' b1' b2' ↔
      a0 = a0' ∧ a1 = a1' ∧ a2 = a2' ∧ b0 = b0' ∧ b1 = b1' ∧ b2 = b2' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [deg6] using congrArg (fun f => f 0) h
    · simpa [deg6] using congrArg (fun f => f 1) h
    · simpa [deg6] using congrArg (fun f => f 2) h
    · simpa [deg6] using congrArg (fun f => f 3) h
    · simpa [deg6] using congrArg (fun f => f 4) h
    · simpa [deg6] using congrArg (fun f => f 5) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

lemma degree_eq_weight_one' {σ : Type*} (d : σ →₀ ℕ) :
    d.degree = Finsupp.weight 1 d := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

def d3 (e0 e1 e2 : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e0 + Finsupp.single 1 e1 + Finsupp.single 2 e2

lemma d3_eq_iff {a0 a1 a2 b0 b1 b2 : ℕ} :
    d3 a0 a1 a2 = d3 b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [d3] using congrArg (fun f => f 0) h
    · simpa [d3] using congrArg (fun f => f 1) h
    · simpa [d3] using congrArg (fun f => f 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma monomial_d3 (e0 e1 e2 : ℕ) (c : K) :
    monomial (d3 e0 e1 e2) c =
      C c * X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 := by
  simp only [d3, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    Finsupp.smul_single, smul_eq_mul]

lemma coeff_monomial_of_coeff_zero {q : MvPolynomial (Fin 6) K} {d e : Fin 6 →₀ ℕ}
    (hqd : q.coeff d = 0) : (monomial e (q.coeff e)).coeff d = 0 := by
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · subst h; exact hqd
  · rfl

/-- Degree-2 radicality: a homogeneous degree-2 polynomial in `P_x ∩ P_y ∩ P_0 ∩ P_1 ∩ P_2`
    is a `K`-linear combination of `wV4 K 0, wV4 K 1, wV4 K 2`. -/
theorem radical_wV4_deg2 {q : MvPolynomial (Fin 6) K}
    (hq2 : q.IsHomogeneous 2)
    (hx0 : evalX0 K q = 0) (hy0 : evalY0 K q = 0)
    (hI : ∀ i : Fin 3, Perm4S2.qPoly K ∣ evalI0 K i q) :
    ∃ c : Fin 3 → K, q = ∑ r : Fin 3, C (c r) * wV4 K r := by
  set c00 := q.coeff (deg6 1 0 0 1 0 0)
  set c01 := q.coeff (deg6 1 0 0 0 1 0)
  set c02 := q.coeff (deg6 1 0 0 0 0 1)
  set c10 := q.coeff (deg6 0 1 0 1 0 0)
  set c11 := q.coeff (deg6 0 1 0 0 1 0)
  set c12 := q.coeff (deg6 0 1 0 0 0 1)
  set c20 := q.coeff (deg6 0 0 1 1 0 0)
  set c21 := q.coeff (deg6 0 0 1 0 1 0)
  set c22 := q.coeff (deg6 0 0 1 0 0 1)
  have hq_exp : q =
      C c00 * X 0 * X 3 + C c01 * X 0 * X 4 + C c02 * X 0 * X 5 +
      C c10 * X 1 * X 3 + C c11 * X 1 * X 4 + C c12 * X 1 * X 5 +
      C c20 * X 2 * X 3 + C c21 * X 2 * X 4 + C c22 * X 2 * X 5 := by
    ext d
    have hdeg_eq : (∑ m : Fin 6, d m) = d.degree := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ d.support) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
    by_cases hmem : d ∈ q.support
    · have hd2 : d.degree = 2 := by
        rw [degree_eq_weight_one']
        exact hq2 (MvPolynomial.mem_support_iff.mp hmem)
      have hxne : xdeg6 d ≠ 0 := fun h =>
        MvPolynomial.mem_support_iff.mp hmem (coeff_eq_zero_of_evalX0_eq_zero hx0 h)
      have hyne : ydeg6 d ≠ 0 := fun h =>
        MvPolynomial.mem_support_iff.mp hmem (coeff_eq_zero_of_evalY0_eq_zero hy0 h)
      have hxy := degree_eq_xdeg_add_ydeg d
      have hx1 : xdeg6 d = 1 := by omega
      have hy1 : ydeg6 d = 1 := by omega
      have hx_cases : (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
          (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by unfold xdeg6 at hx1; omega
      have hy_cases : (d 3 = 1 ∧ d 4 = 0 ∧ d 5 = 0) ∨ (d 3 = 0 ∧ d 4 = 1 ∧ d 5 = 0) ∨
          (d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 1) := by unfold ydeg6 at hy1; omega
      have hrewrite :
          C c00 * X 0 * X 3 + C c01 * X 0 * X 4 + C c02 * X 0 * X 5 +
          C c10 * X 1 * X 3 + C c11 * X 1 * X 4 + C c12 * X 1 * X 5 +
          C c20 * X 2 * X 3 + C c21 * X 2 * X 4 + C c22 * X 2 * X 5 =
          monomial (deg6 1 0 0 1 0 0) c00 + monomial (deg6 1 0 0 0 1 0) c01 +
          monomial (deg6 1 0 0 0 0 1) c02 + monomial (deg6 0 1 0 1 0 0) c10 +
          monomial (deg6 0 1 0 0 1 0) c11 + monomial (deg6 0 1 0 0 0 1) c12 +
          monomial (deg6 0 0 1 1 0 0) c20 + monomial (deg6 0 0 1 0 1 0) c21 +
          monomial (deg6 0 0 1 0 0 1) c22 := by
        simp [monomial_deg6]
      rw [hrewrite]
      rcases hx_cases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        rcases hy_cases with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
        · have hd_eq : d = deg6 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := by
            ext m; fin_cases m <;> simp [deg6]
          rw [h0, h1, h2, h3, h4, h5] at hd_eq
          rw [hd_eq]
          simp [deg6_eq_iff, c00, c01, c02, c10, c11, c12, c20, c21, c22]
    · have hqd0 : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hqd0]
      have hrewrite :
          C c00 * X 0 * X 3 + C c01 * X 0 * X 4 + C c02 * X 0 * X 5 +
          C c10 * X 1 * X 3 + C c11 * X 1 * X 4 + C c12 * X 1 * X 5 +
          C c20 * X 2 * X 3 + C c21 * X 2 * X 4 + C c22 * X 2 * X 5 =
          monomial (deg6 1 0 0 1 0 0) c00 + monomial (deg6 1 0 0 0 1 0) c01 +
          monomial (deg6 1 0 0 0 0 1) c02 + monomial (deg6 0 1 0 1 0 0) c10 +
          monomial (deg6 0 1 0 0 1 0) c11 + monomial (deg6 0 1 0 0 0 1) c12 +
          monomial (deg6 0 0 1 1 0 0) c20 + monomial (deg6 0 0 1 0 1 0) c21 +
          monomial (deg6 0 0 1 0 0 1) c22 := by
        simp [monomial_deg6]
      rw [hrewrite]
      simp only [MvPolynomial.coeff_add, c00, c01, c02, c10, c11, c12, c20, c21, c22,
        coeff_monomial_of_coeff_zero hqd0, add_zero]
  have hphi : ∀ i : Fin 3, evalQZero K (evalI0 K i q) = 0 := by
    intro i
    rcases hI i with ⟨r, hr⟩
    rw [hr, map_mul, evalQZero_qPoly, zero_mul]
  have h0 := hphi 0
  have h1 := hphi 1
  have h2 := hphi 2
  rw [hq_exp] at h0 h1 h2
  have h0' : monomial (d3 2 0 1) c11 +
      monomial (d3 0 2 1) (-c22) +
      monomial (d3 1 1 1) (c21 - c12) = 0 := by
    rw [← h0]; simp [evalI0, evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]; ring
  have h1' : monomial (d3 2 0 1) c00 +
      monomial (d3 0 2 1) (-c22) +
      monomial (d3 1 1 1) (c20 - c02) = 0 := by
    rw [← h1]; simp [evalI0, evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]; ring
  have h2' : monomial (d3 2 0 1) c00 +
      monomial (d3 0 2 1) (-c11) +
      monomial (d3 1 1 1) (c10 - c01) = 0 := by
    rw [← h2]; simp [evalI0, evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]; ring
  have hc00 : c00 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 0 1)) h1'
  have hc11 : c11 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 0 1)) h0'
  have hc22 : c22 = 0 := neg_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 0 2 1)) h0')
  have hc21 : c21 = c12 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 1 1)) h0')
  have hc20 : c20 = c02 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 1 1)) h1')
  have hc10 : c10 = c01 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 1 1)) h2')
  refine ⟨![c12, c02, c01], ?_⟩
  rw [hq_exp, hc00, hc11, hc22, hc21, hc20, hc10]
  simp [Fin.sum_univ_three, wV4]
  ring

lemma evalI0_0_monomial (a0 a1 a2 b0 b1 b2 : ℕ) (c : K) :
    evalI0 K 0 (monomial (deg6 a0 a1 a2 b0 b1 b2) c) =
      if a0 = 0 ∧ b0 = 0 then C c * X 1 ^ a1 * X 2 ^ a2 * X 3 ^ b1 * X 0 ^ b2 else 0 := by
  rw [monomial_deg6]
  have hX0 : evalI0 K 0 (X 0) = 0 := by simp [evalI0]
  have hX1 : evalI0 K 0 (X 1) = X 1 := by simp [evalI0]
  have hX2 : evalI0 K 0 (X 2) = X 2 := by simp [evalI0]
  have hX3 : evalI0 K 0 (X 3) = 0 := by simp [evalI0]
  have hX4 : evalI0 K 0 (X 4) = X 3 := by simp [evalI0]
  have hX5 : evalI0 K 0 (X 5) = X 0 := by simp [evalI0]
  have hC : evalI0 K 0 (C c) = C c := by simp [evalI0]
  simp only [map_mul, map_pow, hX0, hX1, hX2, hX3, hX4, hX5, hC]
  by_cases ha : a0 = 0 <;> by_cases hb : b0 = 0 <;> simp [ha, hb, zero_pow]

lemma evalI0_1_monomial (a0 a1 a2 b0 b1 b2 : ℕ) (c : K) :
    evalI0 K 1 (monomial (deg6 a0 a1 a2 b0 b1 b2) c) =
      if a1 = 0 ∧ b1 = 0 then C c * X 1 ^ a0 * X 2 ^ a2 * X 3 ^ b0 * X 0 ^ b2 else 0 := by
  rw [monomial_deg6]
  have hX0 : evalI0 K 1 (X 0) = X 1 := by simp [evalI0]
  have hX1 : evalI0 K 1 (X 1) = 0 := by simp [evalI0]
  have hX2 : evalI0 K 1 (X 2) = X 2 := by simp [evalI0]
  have hX3 : evalI0 K 1 (X 3) = X 3 := by simp [evalI0]
  have hX4 : evalI0 K 1 (X 4) = 0 := by simp [evalI0]
  have hX5 : evalI0 K 1 (X 5) = X 0 := by simp [evalI0]
  have hC : evalI0 K 1 (C c) = C c := by simp [evalI0]
  simp only [map_mul, map_pow, hX0, hX1, hX2, hX3, hX4, hX5, hC]
  by_cases ha : a1 = 0 <;> by_cases hb : b1 = 0 <;> simp [ha, hb, zero_pow]

lemma evalI0_2_monomial (a0 a1 a2 b0 b1 b2 : ℕ) (c : K) :
    evalI0 K 2 (monomial (deg6 a0 a1 a2 b0 b1 b2) c) =
      if a2 = 0 ∧ b2 = 0 then C c * X 1 ^ a0 * X 2 ^ a1 * X 3 ^ b0 * X 0 ^ b1 else 0 := by
  rw [monomial_deg6]
  have hX0 : evalI0 K 2 (X 0) = X 1 := by simp [evalI0]
  have hX1 : evalI0 K 2 (X 1) = X 2 := by simp [evalI0]
  have hX2 : evalI0 K 2 (X 2) = 0 := by simp [evalI0]
  have hX3 : evalI0 K 2 (X 3) = X 3 := by simp [evalI0]
  have hX4 : evalI0 K 2 (X 4) = X 0 := by simp [evalI0]
  have hX5 : evalI0 K 2 (X 5) = 0 := by simp [evalI0]
  have hC : evalI0 K 2 (C c) = C c := by simp [evalI0]
  simp only [map_mul, map_pow, hX0, hX1, hX2, hX3, hX4, hX5, hC]
  by_cases ha : a2 = 0 <;> by_cases hb : b2 = 0 <;> simp [ha, hb, zero_pow]

set_option maxHeartbeats 600000 in
/-- Degree-3 radicality: for `(2 : K) ≠ 0`, a homogeneous degree-3 polynomial in
    `P_x ∩ P_y ∩ P_0 ∩ P_1 ∩ P_2` lies in the ideal `(wV4 K 0, wV4 K 1, wV4 K 2)`
    with degree-1 homogeneous coefficients. -/
theorem radical_wV4_deg3 (h2 : (2 : K) ≠ 0) {q : MvPolynomial (Fin 6) K}
    (hq3 : q.IsHomogeneous 3)
    (hx0 : evalX0 K q = 0) (hy0 : evalY0 K q = 0)
    (hI : ∀ i : Fin 3, Perm4S2.qPoly K ∣ evalI0 K i q) :
    ∃ g : Fin 3 → MvPolynomial (Fin 6) K,
      (∀ r, (g r).IsHomogeneous 1) ∧ q = g ⬝ᵥ wV4 K := by
  -- Bidegree (2, 1) coefficients:
  set a000 := q.coeff (deg6 2 0 0 1 0 0)
  set a001 := q.coeff (deg6 2 0 0 0 1 0)
  set a002 := q.coeff (deg6 2 0 0 0 0 1)
  set a110 := q.coeff (deg6 0 2 0 1 0 0)
  set a111 := q.coeff (deg6 0 2 0 0 1 0)
  set a112 := q.coeff (deg6 0 2 0 0 0 1)
  set a220 := q.coeff (deg6 0 0 2 1 0 0)
  set a221 := q.coeff (deg6 0 0 2 0 1 0)
  set a222 := q.coeff (deg6 0 0 2 0 0 1)
  set a010 := q.coeff (deg6 1 1 0 1 0 0)
  set a011 := q.coeff (deg6 1 1 0 0 1 0)
  set a012 := q.coeff (deg6 1 1 0 0 0 1)
  set a020 := q.coeff (deg6 1 0 1 1 0 0)
  set a021 := q.coeff (deg6 1 0 1 0 1 0)
  set a022 := q.coeff (deg6 1 0 1 0 0 1)
  set a120 := q.coeff (deg6 0 1 1 1 0 0)
  set a121 := q.coeff (deg6 0 1 1 0 1 0)
  set a122 := q.coeff (deg6 0 1 1 0 0 1)
  -- Bidegree (1, 2) coefficients:
  set b000 := q.coeff (deg6 1 0 0 2 0 0)
  set b011 := q.coeff (deg6 1 0 0 0 2 0)
  set b022 := q.coeff (deg6 1 0 0 0 0 2)
  set b001 := q.coeff (deg6 1 0 0 1 1 0)
  set b002 := q.coeff (deg6 1 0 0 1 0 1)
  set b012 := q.coeff (deg6 1 0 0 0 1 1)
  set b100 := q.coeff (deg6 0 1 0 2 0 0)
  set b111 := q.coeff (deg6 0 1 0 0 2 0)
  set b122 := q.coeff (deg6 0 1 0 0 0 2)
  set b101 := q.coeff (deg6 0 1 0 1 1 0)
  set b102 := q.coeff (deg6 0 1 0 1 0 1)
  set b112 := q.coeff (deg6 0 1 0 0 1 1)
  set b200 := q.coeff (deg6 0 0 1 2 0 0)
  set b211 := q.coeff (deg6 0 0 1 0 2 0)
  set b222 := q.coeff (deg6 0 0 1 0 0 2)
  set b201 := q.coeff (deg6 0 0 1 1 1 0)
  set b202 := q.coeff (deg6 0 0 1 1 0 1)
  set b212 := q.coeff (deg6 0 0 1 0 1 1)
  -- Build the 36-monomial expansion of q split into bidegree (2,1) and (1,2):
  let q_21 : MvPolynomial (Fin 6) K :=
    monomial (deg6 2 0 0 1 0 0) a000 + monomial (deg6 2 0 0 0 1 0) a001 +
    monomial (deg6 2 0 0 0 0 1) a002 + monomial (deg6 0 2 0 1 0 0) a110 +
    monomial (deg6 0 2 0 0 1 0) a111 + monomial (deg6 0 2 0 0 0 1) a112 +
    monomial (deg6 0 0 2 1 0 0) a220 + monomial (deg6 0 0 2 0 1 0) a221 +
    monomial (deg6 0 0 2 0 0 1) a222 + monomial (deg6 1 1 0 1 0 0) a010 +
    monomial (deg6 1 1 0 0 1 0) a011 + monomial (deg6 1 1 0 0 0 1) a012 +
    monomial (deg6 1 0 1 1 0 0) a020 + monomial (deg6 1 0 1 0 1 0) a021 +
    monomial (deg6 1 0 1 0 0 1) a022 + monomial (deg6 0 1 1 1 0 0) a120 +
    monomial (deg6 0 1 1 0 1 0) a121 + monomial (deg6 0 1 1 0 0 1) a122
  let q_12 : MvPolynomial (Fin 6) K :=
    monomial (deg6 1 0 0 2 0 0) b000 + monomial (deg6 1 0 0 0 2 0) b011 +
    monomial (deg6 1 0 0 0 0 2) b022 + monomial (deg6 1 0 0 1 1 0) b001 +
    monomial (deg6 1 0 0 1 0 1) b002 + monomial (deg6 1 0 0 0 1 1) b012 +
    monomial (deg6 0 1 0 2 0 0) b100 + monomial (deg6 0 1 0 0 2 0) b111 +
    monomial (deg6 0 1 0 0 0 2) b122 + monomial (deg6 0 1 0 1 1 0) b101 +
    monomial (deg6 0 1 0 1 0 1) b102 + monomial (deg6 0 1 0 0 1 1) b112 +
    monomial (deg6 0 0 1 2 0 0) b200 + monomial (deg6 0 0 1 0 2 0) b211 +
    monomial (deg6 0 0 1 0 0 2) b222 + monomial (deg6 0 0 1 1 1 0) b201 +
    monomial (deg6 0 0 1 1 0 1) b202 + monomial (deg6 0 0 1 0 1 1) b212
  let q_mon : MvPolynomial (Fin 6) K := q_21 + q_12
  have hq_eq : q = q_mon := by
    ext d
    by_cases hmem : d ∈ q.support
    · have hd3 : d.degree = 3 := by
        rw [degree_eq_weight_one']
        exact hq3 (MvPolynomial.mem_support_iff.mp hmem)
      have hxne : xdeg6 d ≠ 0 := fun h =>
        MvPolynomial.mem_support_iff.mp hmem (coeff_eq_zero_of_evalX0_eq_zero hx0 h)
      have hyne : ydeg6 d ≠ 0 := fun h =>
        MvPolynomial.mem_support_iff.mp hmem (coeff_eq_zero_of_evalY0_eq_zero hy0 h)
      have hxy := degree_eq_xdeg_add_ydeg d
      have hcases : (xdeg6 d = 2 ∧ ydeg6 d = 1) ∨ (xdeg6 d = 1 ∧ ydeg6 d = 2) := by omega
      have hd_eq : d = deg6 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := by
        ext m; fin_cases m <;> simp [deg6]
      rcases hcases with ⟨hx2, hy1⟩ | ⟨hx1, hy2⟩
      · have hxc : (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
            (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
            (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) := by
          unfold xdeg6 at hx2; omega
        have hyc : (d 3 = 1 ∧ d 4 = 0 ∧ d 5 = 0) ∨ (d 3 = 0 ∧ d 4 = 1 ∧ d 5 = 0) ∨
            (d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 1) := by
          unfold ydeg6 at hy1; omega
        rcases hxc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
            ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          rcases hyc with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
          · rw [h0, h1, h2, h3, h4, h5] at hd_eq
            rw [hd_eq]
            simp only [q_mon, q_21, q_12, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, deg6_eq_iff,
              Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add,
              a000, a001, a002, a110, a111, a112, a220, a221, a222,
              a010, a011, a012, a020, a021, a022, a120, a121, a122]
      · have hxc : (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
            (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by
          unfold xdeg6 at hx1; omega
        have hyc : (d 3 = 2 ∧ d 4 = 0 ∧ d 5 = 0) ∨ (d 3 = 0 ∧ d 4 = 2 ∧ d 5 = 0) ∨
            (d 3 = 0 ∧ d 4 = 0 ∧ d 5 = 2) ∨ (d 3 = 1 ∧ d 4 = 1 ∧ d 5 = 0) ∨
            (d 3 = 1 ∧ d 4 = 0 ∧ d 5 = 1) ∨ (d 3 = 0 ∧ d 4 = 1 ∧ d 5 = 1) := by
          unfold ydeg6 at hy2; omega
        rcases hxc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          rcases hyc with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ |
            ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
          · rw [h0, h1, h2, h3, h4, h5] at hd_eq
            rw [hd_eq]
            simp only [q_mon, q_21, q_12, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, deg6_eq_iff,
              Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add,
              b000, b011, b022, b001, b002, b012,
              b100, b111, b122, b101, b102, b112,
              b200, b211, b222, b201, b202, b212]
    · have hqd0 : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hqd0]
      simp only [q_mon, q_21, q_12, MvPolynomial.coeff_add,
        a000, a001, a002, a110, a111, a112, a220, a221, a222,
        a010, a011, a012, a020, a021, a022, a120, a121, a122,
        b000, b011, b022, b001, b002, b012,
        b100, b111, b122, b101, b102, b112,
        b200, b211, b222, b201, b202, b212,
        coeff_monomial_of_coeff_zero hqd0, add_zero]
  have hphi : ∀ i : Fin 3, evalQZero K (evalI0 K i q) = 0 := by
    intro i
    rcases hI i with ⟨r, hr⟩
    rw [hr, map_mul, evalQZero_qPoly, zero_mul]
  have h0 := hphi 0
  have h1 := hphi 1
  have h2_eq := hphi 2
  rw [hq_eq] at h0 h1 h2_eq
  -- Extract the 8 coefficient equations from each of φ 0, φ 1, φ 2:
  have h0' :
      monomial (d3 3 0 1) a111 +
      monomial (d3 0 3 1) (-a222) +
      monomial (d3 2 1 1) (a121 - a112) +
      monomial (d3 1 2 1) (a221 - a122) +
      monomial (d3 3 0 2) b111 +
      monomial (d3 0 3 2) b222 +
      monomial (d3 2 1 2) (b211 - b112) +
      monomial (d3 1 2 2) (b122 - b212) = 0 := by
    rw [← h0]
    have hI0 : evalI0 K 0 q_mon =
        (C a111 * X 1 ^ 2 * X 3 + C a112 * X 1 ^ 2 * X 0 +
         C a221 * X 2 ^ 2 * X 3 + C a222 * X 2 ^ 2 * X 0 +
         C a121 * X 1 * X 2 * X 3 + C a122 * X 1 * X 2 * X 0) +
        (C b111 * X 1 * X 3 ^ 2 + C b122 * X 1 * X 0 ^ 2 +
         C b112 * X 1 * X 3 * X 0 + C b211 * X 2 * X 3 ^ 2 +
         C b222 * X 2 * X 0 ^ 2 + C b212 * X 2 * X 3 * X 0) := by
      dsimp only [q_mon]; rw [map_add]; apply congrArg₂ (· + ·)
      · simp [q_21, evalI0_0_monomial]; try ring
      · simp [q_12, evalI0_0_monomial]; try ring
    rw [hI0]
    simp [evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]
    ring
  have h1' :
      monomial (d3 3 0 1) a000 +
      monomial (d3 0 3 1) (-a222) +
      monomial (d3 2 1 1) (a020 - a002) +
      monomial (d3 1 2 1) (a220 - a022) +
      monomial (d3 3 0 2) b000 +
      monomial (d3 0 3 2) b222 +
      monomial (d3 2 1 2) (b200 - b002) +
      monomial (d3 1 2 2) (b022 - b202) = 0 := by
    rw [← h1]
    have hI1 : evalI0 K 1 q_mon =
        (C a000 * X 1 ^ 2 * X 3 + C a002 * X 1 ^ 2 * X 0 +
         C a220 * X 2 ^ 2 * X 3 + C a222 * X 2 ^ 2 * X 0 +
         C a020 * X 1 * X 2 * X 3 + C a022 * X 1 * X 2 * X 0) +
        (C b000 * X 1 * X 3 ^ 2 + C b022 * X 1 * X 0 ^ 2 +
         C b002 * X 1 * X 3 * X 0 + C b200 * X 2 * X 3 ^ 2 +
         C b222 * X 2 * X 0 ^ 2 + C b202 * X 2 * X 3 * X 0) := by
      dsimp only [q_mon]; rw [map_add]; apply congrArg₂ (· + ·)
      · simp [q_21, evalI0_1_monomial]; try ring
      · simp [q_12, evalI0_1_monomial]; try ring
    rw [hI1]
    simp [evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]
    ring
  have h2' :
      monomial (d3 3 0 1) a000 +
      monomial (d3 0 3 1) (-a111) +
      monomial (d3 2 1 1) (a010 - a001) +
      monomial (d3 1 2 1) (a110 - a011) +
      monomial (d3 3 0 2) b000 +
      monomial (d3 0 3 2) b111 +
      monomial (d3 2 1 2) (b100 - b001) +
      monomial (d3 1 2 2) (b011 - b101) = 0 := by
    rw [← h2_eq]
    have hI2 : evalI0 K 2 q_mon =
        (C a000 * X 1 ^ 2 * X 3 + C a001 * X 1 ^ 2 * X 0 +
         C a110 * X 2 ^ 2 * X 3 + C a111 * X 2 ^ 2 * X 0 +
         C a010 * X 1 * X 2 * X 3 + C a011 * X 1 * X 2 * X 0) +
        (C b000 * X 1 * X 3 ^ 2 + C b011 * X 1 * X 0 ^ 2 +
         C b001 * X 1 * X 3 * X 0 + C b100 * X 2 * X 3 ^ 2 +
         C b111 * X 2 * X 0 ^ 2 + C b101 * X 2 * X 3 * X 0) := by
      dsimp only [q_mon]; rw [map_add]; apply congrArg₂ (· + ·)
      · simp [q_21, evalI0_2_monomial]; try ring
      · simp [q_12, evalI0_2_monomial]; try ring
    rw [hI2]
    simp [evalQZero, monomial_d3, MvPolynomial.algebraMap_eq]
    ring
  have ha111 : a111 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 3 0 1)) h0'
  have ha222 : a222 = 0 := neg_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 0 3 1)) h0')
  have ha121 : a121 = a112 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 1)) h0')
  have ha221 : a221 = a122 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 1)) h0')
  have hb111 : b111 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 3 0 2)) h0'
  have hb222 : b222 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 0 3 2)) h0'
  have hb211 : b211 = b112 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 2)) h0')
  have hb122 : b122 = b212 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 2)) h0')
  have ha000 : a000 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 3 0 1)) h1'
  have ha020 : a020 = a002 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 1)) h1')
  have ha220 : a220 = a022 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 1)) h1')
  have hb000 : b000 = 0 := by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 3 0 2)) h1'
  have hb200 : b200 = b002 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 2)) h1')
  have hb022 : b022 = b202 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 2)) h1')
  have ha010 : a010 = a001 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 1)) h2')
  have ha110 : a110 = a011 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 1)) h2')
  have hb100 : b100 = b001 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 2 1 2)) h2')
  have hb011 : b011 = b101 := sub_eq_zero.mp (by
    simpa [d3_eq_iff] using congrArg (fun p => p.coeff (d3 1 2 2)) h2')
  -- Solve the 3×3 systems for the diagonal x_i w_i and y_i w_i coefficients using 2⁻¹:
  let h2inv : K := (2 : K)⁻¹
  let d0 : K := h2inv * (a012 + a021 - a120)
  let d1 : K := h2inv * (a012 + a120 - a021)
  let d2 : K := h2inv * (a021 + a120 - a012)
  let e0 : K := h2inv * (b102 + b201 - b012)
  let e1 : K := h2inv * (b012 + b201 - b102)
  let e2 : K := h2inv * (b012 + b102 - b201)
  let g : Fin 3 → MvPolynomial (Fin 6) K :=
    ![C d0 * X 0 + C a112 * X 1 + C a122 * X 2 + C e0 * X 3 + C b112 * X 4 + C b212 * X 5,
      C a002 * X 0 + C d1 * X 1 + C a022 * X 2 + C b002 * X 3 + C e1 * X 4 + C b202 * X 5,
      C a001 * X 0 + C a011 * X 1 + C d2 * X 2 + C b001 * X 3 + C b101 * X 4 + C e2 * X 5]
  refine ⟨g, ?_, ?_⟩
  · intro r
    fin_cases r <;>
      exact ((((((MvPolynomial.isHomogeneous_X K 0).C_mul _).add
                 ((MvPolynomial.isHomogeneous_X K 1).C_mul _)).add
                ((MvPolynomial.isHomogeneous_X K 2).C_mul _)).add
               ((MvPolynomial.isHomogeneous_X K 3).C_mul _)).add
              ((MvPolynomial.isHomogeneous_X K 4).C_mul _)).add
             ((MvPolynomial.isHomogeneous_X K 5).C_mul _)
  · have hd01 : d0 + d1 = a012 := by simp only [d0, d1, h2inv]; field_simp; ring
    have hd02 : d0 + d2 = a021 := by simp only [d0, d2, h2inv]; field_simp; ring
    have hd12 : d1 + d2 = a120 := by simp only [d1, d2, h2inv]; field_simp; ring
    have he01 : e0 + e1 = b201 := by simp only [e0, e1, h2inv]; field_simp; ring
    have he02 : e0 + e2 = b102 := by simp only [e0, e2, h2inv]; field_simp; ring
    have he12 : e1 + e2 = b012 := by simp only [e1, e2, h2inv]; field_simp; ring
    rw [hq_eq]
    have h21_eq : q_21 =
        (C d0 * X 0 + C a112 * X 1 + C a122 * X 2) * wV4 K 0 +
        (C a002 * X 0 + C d1 * X 1 + C a022 * X 2) * wV4 K 1 +
        (C a001 * X 0 + C a011 * X 1 + C d2 * X 2) * wV4 K 2 := by
      simp [q_21, monomial_deg6, wV4, ha000, ha111, ha222, ha121, ha221, ha020, ha220, ha010, ha110,
        ← hd01, ← hd02, ← hd12]
      ring
    have h12_eq : q_12 =
        (C e0 * X 3 + C b112 * X 4 + C b212 * X 5) * wV4 K 0 +
        (C b002 * X 3 + C e1 * X 4 + C b202 * X 5) * wV4 K 1 +
        (C b001 * X 3 + C b101 * X 4 + C e2 * X 5) * wV4 K 2 := by
      simp [q_12, monomial_deg6, wV4, hb000, hb111, hb222, hb211, hb122, hb200, hb022, hb100, hb011,
        ← he01, ← he02, ← he12]
      ring
    dsimp only [q_mon]
    rw [h21_eq, h12_eq]
    simp [dotProduct, Fin.sum_univ_three, g]
    ring

/-! ### 3. Quotient ring `K[x₀, x₁, x₂, y₀, y₁, y₂] / (bar_l)` and Koszul syzygies -/

/-- A linear form in `K[x₀, x₁, x₂, y₀, y₁, y₂]`. -/
def lin6 (a b : Fin 3 → K) : MvPolynomial (Fin 6) K :=
  C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 +
  C (b 0) * X 3 + C (b 1) * X 4 + C (b 2) * X 5

lemma lin6_isHomogeneous_one (a b : Fin 3 → K) : (lin6 a b).IsHomogeneous 1 :=
  ((((((MvPolynomial.isHomogeneous_X K 0).C_mul _).add
       ((MvPolynomial.isHomogeneous_X K 1).C_mul _)).add
      ((MvPolynomial.isHomogeneous_X K 2).C_mul _)).add
     ((MvPolynomial.isHomogeneous_X K 3).C_mul _)).add
    ((MvPolynomial.isHomogeneous_X K 4).C_mul _)).add
   ((MvPolynomial.isHomogeneous_X K 5).C_mul _)

/-- Quotient map eliminating `x₂` when `a 2 ≠ 0`. -/
def elimX2 (a b : Fin 3 → K) :
    MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 5) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 0 => X 0
    | 1 => X 1
    | 2 => -(C (a 2)⁻¹) * (C (a 0) * X 0 + C (a 1) * X 1 +
            C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4)
    | 3 => X 2
    | 4 => X 3
    | _ => X 4

/-- Section of `elimX2`. -/
def lift5 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 6) K :=
  MvPolynomial.aeval fun m =>
    match m.val with
    | 0 => X 0
    | 1 => X 1
    | 2 => X 3
    | 3 => X 4
    | _ => X 5

lemma elimX2_lift5 (a b : Fin 3 → K) (p : MvPolynomial (Fin 5) K) :
    elimX2 a b (lift5 K p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [elimX2, lift5]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    fin_cases m <;> simp [elimX2, lift5]

lemma elimX2_lin6 (a b : Fin 3 → K) (ha2 : a 2 ≠ 0) :
    elimX2 a b (lin6 a b) = 0 := by
  simp only [lin6, map_add, map_mul, elimX2, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  change C (a 0) * (X 0 : MvPolynomial (Fin 5) K) + C (a 1) * X 1 +
      C (a 2) * (-(C (a 2)⁻¹) * (C (a 0) * X 0 + C (a 1) * X 1 +
        C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4)) +
      C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4 = 0
  have hinv : (C (a 2) : MvPolynomial (Fin 5) K) * -(C (a 2)⁻¹) = -1 := by
    rw [mul_neg, ← map_mul, mul_inv_cancel₀ ha2, map_one]
  calc C (a 0) * (X 0 : MvPolynomial (Fin 5) K) + C (a 1) * X 1 +
        C (a 2) * (-(C (a 2)⁻¹) * (C (a 0) * X 0 + C (a 1) * X 1 +
          C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4)) +
        C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4
      = C (a 0) * X 0 + C (a 1) * X 1 +
        (C (a 2) * -(C (a 2)⁻¹)) * (C (a 0) * X 0 + C (a 1) * X 1 +
          C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4) +
        C (b 0) * X 2 + C (b 1) * X 3 + C (b 2) * X 4 := by ring
    _ = 0 := by rw [hinv]; ring

lemma sub_lift5_elimX2_dvd (a b : Fin 3 → K) (ha2 : a 2 ≠ 0) (f : MvPolynomial (Fin 6) K) :
    lin6 a b ∣ f - lift5 K (elimX2 a b f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [elimX2, lift5]
  | add f g hf hg =>
    rw [map_add, map_add, show f + g - (lift5 K (elimX2 a b f) + lift5 K (elimX2 a b g)) =
      (f - lift5 K (elimX2 a b f)) + (g - lift5 K (elimX2 a b g)) by ring]
    exact dvd_add hf hg
  | mul_X f m hf =>
    rw [map_mul, map_mul]
    have hsplit : f * X m - lift5 K (elimX2 a b f) * lift5 K (elimX2 a b (X m)) =
        (f - lift5 K (elimX2 a b f)) * X m +
        lift5 K (elimX2 a b f) * (X m - lift5 K (elimX2 a b (X m))) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases m
    · simp [elimX2, lift5]
    · simp [elimX2, lift5]
    · refine ⟨C (a 2)⁻¹, ?_⟩
      simp only [elimX2, lift5, lin6, map_add, map_mul, map_neg, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
      have hinv : (C (a 2) : MvPolynomial (Fin 6) K) * C (a 2)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ ha2, map_one]
      calc (X 2 : MvPolynomial (Fin 6) K) -
            -(C (a 2)⁻¹) * (C (a 0) * X 0 + C (a 1) * X 1 +
              C (b 0) * X 3 + C (b 1) * X 4 + C (b 2) * X 5)
          = (C (a 2) * C (a 2)⁻¹) * X 2 +
            C (a 2)⁻¹ * (C (a 0) * X 0 + C (a 1) * X 1 +
              C (b 0) * X 3 + C (b 1) * X 4 + C (b 2) * X 5) := by rw [hinv]; ring
        _ = (C (a 0) * X 0 + C (a 1) * X 1 + C (a 2) * X 2 +
              C (b 0) * X 3 + C (b 1) * X 4 + C (b 2) * X 5) * C (a 2)⁻¹ := by ring
    · simp [elimX2, lift5]
    · simp [elimX2, lift5]
    · simp [elimX2, lift5]

lemma lin6_dvd_of_elimX2_eq_zero (a b : Fin 3 → K) (ha2 : a 2 ≠ 0)
    {f : MvPolynomial (Fin 6) K} (hf : elimX2 a b f = 0) :
    lin6 a b ∣ f := by
  simpa [hf] using sub_lift5_elimX2_dvd a b ha2 f

lemma lift5_isHomogeneous {p : MvPolynomial (Fin 5) K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (lift5 K p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m.degree = d := by
    rw [degree_eq_weight_one']
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  rw [lift5, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (m.prod fun i k =>
      (match i.val with | 0 => (X 0 : MvPolynomial (Fin 6) K) | 1 => X 1 | 2 => X 3 | 3 => X 4 | _ => X 5) ^ k) =
      X 0 ^ m 0 * X 1 ^ m 1 * X 3 ^ m 2 * X 4 ^ m 3 * X 5 ^ m 4 := by
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_five]
    simp [mul_assoc]
  rw [hprod]
  have hsum : m 0 + m 1 + m 2 + m 3 + m 4 = d := by
    rw [← hdeg, Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ m.support) (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
      Fin.sum_univ_five]
  rw [← hsum]
  have h0 : ((X 0 : MvPolynomial (Fin 6) K) ^ m 0).IsHomogeneous (m 0) := by
    simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 6)).pow (m 0)
  have h1 : ((X 1 : MvPolynomial (Fin 6) K) ^ m 1).IsHomogeneous (m 1) := by
    simpa using (MvPolynomial.isHomogeneous_X K (1 : Fin 6)).pow (m 1)
  have h2 : ((X 3 : MvPolynomial (Fin 6) K) ^ m 2).IsHomogeneous (m 2) := by
    simpa using (MvPolynomial.isHomogeneous_X K (3 : Fin 6)).pow (m 2)
  have h3 : ((X 4 : MvPolynomial (Fin 6) K) ^ m 3).IsHomogeneous (m 3) := by
    simpa using (MvPolynomial.isHomogeneous_X K (4 : Fin 6)).pow (m 3)
  have h4 : ((X 5 : MvPolynomial (Fin 6) K) ^ m 4).IsHomogeneous (m 4) := by
    simpa using (MvPolynomial.isHomogeneous_X K (5 : Fin 6)).pow (m 4)
  exact ((((h0.mul h1).mul h2).mul h3).mul h4).C_mul _

lemma elimX2_isHomogeneous_one (a b : Fin 3 → K) {p : MvPolynomial (Fin 6) K}
    (hp : p.IsHomogeneous 1) : (elimX2 a b p).IsHomogeneous 1 := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hsum : ∑ i ∈ d.support, d i = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hd)
  have hcard : d.support.card = 1 := by
    have hne : d.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hsum
    rcases hne with ⟨m, hm⟩
    have hpos : 1 ≤ d m := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm)
    have hsub : d.support = {m} := by
      ext k; simp only [Finset.mem_singleton]
      constructor
      · intro hk; by_contra hkm
        have hkpos : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
        have hpair : ({m, k} : Finset (Fin 6)) ⊆ d.support := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun i => d i) hpair
        rw [Finset.sum_pair (Ne.symm hkm)] at hle; omega
      · rintro rfl; exact hm
    simp [hsub]
  rcases Finset.card_eq_one.mp hcard with ⟨m, hm⟩
  have hdm : d m = 1 := by simpa [hm] using hsum
  have hd_eq : d = Finsupp.single m 1 := by
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [hdm]
    · have hk : k ∉ d.support := by simp [hm, hkm]
      rw [Finsupp.notMem_support_iff.mp hk, Finsupp.single_eq_of_ne hkm]
  rw [hd_eq, ← MvPolynomial.C_mul_X_eq_monomial, map_mul]
  have hC : elimX2 a b (C (p.coeff (Finsupp.single m 1))) = C (p.coeff (Finsupp.single m 1)) := by
    simp [elimX2]
  rw [hC]
  have hXm : (elimX2 a b (X m)).IsHomogeneous 1 := by
    fin_cases m
    · simp [elimX2, MvPolynomial.isHomogeneous_X]
    · simp [elimX2, MvPolynomial.isHomogeneous_X]
    · simp only [elimX2, MvPolynomial.aeval_X]
      rw [neg_mul]
      exact MvPolynomial.IsHomogeneous.neg
        (((((((MvPolynomial.isHomogeneous_X K 0).C_mul _).add
              ((MvPolynomial.isHomogeneous_X K 1).C_mul _)).add
             ((MvPolynomial.isHomogeneous_X K 2).C_mul _)).add
            ((MvPolynomial.isHomogeneous_X K 3).C_mul _)).add
           ((MvPolynomial.isHomogeneous_X K 4).C_mul _)).C_mul _)
    · simp [elimX2, MvPolynomial.isHomogeneous_X]
    · simp [elimX2, MvPolynomial.isHomogeneous_X]
    · simp [elimX2, MvPolynomial.isHomogeneous_X]
  exact hXm.C_mul _

lemma homogeneousComponent_mul_of_homog {σ : Type*} [DecidableEq σ] {p q : MvPolynomial σ K} {k n : ℕ}
    (hp : p.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent (k + n) (p * q) =
      p * MvPolynomial.homogeneousComponent n q := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hpa : p.coeff ab.1 = 0
    · simp [hpa]
    · have ha : ab.1.degree = k := by rw [degree_eq_weight_one']; exact hp hpa
      have hab_deg : ab.1.degree + ab.2.degree = d.degree := by
        rw [← map_add Finsupp.degree, hab]
      have hb : ab.2.degree = n := by omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos hb]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hpa : p.coeff ab.1 = 0
    · simp [hpa]
    · have ha : ab.1.degree = k := by rw [degree_eq_weight_one']; exact hp hpa
      have hab_deg : ab.1.degree + ab.2.degree = d.degree := by
        rw [← map_add Finsupp.degree, hab]
      have hb : ab.2.degree ≠ n := by omega
      rw [MvPolynomial.coeff_homogeneousComponent, if_neg hb, mul_zero]

lemma isHomogeneous_of_lin6_mul {a b : Fin 3 → K} (hl_ne : lin6 a b ≠ 0)
    {q : MvPolynomial (Fin 6) K} {d : ℕ}
    (hprod : (lin6 a b * q).IsHomogeneous (d + 1)) :
    q.IsHomogeneous d := by
  have hl1 : (lin6 a b).IsHomogeneous 1 := lin6_isHomogeneous_one a b
  intro m hm
  have hdeg_m : m.degree = d := by
    by_contra hne
    have hcomp_zero : MvPolynomial.homogeneousComponent (1 + m.degree) (lin6 a b * q) = 0 := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with he
      · exact hprod.coeff_eq_zero (by omega)
      · rfl
    rw [homogeneousComponent_mul_of_homog hl1] at hcomp_zero
    have hq_comp0 : MvPolynomial.homogeneousComponent m.degree q = 0 :=
      (mul_eq_zero.mp hcomp_zero).resolve_left hl_ne
    have hqm : q.coeff m = 0 := by
      have := congrArg (fun p => p.coeff m) hq_comp0
      simpa [MvPolynomial.coeff_homogeneousComponent] using this
    exact hm hqm
  rw [← degree_eq_weight_one']
  exact hdeg_m

/-- Key non-zerodivisor lemma: if `lin6 a b` is mixed with `|(S_a ∪ S_b)| ≥ 2` and
    `lin6 a b * q = f ⬝ᵥ wV4 K`, then `q ∈ P_x ∩ P_y ∩ P_0 ∩ P_1 ∩ P_2`. -/
lemma mixed_lin6_factor_mem_primes (a b : Fin 3 → K)
    (ha : ∃ i : Fin 3, a i ≠ 0) (hb : ∃ j : Fin 3, b j ≠ 0)
    (h2supp : ∀ i : Fin 3, ∃ m : Fin 3, m ≠ i ∧ (a m ≠ 0 ∨ b m ≠ 0))
    {q : MvPolynomial (Fin 6) K} {f : Fin 3 → MvPolynomial (Fin 6) K}
    (heq : lin6 a b * q = f ⬝ᵥ wV4 K) :
    evalX0 K q = 0 ∧ evalY0 K q = 0 ∧ ∀ i : Fin 3, Perm4S2.qPoly K ∣ evalI0 K i q := by
  have hx0 : evalX0 K q = 0 := by
    have h := congrArg (evalX0 K) heq
    rw [map_mul] at h
    have hrhs : evalX0 K (f ⬝ᵥ wV4 K) = 0 := by
      simp [dotProduct, Fin.sum_univ_three, evalX0_wV4]
    rw [hrhs] at h
    have hl_ne : evalX0 K (lin6 a b) ≠ 0 := by
      rcases hb with ⟨j, hj⟩
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff (Finsupp.single j 1)) h0
      fin_cases j <;>
        simp [lin6, evalX0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc <;>
        exact hj hc
    exact (mul_eq_zero.mp h).resolve_left hl_ne
  have hy0 : evalY0 K q = 0 := by
    have h := congrArg (evalY0 K) heq
    rw [map_mul] at h
    have hrhs : evalY0 K (f ⬝ᵥ wV4 K) = 0 := by
      simp [dotProduct, Fin.sum_univ_three, evalY0_wV4]
    rw [hrhs] at h
    have hl_ne : evalY0 K (lin6 a b) ≠ 0 := by
      rcases ha with ⟨i, hi⟩
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff (Finsupp.single i 1)) h0
      fin_cases i <;>
        simp [lin6, evalY0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc <;>
        exact hi hc
    exact (mul_eq_zero.mp h).resolve_left hl_ne
  refine ⟨hx0, hy0, fun i => ?_⟩
  have h := congrArg (evalI0 K i) heq
  rw [map_mul] at h
  have hrhs : evalI0 K i (f ⬝ᵥ wV4 K) = evalI0 K i (f i) * Perm4S2.qPoly K := by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, evalI0_wV4]
  rw [hrhs] at h
  have hdvd_prod : Perm4S2.qPoly K ∣ evalI0 K i (lin6 a b) * evalI0 K i q :=
    ⟨evalI0 K i (f i), by rw [h, mul_comm]⟩
  have hprime : Prime (Perm4S2.qPoly K) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (Perm4S2.qPoly_irreducible K)
  rcases hprime.dvd_or_dvd hdvd_prod with hdl | hdq
  · exfalso
    -- `evalI0 K i (lin6 a b)` is nonzero and homogeneous of degree 1, so `qPoly` (deg 2) cannot divide it.
    have hl_ne : evalI0 K i (lin6 a b) ≠ 0 := by
      rcases h2supp i with ⟨m, hmi, hm⟩
      intro h0
      fin_cases i <;> fin_cases m
      all_goals try exact absurd rfl hmi
      all_goals rcases hm with hma | hmb
      all_goals first
        | (have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 0 1)) h0;
           simp [lin6, evalI0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc;
           exact hmb hc)
        | (have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 1 1)) h0;
           simp [lin6, evalI0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc;
           exact hma hc)
        | (have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 2 1)) h0;
           simp [lin6, evalI0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc;
           exact hma hc)
        | (have hc := congrArg (fun p : MvPolynomial (Fin 4) K => p.coeff (Finsupp.single 3 1)) h0;
           simp [lin6, evalI0, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc;
           exact hmb hc)
    have hl1 : (evalI0 K i (lin6 a b)).IsHomogeneous 1 := by
      have hX : ∀ m : Fin 6, (evalI0 K i (X m)).IsHomogeneous 1 := fun m => by
        fin_cases i <;> fin_cases m <;>
          simp [evalI0, MvPolynomial.isHomogeneous_X, MvPolynomial.isHomogeneous_zero]
      have hC : ∀ c : K, evalI0 K i (C c) = C c := fun c => by
        fin_cases i <;> simp [evalI0]
      simp only [lin6, map_add, map_mul, hC]
      exact ((((((hX 0).C_mul _).add ((hX 1).C_mul _)).add
                ((hX 2).C_mul _)).add ((hX 3).C_mul _)).add
               ((hX 4).C_mul _)).add ((hX 5).C_mul _)
    rcases hdl with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun hr0 => hl_ne (by simp [hr, hr0])
    have hq_deg : (Perm4S2.qPoly K).totalDegree = 2 := by
      have hq2 : (Perm4S2.qPoly K).IsHomogeneous 2 :=
        ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 0)).add
        ((MvPolynomial.isHomogeneous_X K 2).mul (MvPolynomial.isHomogeneous_X K 3))
      have hq_ne : Perm4S2.qPoly K ≠ 0 := hprime.ne_zero
      exact hq2.totalDegree hq_ne
    have hl_deg : (evalI0 K i (lin6 a b)).totalDegree = 1 := hl1.totalDegree hl_ne
    -- Leading homogeneous component of `qPoly * r` has degree `2 + r.totalDegree ≥ 2`, contradiction!
    have hdeg_le : (Perm4S2.qPoly K).totalDegree ≤ (Perm4S2.qPoly K * r).totalDegree := by
      -- Since `qPoly` is homogeneous of degree 2, `qPoly * r` has a nonzero term of degree `2 + r.totalDegree`:
      have hrm : ∃ e ∈ r.support, e.degree = r.totalDegree := by
        rw [MvPolynomial.totalDegree]
        have hne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
        rcases Finset.exists_mem_eq_sup' hne (fun e => e.sum fun _ k => k) with ⟨e, he, hsup⟩
        refine ⟨e, he, ?_⟩
        rw [Finsupp.degree_apply, ← Finset.sup'_eq_sup hne]
        exact hsup.symm
      rcases hrm with ⟨e, he, hedeg⟩
      have hcomp_ne : MvPolynomial.homogeneousComponent (2 + r.totalDegree) (Perm4S2.qPoly K * r) ≠ 0 := by
        have hq2 : (Perm4S2.qPoly K).IsHomogeneous 2 :=
          ((MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 0)).add
          ((MvPolynomial.isHomogeneous_X K 2).mul (MvPolynomial.isHomogeneous_X K 3))
        rw [homogeneousComponent_mul_of_homog hq2]
        refine mul_ne_zero hprime.ne_zero ?_
        intro h0
        have := congrArg (fun p => p.coeff e) h0
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos hedeg, MvPolynomial.coeff_zero] at this
        exact MvPolynomial.mem_support_iff.mp he this
      have h2_le : 2 + r.totalDegree ≤ (Perm4S2.qPoly K * r).totalDegree := by
        rcases MvPolynomial.support_nonempty.mpr hcomp_ne with ⟨d, hd⟩
        have hd_coeff := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_homogeneousComponent] at hd_coeff
        split_ifs at hd_coeff with hdeg_d
        · rw [← hdeg_d]
          exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd_coeff)
        · exact absurd rfl hd_coeff
      omega
    rw [← hr, hq_deg, hl_deg] at hdeg_le
    omega
  · exact hdq

/-- `wV4` restricted to `V4 ∩ H` satisfies `HasKoszulSyz12` in `MvPolynomial (Fin 5) K`. -/
theorem mixed_hasKoszulSyz12 (h2 : (2 : K) ≠ 0) (a b : Fin 3 → K)
    (ha2 : a 2 ≠ 0) (hb : ∃ j : Fin 3, b j ≠ 0)
    (h2supp : ∀ i : Fin 3, ∃ m : Fin 3, m ≠ i ∧ (a m ≠ 0 ∨ b m ≠ 0)) :
    HasKoszulSyz12 (fun r => elimX2 a b (wV4 K r)) := by
  have ha : ∃ i : Fin 3, a i ≠ 0 := ⟨2, ha2⟩
  have hl_ne : lin6 a b ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 6) K => p.coeff (Finsupp.single 2 1)) h0
    simp [lin6, MvPolynomial.coeff_X', Finsupp.single_eq_single_iff] at hc
    exact ha2 hc
  constructor
  · -- syz1
    intro ℓ5 hℓ5 hdot5
    let ℓ6 : Fin 3 → MvPolynomial (Fin 6) K := fun r => lift5 K (ℓ5 r)
    have hℓ6_1 : ∀ r, (ℓ6 r).IsHomogeneous 1 := fun r => lift5_isHomogeneous (hℓ5 r)
    have helim0 : elimX2 a b (ℓ6 ⬝ᵥ wV4 K) = 0 := by
      simpa [ℓ6, dotProduct, Fin.sum_univ_three, map_add, map_mul, elimX2_lift5] using hdot5
    rcases lin6_dvd_of_elimX2_eq_zero a b ha2 helim0 with ⟨q, hq⟩
    have hdot_hom3 : (ℓ6 ⬝ᵥ wV4 K).IsHomogeneous 3 := by
      have hw2 : ∀ r, (wV4 K r).IsHomogeneous 2 := fun r => by
        fin_cases r <;>
          exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).add
                ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _))
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hℓ6_1 0).mul (hw2 0)).add ((hℓ6_1 1).mul (hw2 1))).add ((hℓ6_1 2).mul (hw2 2))
    have hq2 : q.IsHomogeneous 2 := isHomogeneous_of_lin6_mul hl_ne (hq ▸ hdot_hom3)
    obtain ⟨hx0, hy0, hI⟩ := mixed_lin6_factor_mem_primes a b ha hb h2supp hq.symm
    obtain ⟨c, hc⟩ := radical_wV4_deg2 hq2 hx0 hy0 hI
    let ℓ' : Fin 3 → MvPolynomial (Fin 6) K := fun r => ℓ6 r - lin6 a b * C (c r)
    have hℓ'_1 : ∀ r, (ℓ' r).IsHomogeneous 1 := fun r =>
      (hℓ6_1 r).sub (by simpa [mul_comm] using (lin6_isHomogeneous_one a b).C_mul (c r))
    have hℓ'_dot : ℓ' ⬝ᵥ wV4 K = 0 := by
      have : ℓ' ⬝ᵥ wV4 K = (ℓ6 ⬝ᵥ wV4 K) - lin6 a b * (∑ r : Fin 3, C (c r) * wV4 K r) := by
        simp [ℓ', dotProduct, Fin.sum_univ_three]; ring
      rw [this, ← hc, ← hq, sub_self]
    have hℓ'_0 : ℓ' = 0 := V4_w_syz1 h2 ℓ' hℓ'_1 hℓ'_dot
    funext r
    have hr := congrArg (elimX2 a b) (sub_eq_zero.mp (congrFun hℓ'_0 r))
    simp [ℓ6, elimX2_lift5, elimX2_lin6 a b ha2] at hr
    exact hr
  · -- syz2
    intro c5 hc5 hdot5
    let c6 : Fin 3 → MvPolynomial (Fin 6) K := fun r => lift5 K (c5 r)
    have hc6_2 : ∀ r, (c6 r).IsHomogeneous 2 := fun r => lift5_isHomogeneous (hc5 r)
    have helim0 : elimX2 a b (c6 ⬝ᵥ wV4 K) = 0 := by
      simpa [c6, dotProduct, Fin.sum_univ_three, map_add, map_mul, elimX2_lift5] using hdot5
    rcases lin6_dvd_of_elimX2_eq_zero a b ha2 helim0 with ⟨q, hq⟩
    have hdot_hom4 : (c6 ⬝ᵥ wV4 K).IsHomogeneous 4 := by
      have hw2 : ∀ r, (wV4 K r).IsHomogeneous 2 := fun r => by
        fin_cases r <;>
          exact ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).add
                ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _))
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hc6_2 0).mul (hw2 0)).add ((hc6_2 1).mul (hw2 1))).add ((hc6_2 2).mul (hw2 2))
    have hq3 : q.IsHomogeneous 3 := isHomogeneous_of_lin6_mul hl_ne (hq ▸ hdot_hom4)
    obtain ⟨hx0, hy0, hI⟩ := mixed_lin6_factor_mem_primes a b ha hb h2supp hq.symm
    obtain ⟨g, hg1, hgw⟩ := radical_wV4_deg3 h2 hq3 hx0 hy0 hI
    let c' : Fin 3 → MvPolynomial (Fin 6) K := fun r => c6 r - lin6 a b * g r
    have hc'_2 : ∀ r, (c' r).IsHomogeneous 2 := fun r =>
      (hc6_2 r).sub ((lin6_isHomogeneous_one a b).mul (hg1 r))
    have hc'_dot : c' ⬝ᵥ wV4 K = 0 := by
      have : c' ⬝ᵥ wV4 K = (c6 ⬝ᵥ wV4 K) - lin6 a b * (g ⬝ᵥ wV4 K) := by
        simp [c', dotProduct, Fin.sum_univ_three]; ring
      rw [this, ← hgw, ← hq, sub_self]
    obtain ⟨κ, hκ⟩ := V4_w_syz2 h2 c' hc'_2 hc'_dot
    refine ⟨κ, ?_⟩
    funext r
    have hr := congrArg (elimX2 a b) (congrFun hκ r)
    fin_cases r <;>
      simp [c', c6, cross3, elimX2_lift5, elimX2_lin6 a b ha2] at hr ⊢ <;>
      exact hr

/-! ### 4. Main Theorem: Theorem C Part A Case 2 (All Mixed Linear Forms) -/

theorem theorem_C_partA_case2_mixed (h2 : (2 : K) ≠ 0)
    (ℓ : LinearForm8 K)
    (hα_ne : ∃ i : Fin 4, ℓ.α i ≠ 0)
    (hβ_ne : ∃ j : Fin 4, ℓ.β j ≠ 0)
    (hnot_pair : ¬ ∃ k : Fin 4, (∀ i ≠ k, ℓ.α i = 0) ∧ (∀ j ≠ k, ℓ.β j = 0)) :
    IsEmpty (Width5Factorization K ℓ) := by
  classical
  refine ⟨fun F => ?_⟩
  let Sα : Finset (Fin 4) := Finset.univ.filter fun i => ℓ.α i ≠ 0
  let Sβ : Finset (Fin 4) := Finset.univ.filter fun j => ℓ.β j ≠ 0
  have hSα : Sα.Nonempty := by
    rcases hα_ne with ⟨i, hi⟩; exact ⟨i, by simp [Sα, hi]⟩
  have hSβ : Sβ.Nonempty := by
    rcases hβ_ne with ⟨j, hj⟩; exact ⟨j, by simp [Sβ, hj]⟩
  have h2card : 2 ≤ (Sα ∪ Sβ).card := by
    by_contra hlt
    have hle1 : (Sα ∪ Sβ).card ≤ 1 := by omega
    have hne : (Sα ∪ Sβ).Nonempty := hSα.mono Finset.subset_union_left
    have hcard1 : (Sα ∪ Sβ).card = 1 := le_antisymm hle1 (Finset.one_le_card.mpr hne)
    rcases Finset.card_eq_one.mp hcard1 with ⟨k, hk⟩
    apply hnot_pair
    refine ⟨k, fun i hi => ?_, fun j hj => ?_⟩
    · by_contra hne0
      have hmem : i ∈ Sα ∪ Sβ := Finset.mem_union_left _ (by simp [Sα, hne0])
      rw [hk, Finset.mem_singleton] at hmem
      exact hi hmem
    · by_contra hne0
      have hmem : j ∈ Sα ∪ Sβ := Finset.mem_union_right _ (by simp [Sβ, hne0])
      rw [hk, Finset.mem_singleton] at hmem
      exact hj hmem
  rcases exists_good_index_mixed Sα Sβ hSα hSβ h2card with ⟨k, hkα, hkβ, hk2⟩
  -- Permute k ↦ 3 so that V4 = {x_3 = y_3 = 0} preserves mixedness and |supp| ≥ 2.
  let σ1 : Equiv.Perm (Fin 4) := Equiv.swap k 3
  let F1 := F.perm σ1
  -- Pick some i0 : Fin 3 with (ℓ.α ∘ σ1) i0.castSucc ≠ 0, then swap i0.castSucc ↔ 2.
  have hi0_ex : ∃ i0 : Fin 3, (ℓ.α ∘ σ1) i0.castSucc ≠ 0 := by
    rcases hkα with ⟨m, hm⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hm
    have hne3 : σ1 m ≠ 3 := by
      intro h; apply hm.1
      have := congrArg σ1 h
      simpa [σ1] using this
    have hlt3 : (σ1 m).val < 3 := by omega
    refine ⟨⟨(σ1 m).val, hlt3⟩, ?_⟩
    have hcast : (⟨(σ1 m).val, hlt3⟩ : Fin 3).castSucc = σ1 m := Fin.ext rfl
    simp [hcast, σ1, hm.2.2]
  rcases hi0_ex with ⟨i0, hi0⟩
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap i0.castSucc 2
  let σ : Equiv.Perm (Fin 4) := σ1 * σ2
  let F' := F.perm σ
  let a : Fin 3 → K := fun i => (ℓ.α ∘ σ) i.castSucc
  let b : Fin 3 → K := fun j => (ℓ.β ∘ σ) j.castSucc
  have hσ_apply : ∀ x : Fin 4, σ x = σ1 (σ2 x) := fun x => rfl
  have hσ2_3 : σ2 3 = 3 := by
    simp only [σ2]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i0).symm (by decide)
  have hσ_3 : σ 3 = k := by simp [hσ_apply, hσ2_3, σ1]
  have ha2 : a 2 ≠ 0 := by
    show (ℓ.α ∘ σ1) (σ2 2) ≠ 0
    simp only [σ2, Equiv.swap_apply_right]
    exact hi0
  have hb : ∃ j : Fin 3, b j ≠ 0 := by
    rcases hkβ with ⟨m, hm⟩
    rw [Finset.mem_erase, Finset.mem_filter] at hm
    have hne3 : σ⁻¹ m ≠ 3 := by
      intro h
      have := congrArg σ h
      have hinv : σ (σ⁻¹ m) = m := σ.apply_symm_apply m
      rw [hinv, hσ_3] at this
      exact hm.1 this
    have hlt3 : (σ⁻¹ m).val < 3 := by omega
    refine ⟨⟨(σ⁻¹ m).val, hlt3⟩, ?_⟩
    simp [b, hm.2.2]
  have h2supp : ∀ i : Fin 3, ∃ m : Fin 3, m ≠ i ∧ (a m ≠ 0 ∨ b m ≠ 0) := by
    intro i
    have hcard_ge : 2 ≤ ((Sα ∪ Sβ).erase k).card := hk2
    have hex : ∃ x ∈ (Sα ∪ Sβ).erase k, x ≠ σ i.castSucc := by
      by_contra hall
      push Not at hall
      have hsub : (Sα ∪ Sβ).erase k ⊆ {σ i.castSucc} := fun x hx =>
        Finset.mem_singleton.mpr (hall x hx)
      have hle := Finset.card_le_card hsub
      simp at hle; omega
    rcases hex with ⟨x, hxmem, hxne⟩
    rw [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hxmem
    have hne3 : σ⁻¹ x ≠ 3 := by
      intro h
      have := congrArg σ h
      have hinv : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      rw [hinv, hσ_3] at this
      exact hxmem.1 this
    have hlt3 : (σ⁻¹ x).val < 3 := by omega
    let m : Fin 3 := ⟨(σ⁻¹ x).val, hlt3⟩
    have hmcast : m.castSucc = σ⁻¹ x := Fin.ext rfl
    refine ⟨m, ?_, ?_⟩
    · intro hmi
      apply hxne
      have := congrArg (fun t : Fin 3 => σ t.castSucc) hmi
      simpa [hmcast] using this
    · rcases hxmem.2 with ⟨_, hxa⟩ | ⟨_, hxb⟩
      · left; simpa [a, hmcast] using hxa
      · right; simpa [b, hmcast] using hxb
  -- Restrict F' via `π := (elimX2 a b).comp (restrictV4 K)` to `MvPolynomial (Fin 5) K`:
  let π : MvPolynomial (Fin 8) K →ₐ[K] MvPolynomial (Fin 5) K :=
    (elimX2 a b).comp (restrictV4 K)
  have hℓ'_V4 : restrictV4 K (LinearForm8.mk (ℓ.α ∘ σ) (ℓ.β ∘ σ)).toPoly = lin6 a b := by
    have h0c : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
    have h1c : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    have h2c : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    simp only [LinearForm8.toPoly, X8, Y8, Fin.sum_univ_four, map_add, map_mul,
      restrictV4, idxX, idxY, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, lin6, a, b, h0c, h1c, h2c]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero]
    change C ((ℓ.α ∘ σ) 0) * X 0 + C ((ℓ.α ∘ σ) 1) * X 1 + C ((ℓ.α ∘ σ) 2) * X 2 +
        (C ((ℓ.β ∘ σ) 0) * X 3 + C ((ℓ.β ∘ σ) 1) * X 4 + C ((ℓ.β ∘ σ) 2) * X 5) =
      C ((ℓ.α ∘ σ) 0) * X 0 + C ((ℓ.α ∘ σ) 1) * X 1 + C ((ℓ.α ∘ σ) 2) * X 2 +
        C ((ℓ.β ∘ σ) 0) * X 3 + C ((ℓ.β ∘ σ) 1) * X 4 + C ((ℓ.β ∘ σ) 2) * X 5
    ring
  have hπ_ell : π (LinearForm8.mk (ℓ.α ∘ σ) (ℓ.β ∘ σ)).toPoly = 0 := by
    simp only [π, AlgHom.comp_apply, hℓ'_V4]
    exact elimX2_lin6 a b ha2
  let P₀ : Matrix (Fin 3) (Fin 5) (MvPolynomial (Fin 5) K) :=
    Matrix.of fun i r => π (F'.A i.castSucc r).toPoly
  let Q₀ : Matrix (Fin 5) (Fin 3) (MvPolynomial (Fin 5) K) :=
    Matrix.of fun r l => π (F'.B r l.castSucc).toPoly
  let α₀ : Fin 5 → MvPolynomial (Fin 5) K := fun r => π (F'.A 3 r).toPoly
  let β₀ : Fin 5 → MvPolynomial (Fin 5) K := fun r => π (F'.B r 3).toPoly
  have hrel : ∀ i l : Fin 4,
      π (T_mat (X8 K) (Y8 K) i l) =
      ∑ r : Fin 5, π (F'.A i r).toPoly * π (F'.B r l).toPoly := by
    intro i l
    rcases F'.factor_mod_ell i l with ⟨q, hq⟩
    have h := congrArg π hq
    simp only [map_sub, map_sum, map_mul, hπ_ell, zero_mul] at h
    exact sub_eq_zero.mp h
  have hPQ : P₀ * Q₀ = 0 := by
    apply Matrix.ext; intro i l
    have h := (hrel i.castSucc l.castSucc).symm
    have hT0 : restrictV4 K (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc) = 0 := by
      fin_cases i <;> fin_cases l <;>
        simp [T_mat, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    have hπT0 : π (T_mat (X8 K) (Y8 K) i.castSucc l.castSucc) = 0 := by
      simp [π, hT0]
    simpa [P₀, Q₀, Matrix.mul_apply, hπT0] using h
  have hPβ : P₀ *ᵥ β₀ = fun r => elimX2 a b (wV4 K r) := by
    funext i
    have h := (hrel i.castSucc 3).symm
    have hTw : restrictV4 K (T_mat (X8 K) (Y8 K) i.castSucc 3) = wV4 K i := by
      fin_cases i <;>
        simp [T_mat, wV4, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    have hπTw : π (T_mat (X8 K) (Y8 K) i.castSucc 3) = elimX2 a b (wV4 K i) := by
      simp [π, hTw]
    simpa [P₀, β₀, Matrix.mulVec, dotProduct, hπTw] using h
  have hαQ : α₀ ᵥ* Q₀ = fun r => elimX2 a b (wV4 K r) := by
    funext l
    have h := (hrel 3 l.castSucc).symm
    have hTw : restrictV4 K (T_mat (X8 K) (Y8 K) 3 l.castSucc) = wV4 K l := by
      fin_cases l <;>
        simp [T_mat, wV4, Fin.sum_univ_four, restrictV4, X8, Y8, idxX, idxY]
    have hπTw : π (T_mat (X8 K) (Y8 K) 3 l.castSucc) = elimX2 a b (wV4 K l) := by
      simp [π, hTw]
    simpa [α₀, Q₀, Matrix.vecMul, dotProduct, hπTw] using h
  exact width5_block_impossible_of_koszul
    (mixed_hasKoszulSyz12 h2 a b ha2 hb h2supp) P₀ Q₀ α₀ β₀
    (fun i r => elimX2_isHomogeneous_one a b (restrictV4_linearForm_homog1 _))
    (fun r l => elimX2_isHomogeneous_one a b (restrictV4_linearForm_homog1 _))
    hPQ hPβ hαQ

end

end PartA_Case2_Mixed

end Perm4TheoremC
