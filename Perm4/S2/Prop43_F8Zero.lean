import Mathlib
import Perm4.S2.Identities
import Perm4.S2.Irreducibility

namespace Perm4S2

noncomputable section

variable (K : Type*) [Field K]

/-- Four-variable polynomial ring K[y₁, y₂, y₃, y₄] (0 ↦ y₁, 1 ↦ y₂, 2 ↦ y₃, 3 ↦ y₄). -/
abbrev Y4 := MvPolynomial (Fin 4) K

def y4_1 : Y4 K := MvPolynomial.X 0
def y4_2 : Y4 K := MvPolynomial.X 1
def y4_3 : Y4 K := MvPolynomial.X 2
def y4_4 : Y4 K := MvPolynomial.X 3

def gPoly4 : Y4 K :=
  (y4_1 K + y4_2 K + y4_3 K + y4_4 K) *
    (y4_2 K * y4_3 K * y4_4 K + y4_1 K * y4_3 K * y4_4 K +
     y4_1 K * y4_2 K * y4_4 K + y4_1 K * y4_2 K * y4_3 K) -
  4 * y4_1 K * y4_2 K * y4_3 K * y4_4 K

def s1_4 : Y4 K := y4_1 K + y4_2 K + y4_3 K
def s2_4 : Y4 K := y4_1 K * y4_2 K + y4_2 K * y4_3 K + y4_3 K * y4_1 K
def s3_4 : Y4 K := y4_1 K * y4_2 K * y4_3 K

theorem gPoly4_eq_quadratic :
    gPoly4 K = s2_4 K * y4_4 K ^ 2 + (s1_4 K * s2_4 K - 3 * s3_4 K) * y4_4 K + s1_4 K * s3_4 K := by
  simp [gPoly4, s1_4, s2_4, s3_4, y4_1, y4_2, y4_3, y4_4]
  ring

theorem disc_y4_eq_product :
    (s1_4 K * s2_4 K - 3 * s3_4 K) ^ 2 - 4 * s1_4 K * s2_4 K * s3_4 K =
    (y4_1 K + y4_2 K) * (y4_2 K + y4_3 K) * (y4_3 K + y4_1 K) *
      (s1_4 K * s2_4 K - 9 * s3_4 K) := by
  simp [s1_4, s2_4, s3_4, y4_1, y4_2, y4_3]
  ring

/-- Helper: X 0 + X 1 is prime in MvPolynomial (Fin (n + 2)) K over any field K. -/
lemma prime_X0_add_X1 {n : ℕ} :
    Prime ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 2)) K) + MvPolynomial.X 1) := by
  let e := MvPolynomial.finSuccEquiv K (n + 1)
  have hX0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
    finSuccEquiv_X_succ_of_eq K (by ext; simp)
  have hmap : e ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 2)) K) + MvPolynomial.X 1) =
      Polynomial.C (1 : MvPolynomial (Fin (n + 1)) K) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) := by
    simp only [map_add, hX0, hX1, map_one, one_mul]
  set p : Polynomial (MvPolynomial (Fin (n + 1)) K) :=
    Polynomial.C (1 : MvPolynomial (Fin (n + 1)) K) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K)
  have hdeg : p.natDegree = 1 := natDegree_C_mul_X_add_C_eq_one one_ne_zero _
  have hp_ne : p ≠ 0 := by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg.symm
  have hC_unit : ∀ c : MvPolynomial (Fin (n + 1)) K, Polynomial.C c ∣ p → IsUnit c := by
    rintro c ⟨r, hr⟩
    have h1 : (1 : MvPolynomial (Fin (n + 1)) K) = c * r.coeff 1 := by
      have := congrArg (fun g => g.coeff 1) hr
      simpa [p, Polynomial.coeff_C_mul] using this
    exact isUnit_iff_exists_inv.mpr ⟨r.coeff 1, h1.symm⟩
  have hp_irr : Irreducible p := by
    refine ⟨?_, ?_⟩
    · intro hunit
      rcases hunit with ⟨u, hu⟩
      have hmul : p * (↑u⁻¹ : Polynomial (MvPolynomial (Fin (n + 1)) K)) = 1 := by
        rw [← hu]; simp
      have hne : (↑u⁻¹ : Polynomial (MvPolynomial (Fin (n + 1)) K)) ≠ 0 := Units.ne_zero _
      have := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul hp_ne hne, Polynomial.natDegree_one, hdeg] at this
      omega
    · intro a b hab
      have ha : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hab; exact hp_ne hab
      have hb : b ≠ 0 := by intro hz; rw [hz, mul_zero] at hab; exact hp_ne hab
      have hdeg_ab : 1 = a.natDegree + b.natDegree := by
        have := congrArg Polynomial.natDegree hab
        rwa [hdeg, Polynomial.natDegree_mul ha hb] at this
      rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
        exact (hC_unit (a.coeff 0) ⟨b, by rwa [← Polynomial.eq_C_of_natDegree_eq_zero ha0]⟩).map Polynomial.C
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact (hC_unit (b.coeff 0) ⟨a, by
          rw [hab, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hb0]⟩).map Polynomial.C
  have h_irr : Irreducible ((MvPolynomial.X 0 : MvPolynomial (Fin (n + 2)) K) + MvPolynomial.X 1) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mp (by change Irreducible (e _); rw [hmap]; exact hp_irr)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp h_irr

/-- y₁ + y₂ is prime in Y4 K over any field K. -/
theorem y1_add_y2_prime : Prime (y4_1 K + y4_2 K) :=
  prime_X0_add_X1 K

/-- When y₂ = -y₁, s₁ s₂ - 9 s₃ evaluates to 8 y₁² y₃. -/
theorem s1s2_minus_9s3_at_neg :
    MvPolynomial.aeval (fun i : Fin 4 =>
      if i = 1 then -(MvPolynomial.X 0 : Y4 K) else MvPolynomial.X i)
      (s1_4 K * s2_4 K - 9 * s3_4 K) =
    8 * (y4_1 K) ^ 2 * y4_3 K := by
  simp only [s1_4, s2_4, s3_4, y4_1, y4_2, y4_3, map_sub, map_add, map_mul, map_ofNat,
             MvPolynomial.aeval_X]
  simp
  ring

/-- The discriminant Δ_{y₄} is not divisible by (y₁ + y₂)² when char K ≠ 2. -/
theorem not_sq_y1_add_y2_dvd_disc (h2 : (2 : K) ≠ 0) :
    ¬ ((y4_1 K + y4_2 K) ^ 2 ∣
      (s1_4 K * s2_4 K - 3 * s3_4 K) ^ 2 - 4 * s1_4 K * s2_4 K * s3_4 K) := by
  rintro ⟨m, hm⟩
  rw [disc_y4_eq_product] at hm
  have hsum_ne : y4_1 K + y4_2 K ≠ 0 := (y1_add_y2_prime K).ne_zero
  have hcancel : (y4_2 K + y4_3 K) * (y4_3 K + y4_1 K) * (s1_4 K * s2_4 K - 9 * s3_4 K) =
      (y4_1 K + y4_2 K) * m := by
    apply mul_left_cancel₀ hsum_ne
    calc (y4_1 K + y4_2 K) * ((y4_2 K + y4_3 K) * (y4_3 K + y4_1 K) * (s1_4 K * s2_4 K - 9 * s3_4 K))
        = (y4_1 K + y4_2 K) * (y4_2 K + y4_3 K) * (y4_3 K + y4_1 K) * (s1_4 K * s2_4 K - 9 * s3_4 K) := by ring
      _ = (y4_1 K + y4_2 K) ^ 2 * m := hm
      _ = (y4_1 K + y4_2 K) * ((y4_1 K + y4_2 K) * m) := by ring
  let σ : Y4 K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (![1, -1, Polynomial.X, 0] : Fin 4 → Polynomial K)
  have hσ := congrArg σ hcancel
  have hσ_rhs : σ ((y4_1 K + y4_2 K) * m) = 0 := by
    simp [σ, y4_1, y4_2]
  have hσ_lhs : σ ((y4_2 K + y4_3 K) * (y4_3 K + y4_1 K) * (s1_4 K * s2_4 K - 9 * s3_4 K)) =
      (8 : Polynomial K) * Polynomial.X ^ 3 - 8 * Polynomial.X := by
    simp [σ, s1_4, s2_4, s3_4, y4_1, y4_2, y4_3]
    ring
  rw [hσ_lhs, hσ_rhs] at hσ
  have hc3 := congrArg (fun p : Polynomial K => p.coeff 3) hσ
  simp only [Polynomial.coeff_sub, Polynomial.coeff_zero] at hc3
  have h8 : (8 : K) = 0 := by
    simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc3
  have h8_ne : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * (2 * 2) := by norm_num
    rw [this]
    exact mul_ne_zero h2 (mul_ne_zero h2 h2)
  exact h8_ne h8

/-- Irreducibility of gPoly4 in characteristic ≠ 2. -/
theorem gPoly4_irreducible (h2 : (2 : K) ≠ 0) : Irreducible (gPoly4 K) := by
  let e1 : Y4 K ≃ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
    (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 4) 3)).trans (MvPolynomial.finSuccEquiv K 3)
  suffices h : Irreducible (e1 (gPoly4 K)) by
    exact (MulEquiv.irreducible_iff e1.toRingEquiv.toMulEquiv).mp h
  let s1_3 : MvPolynomial (Fin 3) K := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
  let s2_3 : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 2 * MvPolynomial.X 0
  let s3_3 : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  set p : Polynomial (MvPolynomial (Fin 3) K) :=
    Polynomial.C s2_3 * Polynomial.X ^ 2 +
    Polynomial.C (s1_3 * s2_3 - 3 * s3_3) * Polynomial.X +
    Polynomial.C (s1_3 * s3_3)
  have hY0 : e1 (y4_1 K) = Polynomial.C (MvPolynomial.X 2) := by
    change MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 3) (MvPolynomial.X 0)) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
    exact finSuccEquiv_X_succ_of_eq K (by decide)
  have hY1 : e1 (y4_2 K) = Polynomial.C (MvPolynomial.X 0) := by
    change MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 3) (MvPolynomial.X 1)) = _
    rw [MvPolynomial.rename_X, show Equiv.swap (0 : Fin 4) 3 1 = 1 by decide]
    exact finSuccEquiv_X_succ_of_eq K (by decide)
  have hY2 : e1 (y4_3 K) = Polynomial.C (MvPolynomial.X 1) := by
    change MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 3) (MvPolynomial.X 2)) = _
    rw [MvPolynomial.rename_X, show Equiv.swap (0 : Fin 4) 3 2 = 2 by decide]
    exact finSuccEquiv_X_succ_of_eq K (by decide)
  have hY3 : e1 (y4_4 K) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 3) (MvPolynomial.X 3)) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact MvPolynomial.finSuccEquiv_X_zero
  have hp : e1 (gPoly4 K) = p := by
    simp only [gPoly4, p, s1_3, s2_3, s3_3, map_sub, map_add, map_mul, map_ofNat,
               hY0, hY1, hY2, hY3]
    ring
  rw [hp]
  have hs2_ne : s2_3 ≠ 0 := by
    intro hz
    have hev := congrArg (MvPolynomial.eval (![(1 : K), 1, 0] : Fin 3 → K)) hz
    simp [s2_3] at hev
  have hdeg2 : p.natDegree = 2 := by
    have hq : p = Polynomial.C s2_3 * Polynomial.X ^ 2 +
        (Polynomial.C (s1_3 * s2_3 - 3 * s3_3) * Polynomial.X +
         Polynomial.C (s1_3 * s3_3)) := by
      simp [p, add_assoc]
    rw [hq]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow 2 s2_3 hs2_ne
    · rw [Polynomial.natDegree_C_mul_X_pow 2 s2_3 hs2_ne]
      have hle1 : (Polynomial.C (s1_3 * s2_3 - 3 * s3_3) * Polynomial.X +
          Polynomial.C (s1_3 * s3_3)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
        exact le_trans Polynomial.natDegree_mul_le
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
      omega
  have hp_ne : p ≠ 0 := by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg2; exact absurd hdeg2 (by norm_num)
  have hC_unit : ∀ c : MvPolynomial (Fin 3) K, Polynomial.C c ∣ p → IsUnit c := by
    rintro c ⟨r, hr⟩
    have hc2 : s2_3 = c * r.coeff 2 := by
      have := congrArg (fun f => f.coeff 2) hr
      simpa [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
    have hc0 : s1_3 * s3_3 = c * r.coeff 0 := by
      have := congrArg (fun f => f.coeff 0) hr
      simpa [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
    have hs2_irr : Irreducible s2_3 := s2_three_vars_irreducible K
    rcases hs2_irr.isUnit_or_isUnit hc2 with huc | hur2
    · exact huc
    · exfalso
      rcases hur2 with ⟨u2, hu2⟩
      have hc_eq : c = s2_3 * (↑u2⁻¹ : MvPolynomial (Fin 3) K) := by
        calc c = c * ((↑u2 : MvPolynomial (Fin 3) K) * ↑u2⁻¹) := by simp
          _ = (c * r.coeff 2) * ↑u2⁻¹ := by rw [← mul_assoc, hu2]
          _ = s2_3 * ↑u2⁻¹ := by rw [← hc2]
      have hs2_prime : Prime s2_3 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hs2_irr
      have hdiv : s2_3 ∣ s1_3 * s3_3 :=
        ⟨(↑u2⁻¹ : MvPolynomial (Fin 3) K) * r.coeff 0, by rw [hc0, hc_eq]; ring⟩
      have hnot_dvd_deg1 : ∀ (φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K)
          (g : MvPolynomial (Fin 3) K),
          φ s2_3 = Polynomial.X ^ 2 → φ g ≠ 0 → (φ g).natDegree ≤ 1 → ¬ (s2_3 ∣ g) := by
        intro φ g hφs hφg_ne hφg_deg ⟨q, hq⟩
        have h1 := congrArg φ hq
        rw [map_mul, hφs] at h1
        have hq_ne : φ q ≠ 0 := by intro hz; rw [hz, mul_zero] at h1; exact hφg_ne h1
        have hdeg := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq_ne,
            Polynomial.natDegree_X_pow] at hdeg
        omega
      let φ01 : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval (![Polynomial.X, Polynomial.X, 0] : Fin 3 → Polynomial K)
      let φ12 : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval (![0, Polynomial.X, Polynomial.X] : Fin 3 → Polynomial K)
      have hφ01_s2 : φ01 s2_3 = Polynomial.X ^ 2 := by simp [φ01, s2_3]; ring
      have hφ12_s2 : φ12 s2_3 = Polynomial.X ^ 2 := by simp [φ12, s2_3]; ring
      rcases hs2_prime.dvd_or_dvd hdiv with hd1 | hd3
      · refine hnot_dvd_deg1 φ01 s1_3 hφ01_s2 ?_ ?_ hd1
        · have hval : φ01 s1_3 = Polynomial.C (2 : K) * Polynomial.X := by
            simp [φ01, s1_3]
            rw [map_ofNat Polynomial.C 2]; ring
          rw [hval]
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr h2) Polynomial.X_ne_zero
        · have hval : φ01 s1_3 = Polynomial.C (2 : K) * Polynomial.X := by
            simp [φ01, s1_3]
            rw [map_ofNat Polynomial.C 2]; ring
          rw [hval, Polynomial.natDegree_C_mul_X _ h2]
      · rcases hs2_prime.dvd_or_dvd hd3 with hd01 | hd2
        · rcases hs2_prime.dvd_or_dvd hd01 with hd0 | hd1'
          · refine hnot_dvd_deg1 φ01 (MvPolynomial.X 0) hφ01_s2 ?_ ?_ hd0
            · simp [φ01]
            · simp [φ01]
          · refine hnot_dvd_deg1 φ01 (MvPolynomial.X 1) hφ01_s2 ?_ ?_ hd1'
            · simp [φ01]
            · simp [φ01]
        · refine hnot_dvd_deg1 φ12 (MvPolynomial.X 2) hφ12_s2 ?_ ?_ hd2
          · simp [φ12]
          · simp [φ12]
  refine ⟨?_, ?_⟩
  · intro hunit
    rcases hunit with ⟨u, hu⟩
    have hmul : p * (↑u⁻¹ : Polynomial (MvPolynomial (Fin 3) K)) = 1 := by rw [← hu]; simp
    have hne : (↑u⁻¹ : Polynomial (MvPolynomial (Fin 3) K)) ≠ 0 := Units.ne_zero _
    have := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hp_ne hne, Polynomial.natDegree_one, hdeg2] at this
    omega
  · intro a b hab
    have ha : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hab; exact hp_ne hab
    have hb : b ≠ 0 := by intro hz; rw [hz, mul_zero] at hab; exact hp_ne hab
    have hdeg_ab : 2 = a.natDegree + b.natDegree := by
      have := congrArg Polynomial.natDegree hab
      rwa [hdeg2, Polynomial.natDegree_mul ha hb] at this
    rcases (by omega : a.natDegree = 0 ∨ a.natDegree = 1 ∨ b.natDegree = 0) with ha0 | ha1 | hb0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact (hC_unit (a.coeff 0) ⟨b, by rwa [← Polynomial.eq_C_of_natDegree_eq_zero ha0]⟩).map Polynomial.C
    · exfalso
      have hb1 : b.natDegree = 1 := by omega
      have hcoeff2 : s2_3 = a.coeff 1 * b.coeff 1 := by
        have h2' := congrArg (fun f => f.coeff 2) hab
        have hmul2 : (a * b).coeff 2 = a.coeff 1 * b.coeff 1 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have ha2 : a.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hb2 : b.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [ha2, hb2]
        rw [hmul2] at h2'
        simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h2'
      have hcoeff1 : s1_3 * s2_3 - 3 * s3_3 =
          a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
        have h1' := congrArg (fun f => f.coeff 1) hab
        have hmul1 : (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
              Finset.sum_range_succ, Finset.sum_range_one]
          simp [add_comm]
        rw [hmul1] at h1'
        simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h1'
      have hcoeff0 : s1_3 * s3_3 = a.coeff 0 * b.coeff 0 := by
        have h0' := congrArg (fun f => f.coeff 0) hab
        have hmul0 : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
          simp [Polynomial.coeff_mul]
        rw [hmul0] at h0'
        simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h0'
      let D : MvPolynomial (Fin 3) K := a.coeff 1 * b.coeff 0 - a.coeff 0 * b.coeff 1
      have hdisc_sq : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) K) *
          (MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0) *
          (s1_3 * s2_3 - 9 * s3_3) = D ^ 2 := by
        have h1 : (s1_3 * s2_3 - 3 * s3_3) ^ 2 - 4 * s1_3 * s2_3 * s3_3 = D ^ 2 := by
          dsimp only [D]
          rw [hcoeff1, show 4 * s1_3 * s2_3 * s3_3 = 4 * s2_3 * (s1_3 * s3_3) by ring,
              hcoeff2, hcoeff0]
          ring
        rw [← h1]
        simp only [s1_3, s2_3, s3_3]
        ring
      have hp01 : Prime ((MvPolynomial.X 0 : MvPolynomial (Fin 3) K) + MvPolynomial.X 1) :=
        prime_X0_add_X1 K
      have hdvd_D2 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ∣ D ^ 2 := by
        rw [← hdisc_sq]
        refine ⟨(MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0) *
          (s1_3 * s2_3 - 9 * s3_3), ?_⟩
        ring
      have hdvd_D : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ∣ D :=
        hp01.dvd_of_dvd_pow hdvd_D2
      rcases hdvd_D with ⟨q, hq⟩
      have hcancel : (MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) K) *
          (MvPolynomial.X 2 + MvPolynomial.X 0) * (s1_3 * s2_3 - 9 * s3_3) =
          (MvPolynomial.X 0 + MvPolynomial.X 1) * q ^ 2 := by
        apply mul_left_cancel₀ hp01.ne_zero
        calc (MvPolynomial.X 0 + MvPolynomial.X 1) *
              ((MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0) *
                (s1_3 * s2_3 - 9 * s3_3))
            = (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 1 + MvPolynomial.X 2) *
                (MvPolynomial.X 2 + MvPolynomial.X 0) * (s1_3 * s2_3 - 9 * s3_3) := by ring
          _ = D ^ 2 := hdisc_sq
          _ = (MvPolynomial.X 0 + MvPolynomial.X 1) * ((MvPolynomial.X 0 + MvPolynomial.X 1) * q ^ 2) := by
                rw [hq]; ring
      let σ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
        MvPolynomial.aeval (![1, -1, Polynomial.X] : Fin 3 → Polynomial K)
      have hσ := congrArg σ hcancel
      have hσ_rhs : σ ((MvPolynomial.X 0 + MvPolynomial.X 1) * q ^ 2) = 0 := by
        simp [σ]
      have hσ_lhs : σ ((MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0) *
          (s1_3 * s2_3 - 9 * s3_3)) =
          (8 : Polynomial K) * Polynomial.X ^ 3 - 8 * Polynomial.X := by
        simp [σ, s1_3, s2_3, s3_3]
        ring
      rw [hσ_lhs, hσ_rhs] at hσ
      have hc3 := congrArg (fun f : Polynomial K => f.coeff 3) hσ
      simp only [Polynomial.coeff_sub, Polynomial.coeff_zero] at hc3
      have h8 : (8 : K) = 0 := by
        simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X] using hc3
      have h8_ne : (8 : K) ≠ 0 := by
        have : (8 : K) = 2 * (2 * 2) := by norm_num
        rw [this]
        exact mul_ne_zero h2 (mul_ne_zero h2 h2)
      exact h8_ne h8
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      exact (hC_unit (b.coeff 0) ⟨a, by
        rw [hab, mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero hb0]⟩).map Polynomial.C

/-- Subspace obstruction (1,0): h₃ = x₂ y₃ y₄ + x₃ y₂ y₄ + x₄ y₂ y₃ is irreducible. -/
theorem h3_irreducible_for_case10 : Irreducible (h3Poly K) :=
  h3_irreducible K

/-- Subspace obstruction (1,1): vanishing on {x₁ = y₂ = 0} gives y₁² x₂² x₃ x₄ y₃ y₄. -/
theorem F8_vanishes_x1_y2 :
    MvPolynomial.aeval
      (fun i : Fin 8 => if i = 0 ∨ i = 5 then (0 : R8 K) else MvPolynomial.X i)
      (F8 K) =
    (y1 K) ^ 2 * (x2 K) ^ 2 * x3 K * x4 K * y3 K * y4 K := by
  simp [F8, aPoly, bPoly, x1, x2, x3, x4, y1, y2, y3, y4]
  ring

end

end Perm4S2
