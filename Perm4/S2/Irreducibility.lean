import Mathlib

namespace Perm4S2

noncomputable section

variable (K : Type*) [Field K]

/-- Four-variable polynomial ring with ordering 0 ↦ y₄, 1 ↦ x₃, 2 ↦ x₄, 3 ↦ y₃. -/
abbrev R4 := MvPolynomial (Fin 4) K

def qPoly : R4 K := MvPolynomial.X 1 * MvPolynomial.X 0 + MvPolynomial.X 2 * MvPolynomial.X 3

lemma natDegree_C_mul_X_add_C_eq_one {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (ha : a ≠ 0) (b : R) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X a ha
  · rw [Polynomial.natDegree_C_mul_X a ha, Polynomial.natDegree_C]
    exact zero_lt_one

lemma finSuccEquiv_X_succ_of_eq {n : ℕ} {i : Fin (n + 1)} {j : Fin n} (h : i = j.succ) :
    MvPolynomial.finSuccEquiv K n (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X j) := by
  subst h; exact MvPolynomial.finSuccEquiv_X_succ

/-- Every coordinate variable X i is prime in MvPolynomial (Fin (n + 1)) K. -/
lemma prime_X_mv {n : ℕ} (i : Fin (n + 1)) :
    Prime (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K) := by
  let σ := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin (n + 1)) i)
  have h0 : Prime (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) := by
    let e := MvPolynomial.finSuccEquiv K n
    have : Prime (e (MvPolynomial.X 0)) := by
      rw [MvPolynomial.finSuccEquiv_X_zero]
      exact Polynomial.prime_X
    exact (MulEquiv.prime_iff e.toMulEquiv).mp this
  have hσ : σ (MvPolynomial.X 0) = MvPolynomial.X i := by simp [σ]
  rw [← hσ]
  exact (MulEquiv.prime_iff σ.toMulEquiv).mpr h0

/-- Irreducibility of q = x₃ y₄ + x₄ y₃ in R4 K. -/
theorem qPoly_irreducible : Irreducible (qPoly K) := by
  let e1 := MvPolynomial.finSuccEquiv K 3
  suffices h : Irreducible (e1 (qPoly K)) by
    exact (MulEquiv.irreducible_iff e1.toMulEquiv).mp h
  have hX0 : e1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX2 : e1 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX3 : e1 (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hp : e1 (qPoly K) =
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * Polynomial.X +
      Polynomial.C ((MvPolynomial.X 1 : MvPolynomial (Fin 3) K) * MvPolynomial.X 2) := by
    simp only [qPoly, map_add, map_mul, hX0, hX1, hX2, hX3]
  rw [hp]
  set p : Polynomial (MvPolynomial (Fin 3) K) :=
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2)
  have hX0_ne : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hdeg : p.natDegree = 1 := natDegree_C_mul_X_add_C_eq_one hX0_ne _
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg.symm
  have hC_unit : ∀ c : MvPolynomial (Fin 3) K, Polynomial.C c ∣ p → IsUnit c := by
    rintro c ⟨r, hr⟩
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = c * r.coeff 1 := by
      have := congrArg (fun f => f.coeff 1) hr
      simpa [p, Polynomial.coeff_C_mul] using this
    have h0 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) * MvPolynomial.X 2 = c * r.coeff 0 := by
      have := congrArg (fun f => f.coeff 0) hr
      simpa [p, Polynomial.coeff_C_mul] using this
    rcases (prime_X_mv K (0 : Fin 3)).irreducible.isUnit_or_isUnit h1 with huc | hur1
    · exact huc
    · rcases hur1 with ⟨u, hu_eq⟩
      have hc_eq : c = MvPolynomial.X 0 * (↑u⁻¹ : MvPolynomial (Fin 3) K) := by
        calc c = c * ((↑u : MvPolynomial (Fin 3) K) * ↑u⁻¹) := by simp
          _ = (c * r.coeff 1) * ↑u⁻¹ := by rw [← mul_assoc, hu_eq]
          _ = MvPolynomial.X 0 * ↑u⁻¹ := by rw [← h1]
      rw [hc_eq] at h0
      have heval := congrArg (MvPolynomial.eval (![0, 1, 1] : Fin 3 → K)) h0
      simp at heval
  refine ⟨?_, ?_⟩
  · intro hunit
    rcases hunit with ⟨u, hu⟩
    have hmul : p * (↑u⁻¹ : Polynomial (MvPolynomial (Fin 3) K)) = 1 := by rw [← hu]; simp
    have hne : (↑u⁻¹ : Polynomial (MvPolynomial (Fin 3) K)) ≠ 0 := Units.ne_zero _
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

theorem qPoly_prime : Prime (qPoly K) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (qPoly_irreducible K)

/-- Irreducibility of s₂(y₁, y₂, y₃) = y₁ y₂ + y₂ y₃ + y₃ y₁ over a field K. -/
theorem s2_three_vars_irreducible :
    Irreducible
      (MvPolynomial.X 0 * MvPolynomial.X 1 +
       MvPolynomial.X 1 * MvPolynomial.X 2 +
       MvPolynomial.X 2 * MvPolynomial.X 0 : MvPolynomial (Fin 3) K) := by
  let e1 := MvPolynomial.finSuccEquiv K 2
  set f : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 2 * MvPolynomial.X 0
  suffices h : Irreducible (e1 f) by
    exact (MulEquiv.irreducible_iff e1.toMulEquiv).mp h
  have hX0 : e1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX2 : e1 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hp : e1 f =
      Polynomial.C ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.X 1) * Polynomial.X +
      Polynomial.C ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1) := by
    simp only [f, map_add, map_mul, hX0, hX1, hX2]
    ring
  rw [hp]
  set u : MvPolynomial (Fin 2) K := MvPolynomial.X 0 + MvPolynomial.X 1
  set v : MvPolynomial (Fin 2) K := MvPolynomial.X 0 * MvPolynomial.X 1
  have hu_ne : u ≠ 0 := by
    intro hz; have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → K)) hz; simp [u] at this
  have hdeg : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 :=
    natDegree_C_mul_X_add_C_eq_one hu_ne _
  have hp_ne : Polynomial.C u * Polynomial.X + Polynomial.C v ≠ 0 := by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg.symm
  have hC_unit : ∀ c : MvPolynomial (Fin 2) K,
      Polynomial.C c ∣ Polynomial.C u * Polynomial.X + Polynomial.C v → IsUnit c := by
    rintro c ⟨r, hr⟩
    have h1 : u = c * r.coeff 1 := by
      have := congrArg (fun g => g.coeff 1) hr
      simpa [Polynomial.coeff_C_mul] using this
    have h0 : v = c * r.coeff 0 := by
      have := congrArg (fun g => g.coeff 0) hr
      simpa [Polynomial.coeff_C_mul] using this
    let e2 := MvPolynomial.finSuccEquiv K 1
    have hY0 : e2 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hY1 : e2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := finSuccEquiv_X_succ_of_eq K (by decide)
    have he2 : Polynomial.C (1 : MvPolynomial (Fin 1) K) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) = e2 c * e2 (r.coeff 1) := by
      have := congrArg e2 h1
      simpa [u, map_add, map_mul, hY0, hY1] using this
    have hdeg_lhs : (Polynomial.C (1 : MvPolynomial (Fin 1) K) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) K)).natDegree = 1 :=
      natDegree_C_mul_X_add_C_eq_one one_ne_zero _
    have hlhs_ne : Polynomial.C (1 : MvPolynomial (Fin 1) K) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg_lhs; exact one_ne_zero hdeg_lhs.symm
    have hc_ne : e2 c ≠ 0 := by
      intro hz; rw [hz, zero_mul] at he2; exact hlhs_ne he2
    have hr1_ne : e2 (r.coeff 1) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at he2; exact hlhs_ne he2
    have hdeg2 : 1 = (e2 c).natDegree + (e2 (r.coeff 1)).natDegree := by
      have := congrArg Polynomial.natDegree he2
      rwa [hdeg_lhs, Polynomial.natDegree_mul hc_ne hr1_ne] at this
    rcases (by omega : (e2 c).natDegree = 0 ∨ (e2 (r.coeff 1)).natDegree = 0) with hc0 | hr0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hc0] at he2
      have hcoeff : (1 : MvPolynomial (Fin 1) K) = (e2 c).coeff 0 * (e2 (r.coeff 1)).coeff 1 := by
        have := congrArg (fun g => g.coeff 1) he2
        simpa [Polynomial.coeff_C_mul] using this
      have hu0 : IsUnit ((e2 c).coeff 0) :=
        isUnit_iff_exists_inv.mpr ⟨(e2 (r.coeff 1)).coeff 1, hcoeff.symm⟩
      have hu_e2 : IsUnit (e2 c) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc0]; exact hu0.map Polynomial.C
      simpa using hu_e2.map e2.symm.toRingHom
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hr0] at he2
      have hcoeff : (1 : MvPolynomial (Fin 1) K) = (e2 c).coeff 1 * (e2 (r.coeff 1)).coeff 0 := by
        have := congrArg (fun g => g.coeff 1) he2
        simpa [Polynomial.coeff_mul_C] using this
      have hu0 : IsUnit ((e2 (r.coeff 1)).coeff 0) :=
        isUnit_iff_exists_inv'.mpr ⟨(e2 c).coeff 1, hcoeff.symm⟩
      have hu_r1 : IsUnit (r.coeff 1) := by
        have hu_e2 : IsUnit (e2 (r.coeff 1)) := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hr0]; exact hu0.map Polynomial.C
        simpa using hu_e2.map e2.symm.toRingHom
      rcases hu_r1 with ⟨unit0, hunit_eq⟩
      have hc_eq : c = u * (↑unit0⁻¹ : MvPolynomial (Fin 2) K) := by
        calc c = c * ((↑unit0 : MvPolynomial (Fin 2) K) * ↑unit0⁻¹) := by simp
          _ = (c * r.coeff 1) * ↑unit0⁻¹ := by rw [← mul_assoc, hunit_eq]
          _ = u * ↑unit0⁻¹ := by rw [← h1]
      rw [hc_eq] at h0
      have heval := congrArg (MvPolynomial.eval (![(1 : K), -1] : Fin 2 → K)) h0
      simp [u, v] at heval
  refine ⟨?_, ?_⟩
  · intro hunit
    rcases hunit with ⟨unit0, hunit_eq⟩
    have hmul : (Polynomial.C u * Polynomial.X + Polynomial.C v) *
        (↑unit0⁻¹ : Polynomial (MvPolynomial (Fin 2) K)) = 1 := by rw [← hunit_eq]; simp
    have hne : (↑unit0⁻¹ : Polynomial (MvPolynomial (Fin 2) K)) ≠ 0 := Units.ne_zero _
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

/-- The 6-variable polynomial h₃ = x₂ y₃ y₄ + x₃ y₂ y₄ + x₄ y₂ y₃
    appearing in F₈|_{x₁ = 0}, with ordering 0 ↦ x₂, 1 ↦ x₃, 2 ↦ x₄, 3 ↦ y₂, 4 ↦ y₃, 5 ↦ y₄. -/
def h3Poly : MvPolynomial (Fin 6) K :=
  MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 +
  MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 5 +
  MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4

/-- Irreducibility of h₃ = x₂ y₃ y₄ + x₃ y₂ y₄ + x₄ y₂ y₃ in K[x₂, x₃, x₄, y₂, y₃, y₄]. -/
theorem h3_irreducible : Irreducible (h3Poly K) := by
  let e1 := MvPolynomial.finSuccEquiv K 5
  suffices h : Irreducible (e1 (h3Poly K)) by
    exact (MulEquiv.irreducible_iff e1.toMulEquiv).mp h
  set u : MvPolynomial (Fin 5) K := MvPolynomial.X 3 * MvPolynomial.X 4
  set v : MvPolynomial (Fin 5) K :=
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 +
    MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
  have hX0 : e1 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX2 : e1 (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX3 : e1 (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX4 : e1 (MvPolynomial.X 4) = Polynomial.C (MvPolynomial.X 3) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hX5 : e1 (MvPolynomial.X 5) = Polynomial.C (MvPolynomial.X 4) := finSuccEquiv_X_succ_of_eq K (by decide)
  have hp : e1 (h3Poly K) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    simp only [h3Poly, u, v, map_add, map_mul, hX0, hX1, hX2, hX3, hX4, hX5]
    ring
  rw [hp]
  have hu_ne : u ≠ 0 := by
    intro hz; have := congrArg (MvPolynomial.eval (![0, 0, 0, 1, 1] : Fin 5 → K)) hz
    simp [u] at this
  have hdeg : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 :=
    natDegree_C_mul_X_add_C_eq_one hu_ne _
  have hp_ne : Polynomial.C u * Polynomial.X + Polynomial.C v ≠ 0 := by
    intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; exact one_ne_zero hdeg.symm
  have hC_unit : ∀ c : MvPolynomial (Fin 5) K,
      Polynomial.C c ∣ Polynomial.C u * Polynomial.X + Polynomial.C v → IsUnit c := by
    rintro c ⟨r, hr⟩
    have h1 : u = c * r.coeff 1 := by
      have := congrArg (fun g => g.coeff 1) hr
      simpa [Polynomial.coeff_C_mul] using this
    have h0 : v = c * r.coeff 0 := by
      have := congrArg (fun g => g.coeff 0) hr
      simpa [Polynomial.coeff_C_mul] using this
    by_contra hnu
    have hc_ne : c ≠ 0 := by
      intro hz; rw [hz, zero_mul] at h1; exact hu_ne h1
    obtain ⟨q, hq_irr, hq_dvd_c⟩ := WfDvdMonoid.exists_irreducible_factor hnu hc_ne
    have hq_dvd_u : q ∣ MvPolynomial.X 3 * MvPolynomial.X 4 :=
      dvd_trans hq_dvd_c ⟨r.coeff 1, h1⟩
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_dvd_v : q ∣ v := dvd_trans hq_dvd_c ⟨r.coeff 0, h0⟩
    rcases hq_prime.dvd_or_dvd hq_dvd_u with hq3 | hq4
    · have hX3_dvd_q : (MvPolynomial.X 3 : MvPolynomial (Fin 5) K) ∣ q := by
        rcases hq3 with ⟨t, ht⟩
        rcases (prime_X_mv K (3 : Fin 5)).irreducible.isUnit_or_isUnit ht with hqu | htu
        · exact absurd hqu hq_irr.not_isUnit
        · rcases htu with ⟨tu, htu_eq⟩
          refine ⟨(↑tu⁻¹ : MvPolynomial (Fin 5) K), ?_⟩
          calc q = q * ((↑tu : MvPolynomial (Fin 5) K) * ↑tu⁻¹) := by simp
            _ = (q * t) * ↑tu⁻¹ := by rw [← mul_assoc, htu_eq]
            _ = MvPolynomial.X 3 * ↑tu⁻¹ := by rw [← ht]
      rcases dvd_trans hX3_dvd_q hq_dvd_v with ⟨s, hs⟩
      have heval := congrArg (MvPolynomial.eval (![1, 0, 1, 0, 1] : Fin 5 → K)) hs
      simp [v] at heval
    · have hX4_dvd_q : (MvPolynomial.X 4 : MvPolynomial (Fin 5) K) ∣ q := by
        rcases hq4 with ⟨t, ht⟩
        rcases (prime_X_mv K (4 : Fin 5)).irreducible.isUnit_or_isUnit ht with hqu | htu
        · exact absurd hqu hq_irr.not_isUnit
        · rcases htu with ⟨tu, htu_eq⟩
          refine ⟨(↑tu⁻¹ : MvPolynomial (Fin 5) K), ?_⟩
          calc q = q * ((↑tu : MvPolynomial (Fin 5) K) * ↑tu⁻¹) := by simp
            _ = (q * t) * ↑tu⁻¹ := by rw [← mul_assoc, htu_eq]
            _ = MvPolynomial.X 4 * ↑tu⁻¹ := by rw [← ht]
      rcases dvd_trans hX4_dvd_q hq_dvd_v with ⟨s, hs⟩
      have heval := congrArg (MvPolynomial.eval (![0, 1, 1, 1, 0] : Fin 5 → K)) hs
      simp [v] at heval
  refine ⟨?_, ?_⟩
  · intro hunit
    rcases hunit with ⟨unit0, hunit_eq⟩
    have hmul : (Polynomial.C u * Polynomial.X + Polynomial.C v) *
        (↑unit0⁻¹ : Polynomial (MvPolynomial (Fin 5) K)) = 1 := by rw [← hunit_eq]; simp
    have hne : (↑unit0⁻¹ : Polynomial (MvPolynomial (Fin 5) K)) ≠ 0 := Units.ne_zero _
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

/-! ### Homogeneous Scaling & Non-Divisibility by q -/

def IsLinearForm (f : R4 K) : Prop :=
  ∃ c0 c1 c2 c3 : K,
    f = MvPolynomial.C c0 * MvPolynomial.X 0 + MvPolynomial.C c1 * MvPolynomial.X 1 +
        MvPolynomial.C c2 * MvPolynomial.X 2 + MvPolynomial.C c3 * MvPolynomial.X 3

def scaleHom : R4 K →ₐ[K] Polynomial (R4 K) :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (MvPolynomial.X i))

theorem scaleHom_linear {f : R4 K} (hf : IsLinearForm K f) :
    scaleHom K f = Polynomial.X * Polynomial.C f := by
  rcases hf with ⟨c0, c1, c2, c3, rfl⟩
  simp [scaleHom]
  ring

theorem scaleHom_qPoly :
    scaleHom K (qPoly K) = Polynomial.X ^ 2 * Polynomial.C (qPoly K) := by
  simp [scaleHom, qPoly]
  ring

theorem not_qPoly_dvd_linear {f : R4 K} (hf : IsLinearForm K f) (hne : f ≠ 0) :
    ¬ (qPoly K ∣ f) := by
  rintro ⟨g, hg⟩
  have hs := congrArg (scaleHom K) hg
  rw [scaleHom_linear K hf, map_mul, scaleHom_qPoly K] at hs
  have hc := congrArg (fun p => p.coeff 1) hs
  have hlhs : (Polynomial.X * Polynomial.C f).coeff 1 = f := by simp
  have hrhs : (Polynomial.X ^ 2 * Polynomial.C (qPoly K) * scaleHom K g).coeff 1 = 0 := by
    rw [pow_two, mul_assoc, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  rw [hlhs, hrhs] at hc
  exact hne hc

theorem not_qPoly_dvd_mul_three_linear {f1 f2 f3 : R4 K}
    (h1 : IsLinearForm K f1) (h2 : IsLinearForm K f2) (h3 : IsLinearForm K f3)
    (hne1 : f1 ≠ 0) (hne2 : f2 ≠ 0) (hne3 : f3 ≠ 0) :
    ¬ (qPoly K ∣ f1 * f2 * f3) := by
  intro hdvd
  have hp := qPoly_prime K
  rcases hp.dvd_or_dvd hdvd with h12 | h3'
  · rcases hp.dvd_or_dvd h12 with h1' | h2'
    · exact not_qPoly_dvd_linear K h1 hne1 h1'
    · exact not_qPoly_dvd_linear K h2 hne2 h2'
  · exact not_qPoly_dvd_linear K h3 hne3 h3'

end

end Perm4S2
