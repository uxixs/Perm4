import Mathlib
import Perm4.BidegreeAndAbsorption

open Matrix BigOperators

namespace Perm4.OuterNorm

noncomputable section

variable {K : Type*} [Field K]

/-- Permanent of an n × n matrix over a commutative semiring. -/
def permN {n : ℕ} {R : Type*} [CommSemiring R] (M : Fin n × Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (i, σ i)

/-! ### Part 1: RREF Pivot Existence for Any Subspace of (Fin m → K) -/

/-- For any subspace L ≤ (Fin m → K) of dimension d, there exists a pivot set Piv ⊆ Fin m
    of cardinality d and a family of vectors e : Piv → L such that:
    (1) e p p = 1,
    (2) e p q = 0 for all q < p,
    (3) e p q = 0 for all q ∈ Piv with q ≠ p. -/
theorem exists_rref_pivots {m : ℕ} (L : Submodule K (Fin m → K)) :
    ∃ (Piv : Finset (Fin m)) (e : Fin m → (Fin m → K)),
      Piv.card = Module.finrank K L ∧
      (∀ p ∈ Piv, e p ∈ L) ∧
      (∀ p ∈ Piv, e p p = 1) ∧
      (∀ p ∈ Piv, ∀ q : Fin m, q < p → e p q = 0) := by
  -- Define Piv as the set of indices p where L has a vector with first nonzero entry at p
  -- (equivalently, dim(L ∩ {v | ∀ q < p, v q = 0}) > dim(L ∩ {v | ∀ q ≤ p, v q = 0})).
  classical
  let filt : ℕ → Submodule K (Fin m → K) := fun k =>
    L ⊓ { carrier := {v | ∀ q : Fin m, q.val < k → v q = 0}
          add_mem' := fun ha hb q hq => by simp [ha q hq, hb q hq]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun c _ ha q hq => by simp [ha q hq] }
  have hfilt_anti : ∀ k, filt (k + 1) ≤ filt k := by
    intro k v hv
    exact ⟨hv.1, fun q hq => hv.2 q (Nat.lt_succ_of_lt hq)⟩
  have hfilt_zero : filt 0 = L := by
    ext v; simp [filt]
  have hfilt_top : filt m = ⊥ := by
    ext v
    simp only [filt, Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
               AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Submodule.mem_bot]
    constructor
    · intro ⟨_, h0⟩; funext q; exact h0 q q.isLt
    · rintro rfl; exact ⟨L.zero_mem, fun _ _ => rfl⟩
  -- For each p : Fin m, the evaluation map v ↦ v p on filt p.val has kernel filt (p.val + 1):
  have hstep : ∀ p : Fin m,
      Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) ∨
      (Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1 ∧
       ∃ v ∈ L, v p = 1 ∧ ∀ q : Fin m, q < p → v q = 0) := by
    intro p
    let ev : filt p.val →ₗ[K] K :=
      { toFun := fun v => v.1 p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker ev = Submodule.comap (filt p.val).subtype (filt (p.val + 1)) := by
      ext ⟨v, hvL, hv0⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, filt,
                 Submodule.mem_inf, Submodule.mem_mk, AddSubmonoid.mem_mk,
                 AddSubsemigroup.mem_mk, Set.mem_setOf_eq, ev, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hvp
        refine ⟨hvL, fun q hq => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
        · exact hv0 q hlt
        · have : q = p := Fin.ext heq
          rwa [this]
      · intro ⟨_, h1⟩
        exact h1 p (Nat.lt_succ_self p.val)
    have hker_dim : Module.finrank K (LinearMap.ker ev) = Module.finrank K (filt (p.val + 1)) := by
      let e_ker : LinearMap.ker ev ≃ₗ[K] filt (p.val + 1) :=
        { toFun := fun ⟨⟨v, hvL, hv0⟩, hmem⟩ => ⟨v, by rw [hker] at hmem; exact hmem⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨v, hv⟩ => ⟨⟨v, hfilt_anti p.val hv⟩, by rw [hker]; exact hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e_ker.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hker_dim] at hrn
    have hrange_le : Module.finrank K (LinearMap.range ev) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ev)
      simpa using this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrange_le with hr0 | hr1
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      have hne : LinearMap.range ev ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hr1; omega
      obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rcases hy_mem with ⟨⟨v, hvL, hv0⟩, hy_eq⟩
      have hvp : v p = y := hy_eq
      refine ⟨y⁻¹ • v, L.smul_mem _ hvL, ?_, fun q hq => ?_⟩
      · change y⁻¹ * v p = 1
        rw [hvp]; exact inv_mul_cancel₀ hy_ne
      · change y⁻¹ * v q = 0
        rw [hv0 q hq, mul_zero]
  let Piv : Finset (Fin m) :=
    Finset.univ.filter (fun p => Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1)
  have hcard : Piv.card = Module.finrank K L := by
    have htelescope : ∀ k ≤ m,
        (Finset.univ.filter (fun p : Fin m => p.val < k ∧
          Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1)).card +
        Module.finrank K (filt k) = Module.finrank K L := by
      intro k hk
      induction k with
      | zero => simp; rw [hfilt_zero]
      | succ k ih =>
        have hk' : k < m := hk
        let pk : Fin m := ⟨k, hk'⟩
        have hsplit :
            (Finset.univ.filter (fun p : Fin m => p.val < k + 1 ∧
              Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1)).card =
            (Finset.univ.filter (fun p : Fin m => p.val < k ∧
              Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1)).card +
            (if Module.finrank K (filt k) = Module.finrank K (filt (k + 1)) + 1 then 1 else 0) := by
          by_cases hcond : Module.finrank K (filt k) = Module.finrank K (filt (k + 1)) + 1
          · rw [if_pos hcond]
            have hset : Finset.univ.filter (fun p : Fin m => p.val < k + 1 ∧
                Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1) =
              insert pk (Finset.univ.filter (fun p : Fin m => p.val < k ∧
                Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1)) := by
              ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · intro ⟨hlt, heq⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
                · right; exact ⟨h1, heq⟩
                · left; exact Fin.ext h2
              · rintro (rfl | ⟨hlt, heq⟩)
                · exact ⟨Nat.lt_succ_self k, hcond⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
            rw [hset, Finset.card_insert_of_notMem]
            simp [pk]
          · rw [if_neg hcond, add_zero]
            congr 1; ext p
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hlt, heq⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact ⟨h1, heq⟩
              · exfalso; rw [h2] at heq; exact hcond heq
            · intro ⟨hlt, heq⟩; exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
        rw [hsplit]
        have hih := ih (Nat.le_of_lt hk')
        rcases hstep pk with heq0 | ⟨heq1, _⟩
        · have heq0' : Module.finrank K (filt k) = Module.finrank K (filt (k + 1)) := heq0
          have hnot : ¬ (Module.finrank K (filt k) = Module.finrank K (filt (k + 1)) + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          omega
        · have hyes : Module.finrank K (filt k) = Module.finrank K (filt (k + 1)) + 1 := heq1
          rw [ite_eq_left_iff.mpr (fun h => absurd hyes h)]
          omega
    have hfull := htelescope m le_rfl
    rw [hfilt_top, finrank_bot, add_zero] at hfull
    have hEq : Piv = Finset.univ.filter (fun p : Fin m => p.val < m ∧
        Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1) := by
      ext p; simp [Piv, p.isLt]
    rw [hEq]; exact hfull
  let e : Fin m → (Fin m → K) := fun p =>
    if hp : p ∈ Piv then
      Classical.choose ((hstep p).resolve_left (by
        have hmem : Module.finrank K (filt p.val) = Module.finrank K (filt (p.val + 1)) + 1 :=
          (Finset.mem_filter.mp hp).2
        omega)).2
    else 0
  refine ⟨Piv, e, hcard, ?_, ?_, ?_⟩
  · intro p hp
    simp only [e, hp, ↓reduceDIte]
    exact (Classical.choose_spec ((hstep p).resolve_left (by
      have hmem := (Finset.mem_filter.mp hp).2; omega)).2).1
  · intro p hp
    simp only [e, hp, ↓reduceDIte]
    exact (Classical.choose_spec ((hstep p).resolve_left (by
      have hmem := (Finset.mem_filter.mp hp).2; omega)).2).2.1
  · intro p hp q hq
    simp only [e, hp, ↓reduceDIte]
    exact (Classical.choose_spec ((hstep p).resolve_left (by
      have hmem := (Finset.mem_filter.mp hp).2; omega)).2).2.2 q hq

/-! ### Part 2: No Permutation Matching in the RREF Pivot Set of a Perm_n-Vanishing Subspace -/

/-- Row-major equivalence Fin n × Fin n ≃ Fin (n * n). -/
def pairEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun := fun p => ⟨n * p.1.val + p.2.val, by
    have h1 : p.1.val + 1 ≤ n := p.1.isLt
    have h2 : p.2.val < n := p.2.isLt
    nlinarith⟩
  invFun := fun k =>
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := by omega
      have := k.isLt; subst hn0; omega
    (⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv := fun ⟨i, j⟩ => by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    ext
    · simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv := fun k => by
    ext
    exact Nat.div_add_mod k.val n

lemma pairEquiv_lt_of_row_lt {n : ℕ} {i₁ i₂ j₁ j₂ : Fin n} (h : i₁ < i₂) :
    pairEquiv n (i₁, j₁) < pairEquiv n (i₂, j₂) := by
  change n * i₁.val + j₁.val < n * i₂.val + j₂.val
  have h1 : i₁.val + 1 ≤ i₂.val := h
  have h2 : j₁.val < n := j₁.isLt
  nlinarith

lemma pairEquiv_lt_of_row_eq_col_lt {n : ℕ} {i j₁ j₂ : Fin n} (h : j₁ < j₂) :
    pairEquiv n (i, j₁) < pairEquiv n (i, j₂) := by
  change n * i.val + j₁.val < n * i.val + j₂.val
  exact Nat.add_lt_add_left h _

/-- Key algebraic lemma: if a subspace L of n×n matrices has RREF pivots containing a
    permutation matching {(i, σ i)}, then permN cannot vanish identically on L!
    Works over ANY field K (via multilinear inclusion-exclusion on {0,1}^n). -/
theorem permN_ne_zero_of_rref_matching {n : ℕ}
    (e : Fin n → (Fin n × Fin n → K))
    (σ : Equiv.Perm (Fin n))
    (h1 : ∀ i : Fin n, e i (i, σ i) = 1)
    (hrow : ∀ i r c : Fin n, r < i → e i (r, c) = 0)
    (hcol : ∀ i c : Fin n, c < σ i → e i (i, c) = 0) :
    ∃ S : Finset (Fin n), permN (fun p => ∑ i ∈ S, e i p) ≠ 0 := by
  -- Use polynomial ring MvPolynomial (Fin n) K to compute the coefficient of ∏ t_i in permN (∑ t_i e_i):
  let t : Fin n → MvPolynomial (Fin n) K := MvPolynomial.X
  let M : Fin n × Fin n → MvPolynomial (Fin n) K :=
    fun p => ∑ k : Fin n, MvPolynomial.C (e k p) * t k
  let oneVec : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i 1
  have honeVec_apply : ∀ i : Fin n, oneVec i = 1 := fun i => by
    simp [oneVec, Finsupp.single_apply]
  have hcoeff_perm : (permN M).coeff oneVec = 1 := by
    unfold permN
    rw [MvPolynomial.coeff_sum]
    -- Show that for each τ : Equiv.Perm (Fin n), (∏ i, M (i, τ i)).coeff oneVec = if τ = σ then 1 else 0:
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        (∏ i : Fin n, M (i, τ i)).coeff oneVec = if τ = σ then 1 else 0 := by
      intro τ
      -- Expand ∏ i, ∑ k, C (e k (i, τ i)) * X k = ∑ f : Fin n → Fin n, C (∏ i, e (f i) (i, τ i)) * ∏ i, X (f i)
      have hexp : (∏ i : Fin n, M (i, τ i)) =
          ∑ f : Fin n → Fin n,
            MvPolynomial.C (∏ i : Fin n, e (f i) (i, τ i)) * (∏ i : Fin n, t (f i)) := by
        simp only [M, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib, map_prod]
      rw [hexp, MvPolynomial.coeff_sum]
      have hf_coeff : ∀ f : Fin n → Fin n,
          (MvPolynomial.C (∏ i : Fin n, e (f i) (i, τ i)) * (∏ i : Fin n, t (f i))).coeff oneVec =
            if f = id then ∏ i : Fin n, e i (i, τ i) else 0 := by
        intro f
        rw [MvPolynomial.coeff_C_mul]
        have hprod_t : (∏ i : Fin n, t (f i)) =
            MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (1 : K) := by
          have : ∀ s : Finset (Fin n),
              (∏ i ∈ s, t (f i)) = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : K) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons, ih]
              simp [t, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
          exact this Finset.univ
        rw [hprod_t, MvPolynomial.coeff_monomial]
        by_cases hbij : ∑ i : Fin n, Finsupp.single (f i) 1 = oneVec
        · rw [if_pos hbij, mul_one]
          -- Since ∑ single (f i) 1 = oneVec, f is a bijection!
          have hsurj : Function.Surjective f := by
            intro y
            have hy := congrArg (fun g => g y) hbij
            rw [honeVec_apply y] at hy
            have hy_sum : (∑ x : Fin n, Finsupp.single (f x) 1) y =
                ∑ x : Fin n, if f x = y then 1 else 0 := by
              rw [show (∑ x : Fin n, Finsupp.single (f x) 1) y =
                  (Finsupp.applyAddHom y) (∑ x : Fin n, Finsupp.single (f x) 1) from rfl, map_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]
            rw [hy_sum] at hy
            by_contra hno; push Not at hno
            have h0 : (∑ x : Fin n, if f x = y then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun x _ => if_neg (hno x)
            omega
          have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
          by_cases hfid : f = id
          · subst hfid; simp
          · rw [if_neg hfid]
            -- Since f ≠ id is a bijection on Fin n, there exists i with i < f i!
            have hex : ∃ i : Fin n, i < f i := by
              by_contra hall; push Not at hall
              have hle : ∀ i : Fin n, (f i).val ≤ i.val := fun i => hall i
              have hsum_eq : ∑ i : Fin n, (f i).val = ∑ i : Fin n, i.val :=
                Fintype.sum_equiv (Equiv.ofBijective f ⟨hinj, hsurj⟩) _ _ (fun _ => rfl)
              have heq_all : ∀ i : Fin n, (f i).val = i.val := by
                have hdiff : ∑ i : Fin n, (i.val - (f i).val) = 0 := by
                  have h1 : ∑ i : Fin n, ((f i).val + (i.val - (f i).val)) = ∑ i : Fin n, i.val :=
                    Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
                  rw [Finset.sum_add_distrib, hsum_eq] at h1
                  omega
                intro i
                have hi0 : i.val - (f i).val = 0 :=
                  (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
                have := hle i; omega
              apply hfid; funext i; exact Fin.ext (heq_all i)
            rcases hex with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (hrow (f i) i (τ i) hi)
        · rw [if_neg hbij, mul_zero]
          by_cases hfid : f = id
          · exfalso; apply hbij; subst hfid; rfl
          · rw [if_neg hfid]
      simp only [hf_coeff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [h1]
      · rw [if_neg hτσ]
        -- Since τ ≠ σ are permutations of Fin n, there exists i with τ i < σ i!
        have hex : ∃ i : Fin n, τ i < σ i := by
          by_contra hall; push Not at hall
          have hle : ∀ i : Fin n, (σ i).val ≤ (τ i).val := fun i => hall i
          have hsum_eq : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, (τ i).val := by
            rw [Fintype.sum_equiv σ _ _ (fun _ => rfl), Fintype.sum_equiv τ _ _ (fun _ => rfl)]
          have heq_all : ∀ i : Fin n, (σ i).val = (τ i).val := by
            have hdiff : ∑ i : Fin n, ((τ i).val - (σ i).val) = 0 := by
              have h1 : ∑ i : Fin n, ((σ i).val + ((τ i).val - (σ i).val)) = ∑ i : Fin n, (τ i).val :=
                Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
              rw [Finset.sum_add_distrib, hsum_eq] at h1
              omega
            intro i
            have hi0 : (τ i).val - (σ i).val = 0 :=
              (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
            have := hle i; omega
          apply hτσ; apply Equiv.ext; intro i; exact Fin.ext (heq_all i).symm
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hcol i (τ i) hi)
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Now extract the coefficient of ∏ t_i by inclusion-exclusion on {0, 1}^n:
  -- For any homogeneous polynomial P of degree n, ∑_{S ⊆ Fin n} (-1)^{n - |S|} eval(1_S)(P) = coeff_{oneVec}(P)!
  by_contra hall
  push Not at hall
  have hIE : ∀ (d : Fin n →₀ ℕ), d.degree = n →
      (∑ S : Finset (Fin n), (-1 : K) ^ (n - S.card) *
        (MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) (MvPolynomial.monomial d (1 : K)))) =
      if d = oneVec then 1 else 0 := by
    intro d hd
    have heval : ∀ S : Finset (Fin n),
        MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) (MvPolynomial.monomial d (1 : K)) =
          if d.support ⊆ S then 1 else 0 := by
      intro S
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
      by_cases hsub : d.support ⊆ S
      · rw [if_pos hsub]
        exact Finset.prod_eq_one fun i hi => by rw [if_pos (hsub hi), one_pow]
      · rw [if_neg hsub]
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨i, hi_supp, hi_not⟩
        refine Finset.prod_eq_zero hi_supp ?_
        rw [if_neg hi_not, zero_pow (Finsupp.mem_support_iff.mp hi_supp)]
    simp only [heval, mul_ite, mul_one, mul_zero]
    by_cases hdone : d = oneVec
    · subst hdone
      rw [if_pos rfl]
      have hsupp : oneVec.support = Finset.univ := by
        ext i; simp [Finsupp.mem_support_iff, honeVec_apply]
      rw [hsupp, Finset.sum_eq_single Finset.univ]
      · simp
      · intro S _ hS
        rw [if_neg (fun h => hS (Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hdone]
      -- Since d.degree = n and d ≠ oneVec, there exists j ∉ d.support!
      have hex_not : ∃ j : Fin n, j ∉ d.support := by
        by_contra hfull; push Not at hfull
        apply hdone; ext i
        rw [honeVec_apply]
        have hpos : ∀ x : Fin n, 1 ≤ d x := fun x =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hfull x))
        have hsum_d : ∑ x : Fin n, d x = n := by
          rw [← Finset.sum_subset (Finset.subset_univ d.support) (fun x _ hx => Finsupp.notMem_support_iff.mp hx),
              ← Finsupp.degree_apply, hd]
        have hdiff : ∑ x : Fin n, (d x - 1) = 0 := by
          have h1 : ∑ x : Fin n, (1 + (d x - 1)) = ∑ x : Fin n, d x :=
            Finset.sum_congr rfl fun x _ => Nat.add_sub_of_le (hpos x)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, hsum_d] at h1
          omega
        have hi0 := (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
        have := hpos i; omega
      rcases hex_not with ⟨j, hj⟩
      -- Pair S ↦ symmDiff S {j} cancels every term:
      have hsum_zero : (∑ S : Finset (Fin n), if d.support ⊆ S then (-1 : K) ^ (n - S.card) else 0) = 0 := by
        let T1 := Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)
        let T2 := Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)
        have hdisj : Disjoint T1 T2 := by
          rw [Finset.disjoint_left]; intro S h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : T1 ∪ T2 = Finset.univ := by
          ext S; simp [T1, T2]; exact (em (j ∈ S)).symm
        rw [← hunion, Finset.sum_union hdisj]
        have hbij : ∑ S ∈ T2, (if d.support ⊆ S then (-1 : K) ^ (n - S.card) else 0) =
            ∑ S ∈ T1, -(if d.support ⊆ S then (-1 : K) ^ (n - S.card) else 0) := by
          refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
          · intro S hS; simp [T1]
          · intro S1 hS1 S2 hS2 heq
            have hj1 := (Finset.mem_filter.mp hS1).2
            have hj2 := (Finset.mem_filter.mp hS2).2
            rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
          · intro S hS
            refine ⟨insert j S, by simp [T2], ?_⟩
            exact Finset.erase_insert (Finset.mem_filter.mp hS).2
          · intro S hS
            have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
            have hsub_iff : d.support ⊆ S.erase j ↔ d.support ⊆ S := by
              constructor
              · exact fun h => h.trans (Finset.erase_subset j S)
              · intro h x hx
                exact Finset.mem_erase.mpr ⟨fun hxj => hj (hxj ▸ hx), h hx⟩
            by_cases hsub : d.support ⊆ S
            · rw [if_pos hsub, if_pos (hsub_iff.mpr hsub)]
              have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hjS⟩
              have hcard_le : S.card ≤ n := by
                have := Finset.card_le_univ S; simpa using this
              have hcard_er : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hjS
              rw [hcard_er, show n - (S.card - 1) = (n - S.card) + 1 by omega, pow_succ]
              ring
            · rw [if_neg hsub, if_neg (mt hsub_iff.mp hsub), neg_zero]
        rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
      exact hsum_zero
  -- Now apply hIE to permN M (which is homogeneous of degree n):
  have hhom : (permN M).IsHomogeneous n := by
    unfold permN
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
    have hprod_hom : ∀ s : Finset (Fin n), (∏ i ∈ s, M (i, τ i)).IsHomogeneous s.card := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) K
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        have hMa : (M (a, τ a)).IsHomogeneous 1 := by
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
          simpa using (MvPolynomial.isHomogeneous_C (Fin n) (e k (a, τ a))).mul
            (MvPolynomial.isHomogeneous_X K k)
        simpa [add_comm] using hMa.mul ih
    simpa using hprod_hom Finset.univ
  have hzero_sum : (∑ S : Finset (Fin n), (-1 : K) ^ (n - S.card) *
      MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) (permN M)) = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    have hev : MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) (permN M) =
        permN (fun p => ∑ i ∈ S, e i p) := by
      simp only [permN, M, map_sum, map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
                 t, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext k; simp
    rw [hev, hall S, mul_zero]
  have hcoeff_sum : (∑ S : Finset (Fin n), (-1 : K) ^ (n - S.card) *
      MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) (permN M)) =
      (permN M).coeff oneVec := by
    conv_lhs =>
      arg 2; ext S; rw [MvPolynomial.as_sum (permN M), map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ d ∈ (permN M).support,
        (∑ S : Finset (Fin n), (-1 : K) ^ (n - S.card) *
          MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0)
            (MvPolynomial.monomial d ((permN M).coeff d))) =
        if d = oneVec then (permN M).coeff d else 0 := by
      intro d hd
      have hdeg : d.degree = n := by
        have hmem := hhom (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum] using hmem
      have hscale : ∀ S : Finset (Fin n),
          MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0)
            (MvPolynomial.monomial d ((permN M).coeff d)) =
          (permN M).coeff d *
            MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0)
              (MvPolynomial.monomial d (1 : K)) := by
        intro S; simp [MvPolynomial.eval_monomial]
      simp_rw [hscale, ← mul_assoc, mul_comm ((-1 : K) ^ _), mul_assoc, ← Finset.mul_sum]
      rw [hIE d hdeg]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hmem : oneVec ∈ (permN M).support
    · rw [Finset.sum_eq_single oneVec]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd hmem h
    · have h0 : (permN M).coeff oneVec = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [h0]
      exact Finset.sum_eq_zero fun d hd => by
        rw [ite_eq_right_iff]; intro h; exact absurd (h ▸ hd) hmem
  rw [hcoeff_sum, hcoeff_perm] at hzero_sum
  exact one_ne_zero hzero_sum

/-! ### Part 3: Hall's Marriage Theorem Bound for n × n Matrices -/

/-- If a subset Piv ⊆ Fin n × Fin n has no permutation matching, then either:
    (a) some row is completely disjoint from Piv, or
    (b) some column is completely disjoint from Piv, or
    (c) there exist S, T ⊆ Fin n with 2 ≤ |S|, 2 ≤ |T|, |S| + |T| ≥ n + 1,
        and S × T is disjoint from Piv (so |Piv| ≤ n² - 2(n-1) when n ≥ 3). -/
theorem exists_empty_row_or_col_of_no_matching {n : ℕ} (hn : 2 ≤ n)
    (Piv : Finset (Fin n × Fin n))
    (hno : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (i, σ i) ∈ Piv)
    (hcard : n * n - 2 * (n - 1) < Piv.card) :
    (∃ r : Fin n, ∀ j : Fin n, (r, j) ∉ Piv) ∨
    (∃ c : Fin n, ∀ i : Fin n, (i, c) ∉ Piv) := by
  classical
  let adj : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => (i, j) ∈ Piv)
  have hnotHall : ¬ ∀ s : Finset (Fin n), s.card ≤ (s.biUnion adj).card := by
    intro hHall
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adj).mp hHall
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    apply hno
    refine ⟨σ, fun i => ?_⟩
    have := hfmem i
    exact (Finset.mem_filter.mp this).2
  push Not at hnotHall
  rcases hnotHall with ⟨s, hs⟩
  let t : Finset (Fin n) := Finset.univ \ s.biUnion adj
  have hst_disj : ∀ i ∈ s, ∀ j ∈ t, (i, j) ∉ Piv := by
    intro i hi j hj hmem
    have hj_not : j ∉ s.biUnion adj := (Finset.mem_sdiff.mp hj).2
    apply hj_not
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩⟩
  have hsub_compl : s ×ˢ t ⊆ Finset.univ \ Piv := by
    intro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hst_disj i hi j hj⟩
  have hcompl_card : (Finset.univ \ Piv).card = n * n - Piv.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hprod_le : s.card * t.card ≤ n * n - Piv.card := by
    have := Finset.card_le_card hsub_compl
    rwa [Finset.card_product, hcompl_card] at this
  have ht_card : t.card = n - (s.biUnion adj).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hs_le_n : s.card ≤ n := by
    have := Finset.card_le_univ s; simpa using this
  have hbi_le_n : (s.biUnion adj).card ≤ n := by
    have := Finset.card_le_univ (s.biUnion adj); simpa using this
  have hsum_ge : n + 1 ≤ s.card + t.card := by omega
  have hs_pos : 1 ≤ s.card := by omega
  have ht_pos : 1 ≤ t.card := by omega
  by_cases hs1 : s.card = 1
  · left
    obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hs1
    refine ⟨r, fun j => hst_disj r (Finset.mem_singleton_self r) j ?_⟩
    have ht_eq : t = Finset.univ := Finset.eq_univ_of_card t (by rw [Fintype.card_fin]; omega)
    rw [ht_eq]; exact Finset.mem_univ j
  · by_cases ht1 : t.card = 1
    · right
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp ht1
      refine ⟨c, fun i => hst_disj i ?_ c (by rw [hc]; exact Finset.mem_singleton_self c)⟩
      have hs_eq : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
      rw [hs_eq]; exact Finset.mem_univ i
    · exfalso
      -- Both s.card ≥ 2 and t.card ≥ 2 with s.card + t.card ≥ n + 1, so s.card * t.card ≥ 2 * (n - 1):
      have hs2 : 2 ≤ s.card := by omega
      have ht2 : 2 ≤ t.card := by omega
      have hquad : 2 * (n - 1) ≤ s.card * t.card := by
        have h0 : (0 : ℤ) ≤ ((s.card : ℤ) - 2) * ((t.card : ℤ) - 2) :=
          mul_nonneg (by omega) (by omega)
        zify [show 1 ≤ n by omega]
        nlinarith
      omega

/-- Corollary (Dimension bound for Perm_n = 0):
    NO linear subspace L ≤ K^{n×n} of dimension > n² - n can lie in {Perm_n = 0}!
    In particular:
    - For n = 4: dim L ≤ 12 (rules out same-row in Theorem 6.7, where dim ≥ 14).
    - For n = 3: dim L ≤ 6 (rules out row+column in Theorem 6.7, where dim ≥ 7). -/
theorem permN_vanishing_finrank_le {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule K (Fin n × Fin n → K))
    (hvan : ∀ M ∈ L, permN M = 0) :
    Module.finrank K L ≤ n * n - n := by
  by_contra hgt; push Not at hgt
  -- Transport L along pairEquiv n : Fin n × Fin n ≃ Fin (n * n)
  let eEquiv : (Fin n × Fin n → K) ≃ₗ[K] (Fin (n * n) → K) :=
    LinearEquiv.funCongrLeft K K (pairEquiv n).symm
  let L' : Submodule K (Fin (n * n) → K) := L.map eEquiv.toLinearMap
  have hdim' : Module.finrank K L' = Module.finrank K L :=
    LinearEquiv.finrank_map_eq eEquiv L
  obtain ⟨Piv', e', hcard', heL', he1', helt'⟩ := exists_rref_pivots L'
  let Piv : Finset (Fin n × Fin n) := Piv'.map (pairEquiv n).symm.toEmbedding
  have hPiv_card : Piv.card = Module.finrank K L := by
    rw [Finset.card_map, hcard', hdim']
  have hno : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (i, σ i) ∈ Piv := by
    rintro ⟨σ, hσ⟩
    let ef : Fin n → (Fin n × Fin n → K) := fun i => eEquiv.symm (e' (pairEquiv n (i, σ i)))
    have hef_mem : ∀ i, ef i ∈ L := fun i => by
      have hp : pairEquiv n (i, σ i) ∈ Piv' := by
        have h := hσ i
        simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding] at h
        rcases h with ⟨q, hq, hqe⟩
        have : pairEquiv n (i, σ i) = q := by rw [← hqe]; simp
        rwa [this]
      have hmem' : e' (pairEquiv n (i, σ i)) ∈ L' := heL' _ hp
      rcases hmem' with ⟨v, hvL, hveq⟩
      change eEquiv.symm (e' (pairEquiv n (i, σ i))) ∈ L
      rw [← hveq]
      simpa using hvL
    have hef1 : ∀ i, ef i (i, σ i) = 1 := fun i => by
      have hp : pairEquiv n (i, σ i) ∈ Piv' := by
        have h := hσ i
        simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding] at h
        rcases h with ⟨q, hq, hqe⟩
        rw [← hqe]; simpa using hq
      have := he1' _ hp
      simpa [ef, eEquiv] using this
    have hefrow : ∀ i r c : Fin n, r < i → ef i (r, c) = 0 := fun i r c hri => by
      have hp : pairEquiv n (i, σ i) ∈ Piv' := by
        have h := hσ i
        simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding] at h
        rcases h with ⟨q, hq, hqe⟩
        rw [← hqe]; simpa using hq
      have := helt' _ hp (pairEquiv n (r, c)) (pairEquiv_lt_of_row_lt hri)
      simpa [ef, eEquiv] using this
    have hefcol : ∀ i c : Fin n, c < σ i → ef i (i, c) = 0 := fun i c hc => by
      have hp : pairEquiv n (i, σ i) ∈ Piv' := by
        have h := hσ i
        simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding] at h
        rcases h with ⟨q, hq, hqe⟩
        rw [← hqe]; simpa using hq
      have := helt' _ hp (pairEquiv n (i, c)) (pairEquiv_lt_of_row_eq_col_lt hc)
      simpa [ef, eEquiv] using this
    obtain ⟨S, hS⟩ := permN_ne_zero_of_rref_matching ef σ hef1 hefrow hefcol
    have hsum_mem : (fun p => ∑ i ∈ S, ef i p) ∈ L := by
      have : (fun p => ∑ i ∈ S, ef i p) = ∑ i ∈ S, ef i := by funext p; simp
      rw [this]
      exact Submodule.sum_mem L fun i _ => hef_mem i
    exact hS (hvan _ hsum_mem)
  by_cases hn1 : n = 1
  · subst hn1
    apply hno
    refine ⟨Equiv.refl (Fin 1), fun i => ?_⟩
    have hpos : 0 < Piv.card := by omega
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
    fin_cases i; fin_cases a; fin_cases b; exact hab
  have hn2 : 2 ≤ n := by omega
  have hcard_gt : n * n - 2 * (n - 1) < Piv.card := by
    rw [hPiv_card]
    have : n ≤ 2 * (n - 1) := by omega
    omega
  rcases exists_empty_row_or_col_of_no_matching hn2 Piv hno hcard_gt with ⟨r, hr⟩ | ⟨c, hc⟩
  · -- Row r is disjoint from Piv, so Piv.card ≤ n² - n:
    have hsub : Piv ⊆ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ r) := by
      intro ⟨i, j⟩ hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hir => hr j (hir ▸ hij)⟩
    have hle := Finset.card_le_card hsub
    have hfilt_card : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ r)).card = n * n - n := by
      have hcompl : Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ r) =
          Finset.univ \ (Finset.univ.image (fun j : Fin n => (r, j))) := by
        ext ⟨i, j⟩; simp [eq_comm]
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_univ, Fintype.card_fin]
    omega
  · -- Column c is disjoint from Piv, so Piv.card ≤ n² - n:
    have hsub : Piv ⊆ Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≠ c) := by
      intro ⟨i, j⟩ hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjc => hc i (hjc ▸ hij)⟩
    have hle := Finset.card_le_card hsub
    have hfilt_card : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≠ c)).card = n * n - n := by
      have hcompl : Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≠ c) =
          Finset.univ \ (Finset.univ.image (fun i : Fin n => (i, c))) := by
        ext ⟨i, j⟩; simp [eq_comm]
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_univ, Fintype.card_fin]
    omega

/-- In particular, for n = 4: no 13-dimensional (or 14-dimensional) subspace lies in {Perm_4 = 0}. -/
theorem perm4_vanishing_finrank_le_12
    (L : Submodule K (Fin 4 × Fin 4 → K))
    (hvan : ∀ M ∈ L, permN M = 0) :
    Module.finrank K L ≤ 12 :=
  permN_vanishing_finrank_le (by omega) L hvan

/-- In particular, for n = 3: no 7-dimensional subspace lies in {Perm_3 = 0}. -/
theorem perm3_vanishing_finrank_le_6
    (L : Submodule K (Fin 3 × Fin 3 → K))
    (hvan : ∀ M ∈ L, permN M = 0) :
    Module.finrank K L ≤ 6 :=
  permN_vanishing_finrank_le (by omega) L hvan

/-- Pivot-level Lemma 6.6: any subspace L ≤ K^{4×4} of dimension ≥ 11 on which Perm_4 vanishes
    has an RREF pivot set missing an entire row r or an entire column c. -/
theorem lemma66_rref_misses_row_or_col
    (L : Submodule K (Fin 4 × Fin 4 → K))
    (hdim : 11 ≤ Module.finrank K L)
    (hvan : ∀ M ∈ L, permN M = 0) :
    ∃ (Piv : Finset (Fin 4 × Fin 4)),
      Piv.card = Module.finrank K L ∧
      ((∃ r : Fin 4, ∀ j : Fin 4, (r, j) ∉ Piv) ∨
       (∃ c : Fin 4, ∀ i : Fin 4, (i, c) ∉ Piv)) := by
  let eEquiv : (Fin 4 × Fin 4 → K) ≃ₗ[K] (Fin 16 → K) :=
    LinearEquiv.funCongrLeft K K (pairEquiv 4).symm
  let L' : Submodule K (Fin 16 → K) := L.map eEquiv.toLinearMap
  have hdim' : Module.finrank K L' = Module.finrank K L :=
    LinearEquiv.finrank_map_eq eEquiv L
  obtain ⟨Piv', e', hcard', heL', he1', helt'⟩ := exists_rref_pivots L'
  let Piv : Finset (Fin 4 × Fin 4) := Piv'.map (pairEquiv 4).symm.toEmbedding
  have hPiv_card : Piv.card = Module.finrank K L := by
    rw [Finset.card_map, hcard', hdim']
  have hno : ¬ ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, (i, σ i) ∈ Piv := by
    rintro ⟨σ, hσ⟩
    let ef : Fin 4 → (Fin 4 × Fin 4 → K) := fun i => eEquiv.symm (e' (pairEquiv 4 (i, σ i)))
    have hp_mem : ∀ i, pairEquiv 4 (i, σ i) ∈ Piv' := fun i => by
      have h := hσ i
      simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding] at h
      rcases h with ⟨q, hq, hqe⟩
      rw [← hqe]; simpa using hq
    have hef_mem : ∀ i, ef i ∈ L := fun i => by
      rcases heL' _ (hp_mem i) with ⟨v, hvL, hveq⟩
      change eEquiv.symm (e' (pairEquiv 4 (i, σ i))) ∈ L
      rw [← hveq]; simpa using hvL
    obtain ⟨S, hS⟩ := permN_ne_zero_of_rref_matching ef σ
      (fun i => by simpa [ef, eEquiv] using he1' _ (hp_mem i))
      (fun i r c hri => by simpa [ef, eEquiv] using helt' _ (hp_mem i) (pairEquiv 4 (r, c)) (pairEquiv_lt_of_row_lt hri))
      (fun i c hc => by simpa [ef, eEquiv] using helt' _ (hp_mem i) (pairEquiv 4 (i, c)) (pairEquiv_lt_of_row_eq_col_lt hc))
    have hsum_mem : (fun p => ∑ i ∈ S, ef i p) ∈ L := by
      have : (fun p => ∑ i ∈ S, ef i p) = ∑ i ∈ S, ef i := by funext p; simp
      rw [this]; exact Submodule.sum_mem L fun i _ => hef_mem i
    exact hS (hvan _ hsum_mem)
  refine ⟨Piv, hPiv_card, exists_empty_row_or_col_of_no_matching (by omega) Piv hno (by omega)⟩

/-! ### Part 4: Outer GL₅ Basis-Change Preservation (Prop 2.4 Final Step) -/

/-- Changing basis on the outer layers by invertible 5×5 matrices P, Q preserves uᵀ M₂ M₃ v. -/
theorem outer_basis_change_preserves_abp {R : Type*} [CommRing R]
    (u v : Fin 5 → R) (M2 M3 : Matrix (Fin 5) (Fin 5) R)
    (P Pinv Q Qinv : Matrix (Fin 5) (Fin 5) R)
    (hP : Pinv * P = 1) (hQ : Qinv * Q = 1) :
    (P *ᵥ u) ⬝ᵥ ((Pinvᵀ * M2) *ᵥ ((M3 * Qinv) *ᵥ (Q *ᵥ v))) =
    u ⬝ᵥ (M2 *ᵥ (M3 *ᵥ v)) := by
  have hright : (M3 * Qinv) *ᵥ (Q *ᵥ v) = M3 *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
  rw [hright, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, hP, Matrix.transpose_one, Matrix.one_mul, ← Matrix.dotProduct_mulVec]

/-- Unipotent 5×5 matrix subtracting linear combination α of the first 4 entries from the 5th entry. -/
def elimLastRow {R : Type*} [CommRing R] (α : Fin 4 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i j =>
    if i = j then 1
    else if h : i = 4 ∧ j.val < 4 then -α ⟨j.val, h.2⟩
    else 0

theorem elimLastRow_mul_neg {R : Type*} [CommRing R] (α : Fin 4 → R) :
    elimLastRow (-α) * elimLastRow α = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [elimLastRow, Matrix.mul_apply, Fin.sum_univ_five]

theorem elimLastRow_mulVec {R : Type*} [CommRing R] (α : Fin 4 → R) (u : Fin 5 → R) :
    (elimLastRow α *ᵥ u) 4 = u 4 - ∑ j : Fin 4, α j * u ⟨j.val, by omega⟩ ∧
    ∀ k : Fin 4, (elimLastRow α *ᵥ u) ⟨k.val, by omega⟩ = u ⟨k.val, by omega⟩ := by
  constructor
  · simp [elimLastRow, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four]
    ring
  · intro k
    fin_cases k <;> simp [elimLastRow, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-! ### Part 5: Full Lemma 6.6 (Subspace Form) & Outer Normalization Bridge -/

open Perm4.Bidegree

/-- Transposing a 4x4 matrix preserves its permanent. -/
theorem perm4_transpose {R : Type*} [CommSemiring R] (M : Fin 4 × Fin 4 → R) :
    permN (fun p => M (p.2, p.1)) = permN M := by
  unfold permN
  have h1 : (∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (σ i, i)) =
      ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (i, σ.symm i) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (Finset.prod_congr rfl fun i _ => (by simp : M (σ i, σ.symm (σ i)) = M (σ i, i))).symm.trans ?_
    exact Equiv.prod_comp σ (fun i => M (i, σ.symm i))
  rw [h1]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 4))) (fun σ => ∏ i : Fin 4, M (i, σ i))

/-- Permuting rows and columns of a 4x4 matrix preserves its permanent. -/
theorem perm4_perm_rows_cols {R : Type*} [CommSemiring R]
    (π ρ : Equiv.Perm (Fin 4)) (M : Fin 4 × Fin 4 → R) :
    permN (fun p => M (π p.1, ρ p.2)) = permN M := by
  unfold permN
  let conj : Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 4) :=
    { toFun := fun σ => π.symm.trans (σ.trans ρ)
      invFun := fun τ => π.trans (τ.trans ρ.symm)
      left_inv := fun σ => by ext i; simp
      right_inv := fun τ => by ext i; simp }
  have h1 : (∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (π i, ρ (σ i))) =
      ∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (i, conj σ i) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (Finset.prod_congr rfl fun i _ => (by simp [conj] : M (π i, conj σ (π i)) = M (π i, ρ (σ i)))).symm.trans ?_
    exact Equiv.prod_comp π (fun i => M (i, conj σ i))
  rw [h1]
  exact Equiv.sum_comp conj (fun τ => ∏ i : Fin 4, M (i, τ i))

/-- Upgrade `exists_rref_pivots` to a fully reduced RREF basis (`e p q = 0` for all `q < p` and
    for all `q ∈ Piv \ {p}`) spanning `L`. -/
theorem exists_reduced_rref_basis {m : ℕ} (L : Submodule K (Fin m → K)) :
    ∃ (Piv : Finset (Fin m)) (e : Fin m → (Fin m → K)),
      Piv.card = Module.finrank K L ∧
      (∀ p ∈ Piv, e p ∈ L) ∧
      (∀ p ∈ Piv, ∀ q : Fin m, q < p → e p q = 0) ∧
      (∀ p ∈ Piv, ∀ q ∈ Piv, e p q = if p = q then 1 else 0) ∧
      (∀ v ∈ L, v = ∑ p ∈ Piv, v p • e p) := by
  classical
  obtain ⟨Piv, e0, hcard, heL, he1, helt⟩ := exists_rref_pivots L
  have hred : ∀ (d : ℕ), ∃ e : Fin m → (Fin m → K),
      (∀ p ∈ Piv, e p ∈ L) ∧
      (∀ p ∈ Piv, e p p = 1) ∧
      (∀ p ∈ Piv, ∀ q : Fin m, q < p → e p q = 0) ∧
      (∀ p ∈ Piv, m - d ≤ p.val → ∀ q ∈ Piv, q ≠ p → e p q = 0) := by
    intro d
    induction d with
    | zero =>
      refine ⟨e0, heL, he1, helt, fun p _ hp => by omega⟩
    | succ d ih =>
      obtain ⟨e, hL, h1, hlt, hhi⟩ := ih
      by_cases hmd : m - (d + 1) < m
      · let p0 : Fin m := ⟨m - (d + 1), hmd⟩
        by_cases hp0 : p0 ∈ Piv
        · let v0 : Fin m → K := e p0 - ∑ q ∈ Piv.filter (fun q => p0 < q), (e p0 q) • e q
          let e' : Fin m → (Fin m → K) := fun p => if p = p0 then v0 else e p
          have hv0_L : v0 ∈ L :=
            L.sub_mem (hL p0 hp0) (Submodule.sum_mem L fun q hq =>
              L.smul_mem _ (hL q (Finset.mem_filter.mp hq).1))
          have hv0_le : ∀ q : Fin m, q ≤ p0 → v0 q = e p0 q := fun q hq => by
            simp only [v0, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hsum0 : (∑ r ∈ Piv.filter (fun r => p0 < r), e p0 r * e r q) = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hr' := Finset.mem_filter.mp hr
                rw [hlt r hr'.1 q (lt_of_le_of_lt hq hr'.2), mul_zero]
            rw [hsum0, sub_zero]
          have hv0_gt : ∀ q ∈ Piv, p0 < q → v0 q = 0 := fun q hq hltq => by
            simp only [v0, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single q]
            · rw [h1 q hq, mul_one, sub_self]
            · intro r hr hrq
              have hr' := Finset.mem_filter.mp hr
              have hge : m - d ≤ r.val := by
                have : p0.val < r.val := hr'.2; dsimp [p0] at this; omega
              rw [hhi r hr'.1 hge q hq (Ne.symm hrq), mul_zero]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨hq, hltq⟩) h
          refine ⟨e', fun p hp => ?_, fun p hp => ?_, fun p hp q hq => ?_, fun p hp hge q hq hqp => ?_⟩
          · by_cases h : p = p0 <;> simp [e', h, hv0_L, hL p hp]
          · by_cases h : p = p0
            · subst h; simp [e', hv0_le p0 le_rfl, h1 p0 hp0]
            · simp [e', h, h1 p hp]
          · by_cases h : p = p0
            · subst h; simp [e', hv0_le q (le_of_lt hq), hlt p0 hp0 q hq]
            · simp [e', h, hlt p hp q hq]
          · by_cases h : p = p0
            · subst h; simp only [e', ↓reduceIte]
              rcases lt_or_gt_of_ne hqp with hltq | hgtq
              · rw [hv0_le q (le_of_lt hltq)]; exact hlt p0 hp0 q hltq
              · exact hv0_gt q hq hgtq
            · simp only [e', h, ↓reduceIte]
              have hge' : m - d ≤ p.val := by
                have : p.val ≠ m - (d + 1) := fun heq => h (Fin.ext heq)
                omega
              exact hhi p hp hge' q hq hqp
        · refine ⟨e, hL, h1, hlt, fun p hp hge q hq hqp => ?_⟩
          have hne : p ≠ p0 := fun h => hp0 (h ▸ hp)
          have hge' : m - d ≤ p.val := by
            have : p.val ≠ m - (d + 1) := fun heq => hne (Fin.ext heq)
            omega
          exact hhi p hp hge' q hq hqp
      · refine ⟨e, hL, h1, hlt, fun p hp hge q hq hqp => ?_⟩
        exact hhi p hp (by omega) q hq hqp
  obtain ⟨e, hL, h1, hlt, hhi⟩ := hred m
  have hkr : ∀ p ∈ Piv, ∀ q ∈ Piv, e p q = if p = q then 1 else 0 := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst hpq; simp [h1 p hp]
    · simp [hpq, hhi p hp (by omega) q hq (Ne.symm hpq)]
  have hli : LinearIndependent K (fun p : Piv => (⟨e p.1, hL p.1 p.2⟩ : L)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hval := congrArg Subtype.val hg
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
    intro p
    have hp := congrFun hval p.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    rw [Finset.sum_eq_single p] at hp
    · rw [hkr p.1 p.2 p.1 p.2, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one] at hp; exact hp
    · intro q _ hqp
      rw [hkr q.1 q.2 p.1 p.2, ite_eq_right_iff.mpr (fun h => absurd (Subtype.ext h) hqp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hspan_top : Submodule.span K (Set.range fun p : Piv => (⟨e p.1, hL p.1 p.2⟩ : L)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard]
  let b : Module.Basis Piv K L := Module.Basis.mk hli (le_of_eq hspan_top.symm)
  refine ⟨Piv, e, hcard, hL, hlt, hkr, fun v hv => ?_⟩
  have hrepr := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b, Module.Basis.coe_mk] at hrepr
  have hceq : ∀ p : Piv, (Module.Basis.mk hli (le_of_eq hspan_top.symm)).repr ⟨v, hv⟩ p = v p.1 := fun p => by
    have hp := congrFun hrepr p.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
    rw [Finset.sum_eq_single p] at hp
    · rw [hkr p.1 p.2 p.1 p.2, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one] at hp; exact hp
    · intro q _ hqp
      rw [hkr q.1 q.2 p.1 p.2, ite_eq_right_iff.mpr (fun h => absurd (Subtype.ext h) hqp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  conv_lhs => rw [← hrepr]
  rw [← Finset.sum_attach Piv]
  refine Finset.sum_congr rfl fun p _ => by rw [hceq p]

/-- Permanent of a 4×4 matrix where row `i` is singleton at `c` and row `i₂` is singleton at `c₂`,
    leaving a `2 × 2` permanent on `{i₁, r} × {c₁, j}`. -/
lemma permN_two_singleton_rows
    (M : Fin 4 × Fin 4 → K)
    (r i i₁ i₂ c c₁ c₂ j : Fin 4)
    (hrows : i ≠ i₂ ∧ i ≠ i₁ ∧ i ≠ r ∧ i₂ ≠ i₁ ∧ i₂ ≠ r ∧ i₁ ≠ r)
    (hcols : c ≠ c₂ ∧ c ≠ c₁ ∧ c ≠ j ∧ c₂ ≠ c₁ ∧ c₂ ≠ j ∧ c₁ ≠ j)
    (hi : ∀ col ≠ c, M (i, col) = 0)
    (hi₂ : ∀ col ≠ c₂, M (i₂, col) = 0) :
    permN M = M (i, c) * M (i₂, c₂) * (M (i₁, c₁) * M (r, j) + M (i₁, j) * M (r, c₁)) := by
  let fR : Fin 4 → Fin 4 := ![i, i₂, i₁, r]
  let fC : Fin 4 → Fin 4 := ![c, c₂, c₁, j]
  have hfR : Function.Injective fR := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fR] at hab <;>
      first | rfl | exact absurd hab hrows.1 | exact absurd hab.symm hrows.1
            | exact absurd hab hrows.2.1 | exact absurd hab.symm hrows.2.1
            | exact absurd hab hrows.2.2.1 | exact absurd hab.symm hrows.2.2.1
            | exact absurd hab hrows.2.2.2.1 | exact absurd hab.symm hrows.2.2.2.1
            | exact absurd hab hrows.2.2.2.2.1 | exact absurd hab.symm hrows.2.2.2.2.1
            | exact absurd hab hrows.2.2.2.2.2 | exact absurd hab.symm hrows.2.2.2.2.2
  have hfC : Function.Injective fC := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fC] at hab <;>
      first | rfl | exact absurd hab hcols.1 | exact absurd hab.symm hcols.1
            | exact absurd hab hcols.2.1 | exact absurd hab.symm hcols.2.1
            | exact absurd hab hcols.2.2.1 | exact absurd hab.symm hcols.2.2.1
            | exact absurd hab hcols.2.2.2.1 | exact absurd hab.symm hcols.2.2.2.1
            | exact absurd hab hcols.2.2.2.2.1 | exact absurd hab.symm hcols.2.2.2.2.1
            | exact absurd hab hcols.2.2.2.2.2 | exact absurd hab.symm hcols.2.2.2.2.2
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)
  let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective fC (Finite.injective_iff_bijective.mp hfC)
  rw [← perm4_perm_rows_cols π ρ M]
  unfold permN
  have hM0 : ∀ k : Fin 4, k ≠ 0 → M (π 0, ρ k) = 0 := fun k hk =>
    hi (ρ k) (fun h => hk (ρ.injective (by simpa [ρ, fC] using h)))
  have hM1 : ∀ k : Fin 4, k ≠ 1 → M (π 1, ρ k) = 0 := fun k hk =>
    hi₂ (ρ k) (fun h => hk (ρ.injective (by simpa [ρ, fC] using h)))
  let σ1 : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hsub : ({σ1, σ2} : Finset (Equiv.Perm (Fin 4))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by intro h; have := congrArg (fun f : Equiv.Perm (Fin 4) => f 2) h; simp [σ1, σ2] at this)]
    simp only [Fin.prod_univ_four, σ1, σ2, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    change M (i, c) * M (i₂, c₂) * M (i₁, c₁) * M (r, j) +
      M (i, c) * M (i₂, c₂) * M (i₁, j) * M (r, c₁) = _
    ring
  · intro σ _ hσ
    by_cases h0 : σ 0 = 0
    · by_cases h1 : σ 1 = 1
      · exfalso; apply hσ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h20 : σ 2 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h21 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have h30 : σ 3 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h31 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        have h2 : σ 2 = 2 ∨ σ 2 = 3 := by
          have : (σ 2).val < 4 := (σ 2).isLt
          have h0' : (σ 2).val ≠ 0 := fun hv => h20 (Fin.ext hv)
          have h1' : (σ 2).val ≠ 1 := fun hv => h21 (Fin.ext hv)
          omega
        have h3 : σ 3 = 2 ∨ σ 3 = 3 := by
          have : (σ 3).val < 4 := (σ 3).isLt
          have h0' : (σ 3).val ≠ 0 := fun hv => h30 (Fin.ext hv)
          have h1' : (σ 3).val ≠ 1 := fun hv => h31 (Fin.ext hv)
          omega
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        · exact absurd (h2.trans h3.symm) h23
        · left; ext x; fin_cases x <;> simp [σ1, h0, h1, h2, h3]
        · right; ext x; fin_cases x <;> simp [σ2, h0, h1, h2, h3] <;> rfl
        · exact absurd (h2.trans h3.symm) h23
      · exact Finset.prod_eq_zero (Finset.mem_univ 1) (hM1 (σ 1) h1)
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (hM0 (σ 0) h0)

/-- Permanent of a 4×4 matrix where row `i₂` is singleton at `c₂`, row `i₁` vanishes outside `{c₁, c₂}`,
    and row `i` vanishes outside `{c, c'}` (leaving `2 × 2` permanent on `{i, r} × {c, c'}`). -/
lemma permN_row_two_entries
    (M : Fin 4 × Fin 4 → K)
    (r i i₁ i₂ c c' c₁ c₂ : Fin 4)
    (hrows : i ≠ i₂ ∧ i ≠ i₁ ∧ i ≠ r ∧ i₂ ≠ i₁ ∧ i₂ ≠ r ∧ i₁ ≠ r)
    (hcols : c ≠ c' ∧ c ≠ c₁ ∧ c ≠ c₂ ∧ c' ≠ c₁ ∧ c' ≠ c₂ ∧ c₁ ≠ c₂)
    (hi₁ : ∀ col, col ≠ c₁ → col ≠ c₂ → M (i₁, col) = 0)
    (hi₂ : ∀ col ≠ c₂, M (i₂, col) = 0) :
    permN M = M (i₁, c₁) * M (i₂, c₂) * (M (i, c) * M (r, c') + M (i, c') * M (r, c)) := by
  let fR : Fin 4 → Fin 4 := ![i₂, i₁, i, r]
  let fC : Fin 4 → Fin 4 := ![c₂, c₁, c, c']
  have hfR : Function.Injective fR := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fR] at hab <;>
      first | rfl | exact absurd hab hrows.1 | exact absurd hab.symm hrows.1
            | exact absurd hab hrows.2.1 | exact absurd hab.symm hrows.2.1
            | exact absurd hab hrows.2.2.1 | exact absurd hab.symm hrows.2.2.1
            | exact absurd hab hrows.2.2.2.1 | exact absurd hab.symm hrows.2.2.2.1
            | exact absurd hab hrows.2.2.2.2.1 | exact absurd hab.symm hrows.2.2.2.2.1
            | exact absurd hab hrows.2.2.2.2.2 | exact absurd hab.symm hrows.2.2.2.2.2
  have hfC : Function.Injective fC := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fC] at hab <;>
      first | rfl | exact absurd hab hcols.1 | exact absurd hab.symm hcols.1
            | exact absurd hab hcols.2.1 | exact absurd hab.symm hcols.2.1
            | exact absurd hab hcols.2.2.1 | exact absurd hab.symm hcols.2.2.1
            | exact absurd hab hcols.2.2.2.1 | exact absurd hab.symm hcols.2.2.2.1
            | exact absurd hab hcols.2.2.2.2.1 | exact absurd hab.symm hcols.2.2.2.2.1
            | exact absurd hab hcols.2.2.2.2.2 | exact absurd hab.symm hcols.2.2.2.2.2
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)
  let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective fC (Finite.injective_iff_bijective.mp hfC)
  rw [← perm4_perm_rows_cols π ρ M]
  unfold permN
  have hM0 : ∀ k : Fin 4, k ≠ 0 → M (π 0, ρ k) = 0 := fun k hk =>
    hi₂ (ρ k) (fun h => hk (ρ.injective (by simpa [ρ, fC] using h)))
  have hM1 : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → M (π 1, ρ k) = 0 := fun k hk0 hk1 =>
    hi₁ (ρ k) (fun h => hk1 (ρ.injective (by simpa [ρ, fC] using h)))
              (fun h => hk0 (ρ.injective (by simpa [ρ, fC] using h)))
  let σ1 : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hsub : ({σ1, σ2} : Finset (Equiv.Perm (Fin 4))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by intro h; have := congrArg (fun f : Equiv.Perm (Fin 4) => f 2) h; simp [σ1, σ2] at this)]
    simp only [Fin.prod_univ_four, σ1, σ2, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    change M (i₂, c₂) * M (i₁, c₁) * M (i, c) * M (r, c') +
      M (i₂, c₂) * M (i₁, c₁) * M (i, c') * M (r, c) = _
    ring
  · intro σ _ hσ
    by_cases h0 : σ 0 = 0
    · by_cases h1 : σ 1 = 1
      · exfalso; apply hσ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h20 : σ 2 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h21 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have h30 : σ 3 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h31 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans h1.symm)) (by decide)
        have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        have h2 : σ 2 = 2 ∨ σ 2 = 3 := by
          have : (σ 2).val < 4 := (σ 2).isLt
          have h0' : (σ 2).val ≠ 0 := fun hv => h20 (Fin.ext hv)
          have h1' : (σ 2).val ≠ 1 := fun hv => h21 (Fin.ext hv)
          omega
        have h3 : σ 3 = 2 ∨ σ 3 = 3 := by
          have : (σ 3).val < 4 := (σ 3).isLt
          have h0' : (σ 3).val ≠ 0 := fun hv => h30 (Fin.ext hv)
          have h1' : (σ 3).val ≠ 1 := fun hv => h31 (Fin.ext hv)
          omega
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        · exact absurd (h2.trans h3.symm) h23
        · left; ext x; fin_cases x <;> simp [σ1, h0, h1, h2, h3]
        · right; ext x; fin_cases x <;> simp [σ2, h0, h1, h2, h3] <;> rfl
        · exact absurd (h2.trans h3.symm) h23
      · have h10 : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
        exact Finset.prod_eq_zero (Finset.mem_univ 1) (hM1 (σ 1) h10 h1)
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (hM0 (σ 0) h0)

set_option maxHeartbeats 1600000 in
/-- **Full Lemma 6.6 (Subspace Form)**:
    Over any field `K` with `2 ≠ 0`, any subspace `L ≤ (Fin 4 × Fin 4 → K)` of dimension ≥ 11
    on which `permN` vanishes identically is contained in `{row r = 0}` for some `r : Fin 4`
    or in `{col c = 0}` for some `c : Fin 4`. -/
theorem lemma66_vanishing_subspace_zero_row_or_col (h2 : (2 : K) ≠ 0)
    (L : Submodule K (Fin 4 × Fin 4 → K))
    (hdim : 11 ≤ Module.finrank K L)
    (hvan : ∀ M ∈ L, permN M = 0) :
    (∃ r : Fin 4, ∀ M ∈ L, ∀ j : Fin 4, M (r, j) = 0) ∨
    (∃ c : Fin 4, ∀ M ∈ L, ∀ i : Fin 4, M (i, c) = 0) := by
  have hrow_case : ∀ (L0 : Submodule K (Fin 4 × Fin 4 → K)),
      (∀ M ∈ L0, permN M = 0) →
      ∀ (Piv : Finset (Fin 4 × Fin 4)) (e : Fin 4 × Fin 4 → (Fin 4 × Fin 4 → K)),
        11 ≤ Piv.card →
        (∀ p ∈ Piv, e p ∈ L0) →
        (∀ p ∈ Piv, ∀ q ∈ Piv, e p q = if p = q then 1 else 0) →
        (∀ M ∈ L0, M = ∑ p ∈ Piv, M p • e p) →
        ∀ r : Fin 4, (∀ j : Fin 4, (r, j) ∉ Piv) →
        ∀ M ∈ L0, ∀ j : Fin 4, M (r, j) = 0 := by
    intro L0 hvan0 Piv e hcard heL hekr hspan r hr_miss
    have hmiss_ex : ∃ (i_m j_m : Fin 4), i_m ≠ r ∧
        ∀ i j : Fin 4, i ≠ r → (i, j) ∉ Piv → i = i_m ∧ j = j_m := by
      let rest : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ r)
      have hsub : Piv ⊆ rest := fun ⟨a, b⟩ hab =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun har => hr_miss b (har ▸ hab)⟩
      have hrest_card : rest.card = 12 := by
        have : rest = Finset.univ \ (Finset.univ.image fun j : Fin 4 => (r, j)) := by
          ext ⟨a, b⟩; simp [rest, eq_comm]
        rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
            Finset.card_univ, Fintype.card_fin]
      have hsdiff_le : (rest \ Piv).card ≤ 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
      by_cases hemp : (rest \ Piv) = ∅
      · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 4, i0 ≠ r := by
          fin_cases r <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        refine ⟨i0, 0, hi0, fun i j hir hnot => ?_⟩
        exfalso
        have : (i, j) ∈ rest \ Piv := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, hnot⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · obtain ⟨⟨im, jm⟩, hmem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have him : im ≠ r := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
        refine ⟨im, jm, him, fun i j hir hnot => ?_⟩
        have hmem2 : (i, j) ∈ rest \ Piv :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, hnot⟩
        have hcard1 : (rest \ Piv).card = 1 := le_antisymm hsdiff_le (Finset.card_pos.mpr ⟨_, hmem⟩)
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
        rw [hq, Finset.mem_singleton] at hmem hmem2
        exact Prod.mk.inj (hmem2.trans hmem.symm)
    obtain ⟨i_m, j_m, him_ne, hmiss⟩ := hmiss_ex
    have hinPiv : ∀ i j : Fin 4, i ≠ r → (i ≠ i_m ∨ j ≠ j_m) → (i, j) ∈ Piv := by
      intro i j hir hne; by_contra hnot
      rcases hmiss i j hir hnot with ⟨rfl, rfl⟩
      exact hne.elim (· rfl) (· rfl)
    have other2 : ∀ a b : Fin 4, a ≠ b → ∃ x y : Fin 4,
        x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y := by
      intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
    -- Step 1a: `e (i, c) (r, j) = 0` for `i ∉ {r, i_m}`, `c ≠ j`, `j ≠ j_m`:
    have hstep1 : ∀ i c j : Fin 4, i ≠ r → i ≠ i_m → c ≠ j → j ≠ j_m →
        e (i, c) (r, j) = 0 := by
      intro i c j hir him hcj hjjm
      obtain ⟨i₂, hi₂r, hi₂im, hi₂i⟩ : ∃ i₂ : Fin 4, i₂ ≠ r ∧ i₂ ≠ i_m ∧ i₂ ≠ i := by
        obtain ⟨x, y, hxr, hxim, hyr, hyim, hxy⟩ := other2 r i_m him_ne.symm
        by_cases hxi : x = i
        · exact ⟨y, hyr, hyim, hxi ▸ hxy.symm⟩
        · exact ⟨x, hxr, hxim, hxi⟩
      obtain ⟨u, v, huc, huj, hvc, hvj, huv⟩ := other2 c j hcj
      obtain ⟨c₁, c₂, hc₁c, hc₁j, hc₂c, hc₂j, hc₁c₂, hc₁jm⟩ :
          ∃ c₁ c₂ : Fin 4, c₁ ≠ c ∧ c₁ ≠ j ∧ c₂ ≠ c ∧ c₂ ≠ j ∧ c₁ ≠ c₂ ∧ c₁ ≠ j_m := by
        by_cases hujm : u = j_m
        · exact ⟨v, u, hvc, hvj, huc, huj, huv.symm, fun h => huv (hujm.trans h.symm)⟩
        · exact ⟨u, v, huc, huj, hvc, hvj, huv, hujm⟩
      have hp : (i, c) ∈ Piv := hinPiv i c hir (Or.inl him)
      have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
      have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
      have hM_perm : ∀ t₀ t₁ t₂ : K,
          t₀ * t₂ * (t₁ * (t₀ * e (i, c) (r, j) + t₁ * e (i_m, c₁) (r, j) + t₂ * e (i₂, c₂) (r, j))) = 0 := by
        intro t₀ t₁ t₂
        let M : Fin 4 × Fin 4 → K := t₀ • e (i, c) + t₁ • e (i_m, c₁) + t₂ • e (i₂, c₂)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.smul_mem _ (heL _ hp)) (L0.smul_mem _ (heL _ hp₁)))
          (L0.smul_mem _ (heL _ hp₂))
        have h0 := hvan0 M hML
        have hM_eq := permN_two_singleton_rows M r i i_m i₂ c c₁ c₂ j
          ⟨hi₂i.symm, him, hir, hi₂im, hi₂r, him_ne⟩
          ⟨hc₂c.symm, hc₁c.symm, hcj, hc₁c₂.symm, hc₂j, hc₁j⟩
          (fun col hcol => by
            have hq := hinPiv i col hir (Or.inl him)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, him.symm, hi₂i])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, hi₂i.symm, hi₂im.symm])
        have hMic : M (i, c) = t₀ := by
          simp [M, hekr _ hp _ hp, hekr _ hp₁ _ hp, hekr _ hp₂ _ hp, him.symm, hi₂i]
        have hMi2c2 : M (i₂, c₂) = t₂ := by
          simp [M, hekr _ hp _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂i.symm, hi₂im.symm]
        have hMim_c1 : M (i_m, c₁) = t₁ := by
          simp [M, hekr _ hp _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him, hi₂im]
        have hMim_j : M (i_m, j) = 0 := by
          have hq := hinPiv i_m j him_ne (Or.inr hjjm)
          simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, him, hi₂im, hc₁j]
        rw [hMic, hMi2c2, hMim_c1, hMim_j, zero_mul, add_zero] at hM_eq
        rw [← h0, hM_eq]; rfl
      have h2e : (2 : K) * e (i, c) (r, j) = 0 := by linear_combination hM_perm 1 1 1 + hM_perm (-1) 1 1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    -- Step 1b: `e (i_m, c₁) (r, j) = 0` for `c₁ ≠ j_m`, `j ≠ j_m`, `c₁ ≠ j`:
    have hstep1_im : ∀ c₁ j : Fin 4, c₁ ≠ j_m → j ≠ j_m → c₁ ≠ j →
        e (i_m, c₁) (r, j) = 0 := by
      intro c₁ j hc₁jm hjjm hc₁j
      obtain ⟨i, i₂, hir, him, hi₂r, hi₂im, hii₂⟩ := other2 r i_m him_ne.symm
      obtain ⟨u, v, huc₁, huj, hvc₁, hvj, huv⟩ := other2 c₁ j hc₁j
      have hp : (i, u) ∈ Piv := hinPiv i u hir (Or.inl him)
      have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
      have hp₂ : (i₂, v) ∈ Piv := hinPiv i₂ v hi₂r (Or.inl hi₂im)
      have hM_perm : ∀ t₀ t₁ t₂ : K,
          t₀ * t₂ * (t₁ * (t₀ * e (i, u) (r, j) + t₁ * e (i_m, c₁) (r, j) + t₂ * e (i₂, v) (r, j))) = 0 := by
        intro t₀ t₁ t₂
        let M : Fin 4 × Fin 4 → K := t₀ • e (i, u) + t₁ • e (i_m, c₁) + t₂ • e (i₂, v)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.smul_mem _ (heL _ hp)) (L0.smul_mem _ (heL _ hp₁)))
          (L0.smul_mem _ (heL _ hp₂))
        have h0 := hvan0 M hML
        have hM_eq := permN_two_singleton_rows M r i i_m i₂ u c₁ v j
          ⟨hii₂, him, hir, hi₂im, hi₂r, him_ne⟩
          ⟨huv, huc₁, huj, hvc₁, hvj, hc₁j⟩
          (fun col hcol => by
            have hq := hinPiv i col hir (Or.inl him)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, him.symm, hii₂.symm])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, hii₂, hi₂im.symm])
        have hMic : M (i, u) = t₀ := by
          simp [M, hekr _ hp _ hp, hekr _ hp₁ _ hp, hekr _ hp₂ _ hp, him.symm, hii₂.symm]
        have hMi2c2 : M (i₂, v) = t₂ := by
          simp [M, hekr _ hp _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hii₂, hi₂im.symm]
        have hMim_c1 : M (i_m, c₁) = t₁ := by
          simp [M, hekr _ hp _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him, hi₂im]
        have hMim_j : M (i_m, j) = 0 := by
          have hq := hinPiv i_m j him_ne (Or.inr hjjm)
          simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, him, hi₂im, hc₁j]
        rw [hMic, hMi2c2, hMim_c1, hMim_j, zero_mul, add_zero] at hM_eq
        rw [← h0, hM_eq]; rfl
      have h2e : (2 : K) * e (i_m, c₁) (r, j) = 0 := by linear_combination hM_perm 1 1 1 + hM_perm 1 (-1) 1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    -- Step 1c: If `(i_m, j_m) ∈ Piv`, then `e (i_m, j_m) (r, j) = 0` for `j ≠ j_m`:
    have hstep1_imjm : (i_m, j_m) ∈ Piv → ∀ j : Fin 4, j ≠ j_m → e (i_m, j_m) (r, j) = 0 := by
      intro hp j hjjm
      obtain ⟨i, i₂, hir, him, hi₂r, hi₂im, hii₂⟩ := other2 r i_m him_ne.symm
      obtain ⟨c₁, c₂, hc₁jm, hc₁j, hc₂jm, hc₂j, hc₁c₂⟩ := other2 j_m j hjjm.symm
      have hp₁ : (i, c₁) ∈ Piv := hinPiv i c₁ hir (Or.inl him)
      have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
      have hM_perm : ∀ t₀ t₁ t₂ : K,
          t₀ * t₂ * (t₁ * (t₀ * e (i_m, j_m) (r, j) + t₁ * e (i, c₁) (r, j) + t₂ * e (i₂, c₂) (r, j))) = 0 := by
        intro t₀ t₁ t₂
        let M : Fin 4 × Fin 4 → K := t₀ • e (i_m, j_m) + t₁ • e (i, c₁) + t₂ • e (i₂, c₂)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.smul_mem _ (heL _ hp)) (L0.smul_mem _ (heL _ hp₁)))
          (L0.smul_mem _ (heL _ hp₂))
        have h0 := hvan0 M hML
        have hM_eq := permN_two_singleton_rows M r i_m i i₂ j_m c₁ c₂ j
          ⟨hi₂im.symm, him.symm, him_ne, hii₂.symm, hi₂r, hir⟩
          ⟨hc₂jm.symm, hc₁jm.symm, hjjm.symm, hc₁c₂.symm, hc₂j, hc₁j⟩
          (fun col hcol => by
            have hq := hinPiv i_m col him_ne (Or.inr hcol)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, him, hi₂im])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, hi₂im.symm, hii₂])
        have hM0 : M (i_m, j_m) = t₀ := by
          simp [M, hekr _ hp _ hp, hekr _ hp₁ _ hp, hekr _ hp₂ _ hp, him, hi₂im]
        have hM2 : M (i₂, c₂) = t₂ := by
          simp [M, hekr _ hp _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂im.symm, hii₂]
        have hM1 : M (i, c₁) = t₁ := by
          simp [M, hekr _ hp _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him.symm, hii₂.symm]
        have hMj : M (i, j) = 0 := by
          have hq := hinPiv i j hir (Or.inl him)
          simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, him.symm, hii₂.symm, hc₁j]
        rw [hM0, hM2, hM1, hMj, zero_mul, add_zero] at hM_eq
        rw [← h0, hM_eq]; rfl
      have h2e : (2 : K) * e (i_m, j_m) (r, j) = 0 := by linear_combination hM_perm 1 1 1 + hM_perm (-1) 1 1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    -- Step 2a: `e (i, c) (r, c) = 0` for `i ∉ {r, i_m}`, `c ≠ j_m`:
    have hstep2_diag : ∀ i c : Fin 4, i ≠ r → i ≠ i_m → c ≠ j_m → e (i, c) (r, c) = 0 := by
      intro i c hir him hcjm
      have hpair : ∀ a b : Fin 4, a ≠ j_m → b ≠ j_m → a ≠ b →
          e (i, a) (r, a) + e (i, b) (r, b) = 0 := by
        intro a b hajm hbjm hab
        obtain ⟨i₂, hi₂r, hi₂im, hi₂i⟩ : ∃ i₂ : Fin 4, i₂ ≠ r ∧ i₂ ≠ i_m ∧ i₂ ≠ i := by
          obtain ⟨x, y, hxr, hxim, hyr, hyim, hxy⟩ := other2 r i_m him_ne.symm
          by_cases hxi : x = i
          · exact ⟨y, hyr, hyim, hxi ▸ hxy.symm⟩
          · exact ⟨x, hxr, hxim, hxi⟩
        obtain ⟨c₁, hc₁a, hc₁b, hc₁jm⟩ : ∃ c₁ : Fin 4, c₁ ≠ a ∧ c₁ ≠ b ∧ c₁ ≠ j_m := by
          obtain ⟨x, y, hxa, hxb, hya, hyb, hxy⟩ := other2 a b hab
          by_cases hx : x = j_m
          · exact ⟨y, hya, hyb, hx ▸ hxy.symm⟩
          · exact ⟨x, hxa, hxb, hx⟩
        have hpa : (i, a) ∈ Piv := hinPiv i a hir (Or.inl him)
        have hpb : (i, b) ∈ Piv := hinPiv i b hir (Or.inl him)
        have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
        have hp₂ : (i₂, j_m) ∈ Piv := hinPiv i₂ j_m hi₂r (Or.inl hi₂im)
        let M : Fin 4 × Fin 4 → K := e (i, a) + e (i, b) + e (i_m, c₁) + e (i₂, j_m)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.add_mem (heL _ hpa) (heL _ hpb)) (heL _ hp₁)) (heL _ hp₂)
        have h0 := hvan0 M hML
        have hM_eq := permN_row_two_entries M r i i_m i₂ a b c₁ j_m
          ⟨hi₂i.symm, him, hir, hi₂im, hi₂r, him_ne⟩
          ⟨hab, hc₁a.symm, hajm, hc₁b.symm, hbjm, hc₁jm⟩
          (fun col hcol1 hcol2 => by
            have hq := hinPiv i_m col him_ne (Or.inr hcol2)
            simp [M, hekr _ hpa _ hq, hekr _ hpb _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
              hcol1.symm, him, hi₂im])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hpa _ hq, hekr _ hpb _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
              hcol.symm, hi₂i.symm, hi₂im.symm])
        have hMim : M (i_m, c₁) = 1 := by
          simp [M, hekr _ hpa _ hp₁, hekr _ hpb _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him, hi₂im]
        have hMi2 : M (i₂, j_m) = 1 := by
          simp [M, hekr _ hpa _ hp₂, hekr _ hpb _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂i.symm, hi₂im.symm]
        have hMia : M (i, a) = 1 := by
          simp [M, hekr _ hpa _ hpa, hekr _ hpb _ hpa, hekr _ hp₁ _ hpa, hekr _ hp₂ _ hpa, hab.symm, him.symm, hi₂i]
        have hMib : M (i, b) = 1 := by
          simp [M, hekr _ hpa _ hpb, hekr _ hpb _ hpb, hekr _ hp₁ _ hpb, hekr _ hp₂ _ hpb, hab, him.symm, hi₂i]
        have hMrb : M (r, b) = e (i, b) (r, b) := by
          simp [M, hstep1 i a b hir him hab hbjm, hstep1_im c₁ b hc₁jm hbjm hc₁b,
                hstep1 i₂ j_m b hi₂r hi₂im hbjm.symm hbjm]
        have hMra : M (r, a) = e (i, a) (r, a) := by
          simp [M, hstep1 i b a hir him hab.symm hajm, hstep1_im c₁ a hc₁jm hajm hc₁a,
                hstep1 i₂ j_m a hi₂r hi₂im hajm.symm hajm]
        rw [hMim, hMi2, hMia, hMib, hMrb, hMra] at hM_eq
        linear_combination h0 - hM_eq
      obtain ⟨b, c', hbc, hbj, hc'c, hc'j, hbc'⟩ := other2 c j_m hcjm
      have h1 := hpair c b hcjm hbj hbc.symm
      have h2' := hpair b c' hbj hc'j hbc'
      have h3 := hpair c' c hc'j hcjm hc'c
      have h2a : (2 : K) * e (i, c) (r, c) = 0 := by linear_combination h1 - h2' + h3
      exact (mul_eq_zero.mp h2a).resolve_left h2
    -- Step 2b: `e (i_m, c) (r, c) = 0` for `c ≠ j_m`:
    have hstep2_im : ∀ c : Fin 4, c ≠ j_m → e (i_m, c) (r, c) = 0 := by
      intro c hcjm
      have hpair : ∀ a b : Fin 4, a ≠ j_m → b ≠ j_m → a ≠ b →
          e (i_m, a) (r, a) + e (i_m, b) (r, b) = 0 := by
        intro a b hajm hbjm hab
        obtain ⟨i, i₂, hir, him, hi₂r, hi₂im, hii₂⟩ := other2 r i_m him_ne.symm
        obtain ⟨c₁, hc₁a, hc₁b, hc₁jm⟩ : ∃ c₁ : Fin 4, c₁ ≠ a ∧ c₁ ≠ b ∧ c₁ ≠ j_m := by
          obtain ⟨x, y, hxa, hxb, hya, hyb, hxy⟩ := other2 a b hab
          by_cases hx : x = j_m
          · exact ⟨y, hya, hyb, hx ▸ hxy.symm⟩
          · exact ⟨x, hxa, hxb, hx⟩
        have hpa : (i_m, a) ∈ Piv := hinPiv i_m a him_ne (Or.inr hajm)
        have hpb : (i_m, b) ∈ Piv := hinPiv i_m b him_ne (Or.inr hbjm)
        have hp₁ : (i, c₁) ∈ Piv := hinPiv i c₁ hir (Or.inl him)
        have hp₂ : (i₂, j_m) ∈ Piv := hinPiv i₂ j_m hi₂r (Or.inl hi₂im)
        let M : Fin 4 × Fin 4 → K := e (i_m, a) + e (i_m, b) + e (i, c₁) + e (i₂, j_m)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.add_mem (heL _ hpa) (heL _ hpb)) (heL _ hp₁)) (heL _ hp₂)
        have h0 := hvan0 M hML
        have hM_eq := permN_row_two_entries M r i_m i i₂ a b c₁ j_m
          ⟨hi₂im.symm, him.symm, him_ne, hii₂.symm, hi₂r, hir⟩
          ⟨hab, hc₁a.symm, hajm, hc₁b.symm, hbjm, hc₁jm⟩
          (fun col hcol1 _ => by
            have hq := hinPiv i col hir (Or.inl him)
            simp [M, hekr _ hpa _ hq, hekr _ hpb _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
              hcol1.symm, him.symm, hii₂.symm])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hpa _ hq, hekr _ hpb _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
              hcol.symm, hi₂im.symm, hii₂])
        have hMi : M (i, c₁) = 1 := by
          simp [M, hekr _ hpa _ hp₁, hekr _ hpb _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him.symm, hii₂.symm]
        have hMi2 : M (i₂, j_m) = 1 := by
          simp [M, hekr _ hpa _ hp₂, hekr _ hpb _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂im.symm, hii₂]
        have hMa : M (i_m, a) = 1 := by
          simp [M, hekr _ hpa _ hpa, hekr _ hpb _ hpa, hekr _ hp₁ _ hpa, hekr _ hp₂ _ hpa, hab.symm, him, hi₂im]
        have hMb : M (i_m, b) = 1 := by
          simp [M, hekr _ hpa _ hpb, hekr _ hpb _ hpb, hekr _ hp₁ _ hpb, hekr _ hp₂ _ hpb, hab, him, hi₂im]
        have hMrb : M (r, b) = e (i_m, b) (r, b) := by
          simp [M, hstep1_im a b hajm hbjm hab, hstep1 i c₁ b hir him hc₁b hbjm,
                hstep1 i₂ j_m b hi₂r hi₂im hbjm.symm hbjm]
        have hMra : M (r, a) = e (i_m, a) (r, a) := by
          simp [M, hstep1_im b a hbjm hajm hab.symm, hstep1 i c₁ a hir him hc₁a hajm,
                hstep1 i₂ j_m a hi₂r hi₂im hajm.symm hajm]
        rw [hMi, hMi2, hMa, hMb, hMrb, hMra] at hM_eq
        linear_combination h0 - hM_eq
      obtain ⟨b, c', hbc, hbj, hc'c, hc'j, hbc'⟩ := other2 c j_m hcjm
      have h1 := hpair c b hcjm hbj hbc.symm
      have h2' := hpair b c' hbj hc'j hbc'
      have h3 := hpair c' c hc'j hcjm hc'c
      have h2a : (2 : K) * e (i_m, c) (r, c) = 0 := by linear_combination h1 - h2' + h3
      exact (mul_eq_zero.mp h2a).resolve_left h2
    -- Combine Steps 1 & 2: for ALL `p ∈ Piv` and ALL `j ≠ j_m`, `e p (r, j) = 0`!
    have hall_ne_jm : ∀ p ∈ Piv, ∀ j : Fin 4, j ≠ j_m → e p (r, j) = 0 := by
      rintro ⟨i, c⟩ hp j hjjm
      have hir : i ≠ r := fun h => hr_miss c (h ▸ hp)
      by_cases him : i = i_m
      · rw [him] at hp ⊢
        by_cases hcjm : c = j_m
        · rw [hcjm] at hp ⊢
          exact hstep1_imjm hp j hjjm
        · by_cases hcj : c = j
          · rw [hcj]; exact hstep2_im j hjjm
          · exact hstep1_im c j hcjm hjjm hcj
      · by_cases hcj : c = j
        · rw [hcj]; exact hstep2_diag i j hir him hjjm
        · exact hstep1 i c j hir him hcj hjjm
    -- Step 3a: For `i ∉ {r, i_m}, c ≠ j_m` and `c₁ ≠ j_m`: `e (i, c) (r, j_m) = 0` and `e (i_m, c₁) (r, j_m) = 0`!
    have hstep3a : ∀ i c : Fin 4, i ≠ r → i ≠ i_m → c ≠ j_m → e (i, c) (r, j_m) = 0 := by
      intro i c hir him hcjm
      obtain ⟨i₂, hi₂r, hi₂im, hi₂i⟩ : ∃ i₂ : Fin 4, i₂ ≠ r ∧ i₂ ≠ i_m ∧ i₂ ≠ i := by
        obtain ⟨x, y, hxr, hxim, hyr, hyim, hxy⟩ := other2 r i_m him_ne.symm
        by_cases hxi : x = i
        · exact ⟨y, hyr, hyim, hxi ▸ hxy.symm⟩
        · exact ⟨x, hxr, hxim, hxi⟩
      obtain ⟨c₁, c₂, hc₁c, hc₁jm, hc₂c, hc₂jm, hc₁c₂⟩ := other2 c j_m hcjm
      have hp : (i, c) ∈ Piv := hinPiv i c hir (Or.inl him)
      have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
      have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
      have hM_perm : ∀ t₀ t₁ t₂ : K,
          t₀ * t₂ * (t₁ * (t₀ * e (i, c) (r, j_m) + t₁ * e (i_m, c₁) (r, j_m) + t₂ * e (i₂, c₂) (r, j_m))) = 0 := by
        intro t₀ t₁ t₂
        let M : Fin 4 × Fin 4 → K := t₀ • e (i, c) + t₁ • e (i_m, c₁) + t₂ • e (i₂, c₂)
        have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.smul_mem _ (heL _ hp)) (L0.smul_mem _ (heL _ hp₁)))
          (L0.smul_mem _ (heL _ hp₂))
        have h0 := hvan0 M hML
        have hM_eq := permN_two_singleton_rows M r i i_m i₂ c c₁ c₂ j_m
          ⟨hi₂i.symm, him, hir, hi₂im, hi₂r, him_ne⟩
          ⟨hc₂c.symm, hc₁c.symm, hcjm, hc₁c₂.symm, hc₂jm, hc₁jm⟩
          (fun col hcol => by
            have hq := hinPiv i col hir (Or.inl him)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, him.symm, hi₂i])
          (fun col hcol => by
            have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
            simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, hi₂i.symm, hi₂im.symm])
        have hMic : M (i, c) = t₀ := by
          simp [M, hekr _ hp _ hp, hekr _ hp₁ _ hp, hekr _ hp₂ _ hp, him.symm, hi₂i]
        have hMi2c2 : M (i₂, c₂) = t₂ := by
          simp [M, hekr _ hp _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂i.symm, hi₂im.symm]
        have hMim_c1 : M (i_m, c₁) = t₁ := by
          simp [M, hekr _ hp _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him, hi₂im]
        have hMrc1 : M (r, c₁) = 0 := by
          simp [M, hall_ne_jm _ hp c₁ hc₁jm, hall_ne_jm _ hp₁ c₁ hc₁jm, hall_ne_jm _ hp₂ c₁ hc₁jm]
        rw [hMic, hMi2c2, hMim_c1, hMrc1, mul_zero, add_zero] at hM_eq
        rw [← h0, hM_eq]; rfl
      have h2e : (2 : K) * e (i, c) (r, j_m) = 0 := by linear_combination hM_perm 1 1 1 + hM_perm (-1) 1 1
      exact (mul_eq_zero.mp h2e).resolve_left h2
    have hstep3a_im : ∀ c₁ : Fin 4, c₁ ≠ j_m → e (i_m, c₁) (r, j_m) = 0 := by
      intro c₁ hc₁jm
      obtain ⟨i, i₂, hir, him, hi₂r, hi₂im, hii₂⟩ := other2 r i_m him_ne.symm
      obtain ⟨c, c₂, hcc₁, hcjm, hc₂c₁, hc₂jm, hcc₂⟩ := other2 c₁ j_m hc₁jm
      have hp : (i, c) ∈ Piv := hinPiv i c hir (Or.inl him)
      have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
      have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
      let M : Fin 4 × Fin 4 → K := e (i, c) + e (i_m, c₁) + e (i₂, c₂)
      have hML : M ∈ L0 := L0.add_mem (L0.add_mem (heL _ hp) (heL _ hp₁)) (heL _ hp₂)
      have h0 := hvan0 M hML
      have hM_eq := permN_two_singleton_rows M r i i_m i₂ c c₁ c₂ j_m
        ⟨hii₂, him, hir, hi₂im, hi₂r, him_ne⟩
        ⟨hcc₂, hcc₁, hcjm, hc₂c₁, hc₂jm, hc₁jm⟩
        (fun col hcol => by
          have hq := hinPiv i col hir (Or.inl him)
          simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, him.symm, hii₂.symm])
        (fun col hcol => by
          have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
          simp [M, hekr _ hp _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq, hcol.symm, hii₂, hi₂im.symm])
      have hMic : M (i, c) = 1 := by simp [M, hekr _ hp _ hp, hekr _ hp₁ _ hp, hekr _ hp₂ _ hp, him.symm, hii₂.symm]
      have hMi2c2 : M (i₂, c₂) = 1 := by simp [M, hekr _ hp _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hii₂, hi₂im.symm]
      have hMim_c1 : M (i_m, c₁) = 1 := by simp [M, hekr _ hp _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁, him, hi₂im]
      have hMrc1 : M (r, c₁) = 0 := by simp [M, hall_ne_jm _ hp c₁ hc₁jm, hall_ne_jm _ hp₁ c₁ hc₁jm, hall_ne_jm _ hp₂ c₁ hc₁jm]
      have hMrjm : M (r, j_m) = e (i_m, c₁) (r, j_m) := by
        simp [M, hstep3a i c hir him hcjm, hstep3a i₂ c₂ hi₂r hi₂im hc₂jm]
      rw [hMic, hMi2c2, hMim_c1, hMrc1, hMrjm] at hM_eq
      linear_combination h0 - hM_eq
    -- Step 3b: For `i ∉ {r, i_m}`: `e (i, j_m) (r, j_m) = 0`!
    have hstep3b : ∀ i : Fin 4, i ≠ r → i ≠ i_m → e (i, j_m) (r, j_m) = 0 := by
      intro i hir him
      obtain ⟨i₂, hi₂r, hi₂im, hi₂i⟩ : ∃ i₂ : Fin 4, i₂ ≠ r ∧ i₂ ≠ i_m ∧ i₂ ≠ i := by
        obtain ⟨x, y, hxr, hxim, hyr, hyim, hxy⟩ := other2 r i_m him_ne.symm
        by_cases hxi : x = i
        · exact ⟨y, hyr, hyim, hxi ▸ hxy.symm⟩
        · exact ⟨x, hxr, hxim, hxi⟩
      obtain ⟨c₁, hc₁jm⟩ : ∃ c₁ : Fin 4, c₁ ≠ j_m := by
        fin_cases j_m <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      obtain ⟨c₂, c₃, hc₂c₁, hc₂jm, hc₃c₁, hc₃jm, hc₂c₃⟩ := other2 c₁ j_m hc₁jm
      have hp : (i, j_m) ∈ Piv := hinPiv i j_m hir (Or.inl him)
      have hp' : (i, c₃) ∈ Piv := hinPiv i c₃ hir (Or.inl him)
      have hp₁ : (i_m, c₁) ∈ Piv := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
      have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
      let M : Fin 4 × Fin 4 → K := e (i, j_m) + e (i, c₃) + e (i_m, c₁) + e (i₂, c₂)
      have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.add_mem (heL _ hp) (heL _ hp')) (heL _ hp₁)) (heL _ hp₂)
      have h0 := hvan0 M hML
      have hMr_zero : ∀ col ≠ j_m, M (r, col) = 0 := fun col hcol => by
        simp [M, hall_ne_jm _ hp col hcol, hall_ne_jm _ hp' col hcol,
              hall_ne_jm _ hp₁ col hcol, hall_ne_jm _ hp₂ col hcol]
      have hM_eq := permN_two_singleton_rows M i_m r i i₂ j_m c₁ c₂ c₃
        ⟨hi₂r.symm, hir.symm, him_ne.symm, hi₂i, hi₂im, him⟩
        ⟨hc₂jm.symm, hc₁jm.symm, hc₃jm.symm, hc₂c₁, hc₂c₃, hc₃c₁.symm⟩
        hMr_zero
        (fun col hcol => by
          have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
          simp [M, hekr _ hp _ hq, hekr _ hp' _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
            hcol.symm, hi₂i.symm, hi₂im.symm])
      have hMrjm : M (r, j_m) = e (i, j_m) (r, j_m) := by
        simp [M, hstep3a i c₃ hir him hc₃jm, hstep3a_im c₁ hc₁jm, hstep3a i₂ c₂ hi₂r hi₂im hc₂jm]
      have hMi2 : M (i₂, c₂) = 1 := by
        simp [M, hekr _ hp _ hp₂, hekr _ hp' _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂i.symm, hi₂im.symm]
      have hMic1 : M (i, c₁) = 0 := by
        have hq := hinPiv i c₁ hir (Or.inl him)
        simp [M, hekr _ hp _ hq, hekr _ hp' _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
              hc₁jm.symm, hc₃c₁, him.symm, hi₂i]
      have hMic3 : M (i, c₃) = 1 := by
        simp [M, hekr _ hp _ hp', hekr _ hp' _ hp', hekr _ hp₁ _ hp', hekr _ hp₂ _ hp',
              hc₃jm.symm, him.symm, hi₂i]
      have hMimc1 : M (i_m, c₁) = 1 := by
        simp [M, hekr _ hp _ hp₁, hekr _ hp' _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁,
              him, hi₂im]
      rw [hMrjm, hMi2, hMic1, hMic3, hMimc1] at hM_eq
      linear_combination h0 - hM_eq
    -- Finally, handle ALL `p ∈ Piv` (including `(i_m, j_m)` if `|Piv| = 12`):
    have hall_piv : ∀ p ∈ Piv, ∀ j : Fin 4, e p (r, j) = 0 := by
      intro p hp j
      by_cases hjjm : j = j_m
      · rw [hjjm]
        rcases p with ⟨i, c⟩
        have hir : i ≠ r := fun h => hr_miss c (h ▸ hp)
        by_cases him : i = i_m
        · rw [him] at hp ⊢
          by_cases hcjm : c = j_m
          · rw [hcjm] at hp ⊢
            obtain ⟨i1, i₂, hir', him', hi₂r, hi₂im, hii₂⟩ := other2 r i_m him_ne.symm
            obtain ⟨c₁, hc₁jm⟩ : ∃ c₁ : Fin 4, c₁ ≠ j_m := by
              fin_cases j_m <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
            obtain ⟨c₂, c₃, hc₂c₁, hc₂jm, hc₃c₁, hc₃jm, hc₂c₃⟩ := other2 c₁ j_m hc₁jm
            have hp' : (i_m, c₃) ∈ Piv := hinPiv i_m c₃ him_ne (Or.inr hc₃jm)
            have hp₁ : (i1, c₁) ∈ Piv := hinPiv i1 c₁ hir' (Or.inl him')
            have hp₂ : (i₂, c₂) ∈ Piv := hinPiv i₂ c₂ hi₂r (Or.inl hi₂im)
            let M : Fin 4 × Fin 4 → K := e (i_m, j_m) + e (i_m, c₃) + e (i1, c₁) + e (i₂, c₂)
            have hML : M ∈ L0 := L0.add_mem (L0.add_mem (L0.add_mem (heL _ hp) (heL _ hp')) (heL _ hp₁)) (heL _ hp₂)
            have h0 := hvan0 M hML
            have hMr_zero : ∀ col ≠ j_m, M (r, col) = 0 := fun col hcol => by
              simp [M, hall_ne_jm _ hp col hcol, hall_ne_jm _ hp' col hcol,
                    hall_ne_jm _ hp₁ col hcol, hall_ne_jm _ hp₂ col hcol]
            have hM_eq := permN_two_singleton_rows M i1 r i_m i₂ j_m c₁ c₂ c₃
              ⟨hi₂r.symm, him_ne.symm, hir'.symm, hi₂im, hii₂.symm, him'.symm⟩
              ⟨hc₂jm.symm, hc₁jm.symm, hc₃jm.symm, hc₂c₁, hc₂c₃, hc₃c₁.symm⟩
              hMr_zero
              (fun col hcol => by
                have hq := hinPiv i₂ col hi₂r (Or.inl hi₂im)
                simp [M, hekr _ hp _ hq, hekr _ hp' _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
                  hcol.symm, hi₂im.symm, hii₂])
            have hMrjm : M (r, j_m) = e (i_m, j_m) (r, j_m) := by
              simp [M, hstep3a_im c₃ hc₃jm, hstep3a i1 c₁ hir' him' hc₁jm, hstep3a i₂ c₂ hi₂r hi₂im hc₂jm]
            have hMi2 : M (i₂, c₂) = 1 := by
              simp [M, hekr _ hp _ hp₂, hekr _ hp' _ hp₂, hekr _ hp₁ _ hp₂, hekr _ hp₂ _ hp₂, hi₂im.symm, hii₂]
            have hMimc1 : M (i_m, c₁) = 0 := by
              have hq := hinPiv i_m c₁ him_ne (Or.inr hc₁jm)
              simp [M, hekr _ hp _ hq, hekr _ hp' _ hq, hekr _ hp₁ _ hq, hekr _ hp₂ _ hq,
                    hc₁jm.symm, hc₃c₁, him', hi₂im]
            have hMimc3 : M (i_m, c₃) = 1 := by
              simp [M, hekr _ hp _ hp', hekr _ hp' _ hp', hekr _ hp₁ _ hp', hekr _ hp₂ _ hp',
                    hc₃jm.symm, him', hi₂im]
            have hMic1 : M (i1, c₁) = 1 := by
              simp [M, hekr _ hp _ hp₁, hekr _ hp' _ hp₁, hekr _ hp₁ _ hp₁, hekr _ hp₂ _ hp₁,
                    him'.symm, hii₂.symm]
            rw [hMrjm, hMi2, hMimc1, hMimc3, hMic1] at hM_eq
            linear_combination h0 - hM_eq
          · exact hstep3a_im c hcjm
        · by_cases hcjm : c = j_m
          · rw [hcjm]; exact hstep3b i hir him
          · exact hstep3a i c hir him hcjm
      · exact hall_ne_jm p hp j hjjm
    intro M hML j
    rw [hspan M hML]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun p hp => by rw [hall_piv p hp j, mul_zero]
  -- Now apply `exists_reduced_rref_basis` via `pairEquiv 4`:
  let eEquiv : (Fin 4 × Fin 4 → K) ≃ₗ[K] (Fin 16 → K) :=
    LinearEquiv.funCongrLeft K K (pairEquiv 4).symm
  let L' : Submodule K (Fin 16 → K) := L.map eEquiv.toLinearMap
  have hdim' : Module.finrank K L' = Module.finrank K L := LinearEquiv.finrank_map_eq eEquiv L
  obtain ⟨Piv', e', hcard', heL', helt', hekr', hspan'⟩ := exists_reduced_rref_basis L'
  let Piv : Finset (Fin 4 × Fin 4) := Piv'.map (pairEquiv 4).symm.toEmbedding
  let e : Fin 4 × Fin 4 → (Fin 4 × Fin 4 → K) := fun p => eEquiv.symm (e' (pairEquiv 4 p))
  have hPiv_card : Piv.card = Module.finrank K L := by rw [Finset.card_map, hcard', hdim']
  have hmem_iff : ∀ p : Fin 4 × Fin 4, p ∈ Piv ↔ pairEquiv 4 p ∈ Piv' := fun p => by
    simp only [Piv, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa using hq
    · intro hp; exact ⟨pairEquiv 4 p, hp, by simp⟩
  have heL : ∀ p ∈ Piv, e p ∈ L := fun p hp => by
    rcases heL' _ ((hmem_iff p).mp hp) with ⟨v, hvL, hveq⟩
    change eEquiv.symm (e' (pairEquiv 4 p)) ∈ L; rw [← hveq]; simpa using hvL
  have hekr : ∀ p ∈ Piv, ∀ q ∈ Piv, e p q = if p = q then 1 else 0 := fun p hp q hq => by
    have h := hekr' _ ((hmem_iff p).mp hp) _ ((hmem_iff q).mp hq)
    simpa [e, eEquiv, (pairEquiv 4).injective.eq_iff] using h
  have hspan : ∀ M ∈ L, M = ∑ p ∈ Piv, M p • e p := fun M hML => by
    have h1 := hspan' (eEquiv M) ⟨M, hML, rfl⟩
    have h2 := congrArg eEquiv.symm h1
    simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul] at h2
    conv_lhs => rw [h2]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [e, eEquiv]
  -- By Hall's theorem + `permN_ne_zero_of_rref_matching`, `Piv` misses a row or a column:
  have hno : ¬ ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, (i, σ i) ∈ Piv := by
    rintro ⟨σ, hσ⟩
    let ef : Fin 4 → (Fin 4 × Fin 4 → K) := fun i => e (i, σ i)
    obtain ⟨S, hS⟩ := permN_ne_zero_of_rref_matching ef σ
      (fun i => by
        change e (i, σ i) (i, σ i) = 1
        rw [hekr _ (hσ i) _ (hσ i)]; simp)
      (fun i r c hri => by
        have := helt' _ ((hmem_iff (i, σ i)).mp (hσ i)) (pairEquiv 4 (r, c)) (pairEquiv_lt_of_row_lt hri)
        simpa [ef, e, eEquiv] using this)
      (fun i c hc => by
        have := helt' _ ((hmem_iff (i, σ i)).mp (hσ i)) (pairEquiv 4 (i, c)) (pairEquiv_lt_of_row_eq_col_lt hc)
        simpa [ef, e, eEquiv] using this)
    have hsum_mem : (fun p => ∑ i ∈ S, ef i p) ∈ L := by
      have : (fun p => ∑ i ∈ S, ef i p) = ∑ i ∈ S, ef i := by funext p; simp
      rw [this]; exact Submodule.sum_mem L fun i _ => heL _ (hσ i)
    exact hS (hvan _ hsum_mem)
  rcases exists_empty_row_or_col_of_no_matching (by omega) Piv hno (by omega) with ⟨r, hr⟩ | ⟨c, hc⟩
  · left; exact ⟨r, hrow_case L hvan Piv e (by omega) heL hekr hspan r hr⟩
  · right
    let trEquiv : (Fin 4 × Fin 4 → K) ≃ₗ[K] (Fin 4 × Fin 4 → K) :=
      { toFun := fun M p => M (p.2, p.1)
        invFun := fun M p => M (p.2, p.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let Lt : Submodule K (Fin 4 × Fin 4 → K) := L.map trEquiv.toLinearMap
    have hvan_t : ∀ M ∈ Lt, permN M = 0 := by
      rintro _ ⟨M, hML, rfl⟩
      exact (perm4_transpose M).trans (hvan M hML)
    let swapEmb : Fin 4 × Fin 4 ↪ Fin 4 × Fin 4 :=
      ⟨fun p => (p.2, p.1), fun a b h => by cases a; cases b; simp at h; exact Prod.ext h.2 h.1⟩
    let Pivt : Finset (Fin 4 × Fin 4) := Piv.map swapEmb
    let et : Fin 4 × Fin 4 → (Fin 4 × Fin 4 → K) := fun p => trEquiv (e (p.2, p.1))
    have hrow_t := hrow_case Lt hvan_t Pivt et (by rw [Finset.card_map]; omega)
      (fun p hp => by
        simp only [Pivt, Finset.mem_map] at hp
        rcases hp with ⟨⟨a, b⟩, hq, rfl⟩
        exact ⟨e (a, b), heL (a, b) hq, rfl⟩)
      (fun p hp q hq => by
        simp only [Pivt, Finset.mem_map] at hp hq
        rcases hp with ⟨⟨a, b⟩, hp', rfl⟩; rcases hq with ⟨⟨c', d'⟩, hq', rfl⟩
        have h := hekr (a, b) hp' (c', d') hq'
        change e (a, b) (c', d') = if swapEmb (a, b) = swapEmb (c', d') then 1 else 0
        simp only [swapEmb.injective.eq_iff]; exact h)
      (fun M hMt => by
        rcases hMt with ⟨M0, hM0, rfl⟩
        have h1 := congrArg trEquiv (hspan M0 hM0)
        simp only [map_sum, map_smul] at h1
        change trEquiv M0 = ∑ p ∈ Pivt, trEquiv M0 p • et p
        conv_lhs => rw [h1]
        conv_rhs => rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ => rfl)
      c (fun j hmem => by
        simp only [Pivt, Finset.mem_map] at hmem
        rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
        have hbc : b = c := congrArg Prod.fst heq
        exact hc a (hbc ▸ hab))
    exact ⟨c, fun M hML i => hrow_t (trEquiv M) ⟨M, hML, rfl⟩ i⟩

/-! ### Part 6: Proposition 2.4 Full Bridge (`HasHomogeneousABP4 5 genericPerm4 → NormalForm5`) -/

private lemma dot_mulVec_mulVec_eq_sum {R : Type*} [CommRing R]
    (u v : Fin 5 → R) (M2 M3 : Matrix (Fin 5) (Fin 5) R) :
    u ⬝ᵥ (M2 *ᵥ (M3 *ᵥ v)) = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, u i * M2 i j * M3 j k * v k := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

/-- Row-major 4×4 variable matrix in `P16 K`. -/
def varMat16 (K : Type*) [CommRing K] : Fin 4 × Fin 4 → P16 K :=
  fun p => MvPolynomial.X ⟨4 * p.1.val + p.2.val, by omega⟩

/-- `permN (varMat16 K) = NormalForm5.targetPerm4 K`. -/
theorem perm4_eq_targetPerm4 (K : Type*) [CommRing K] :
    permN (varMat16 K) = NormalForm5.targetPerm4 K := by
  unfold permN NormalForm5.targetPerm4 varMat16 r1Var r4Var embed8
  have hpart : ∀ σ : Equiv.Perm (Fin 4),
      (∏ i : Fin 4, (MvPolynomial.X ⟨4 * i.val + (σ i).val, by omega⟩ : P16 K)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if σ 0 = i ∧ σ 3 = j then
          (MvPolynomial.X ⟨i.val, by omega⟩ : P16 K) *
          (MvPolynomial.X ⟨4 + (σ 1).val, by omega⟩ * MvPolynomial.X ⟨8 + (σ 2).val, by omega⟩) *
          MvPolynomial.X ⟨12 + j.val, by omega⟩
        else 0 := by
    intro σ
    rw [Finset.sum_eq_single (σ 0), Finset.sum_eq_single (σ 3)]
    · simp [Fin.prod_univ_four]; ring
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : (∑ σ : Equiv.Perm (Fin 4),
      if σ 0 = i ∧ σ 3 = j then
        (MvPolynomial.X ⟨i.val, by omega⟩ : P16 K) *
        (MvPolynomial.X ⟨4 + (σ 1).val, by omega⟩ * MvPolynomial.X ⟨8 + (σ 2).val, by omega⟩) *
        MvPolynomial.X ⟨12 + j.val, by omega⟩
      else 0) =
      (MvPolynomial.X ⟨i.val, by omega⟩ : P16 K) *
      (∑ σ : Equiv.Perm (Fin 4),
        if σ 0 = i ∧ σ 3 = j then
          (MvPolynomial.X ⟨4 + (σ 1).val, by omega⟩ : P16 K) * MvPolynomial.X ⟨8 + (σ 2).val, by omega⟩
        else 0) *
      MvPolynomial.X ⟨12 + j.val, by omega⟩ := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [hinner]
  congr 2
  have hbij : (∑ σ : Equiv.Perm (Fin 4),
      if σ 0 = i ∧ σ 3 = j then
        (MvPolynomial.X ⟨4 + (σ 1).val, by omega⟩ : P16 K) * MvPolynomial.X ⟨8 + (σ 2).val, by omega⟩
      else 0) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if i ≠ j ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ a ≠ b then
          (MvPolynomial.X ⟨4 + a.val, by omega⟩ : P16 K) * MvPolynomial.X ⟨8 + b.val, by omega⟩
        else 0 := by
    have h1 : ∀ σ : Equiv.Perm (Fin 4),
        (if σ 0 = i ∧ σ 3 = j then
          (MvPolynomial.X ⟨4 + (σ 1).val, by omega⟩ : P16 K) * MvPolynomial.X ⟨8 + (σ 2).val, by omega⟩
        else 0) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          if σ 0 = i ∧ σ 3 = j ∧ σ 1 = a ∧ σ 2 = b then
            (MvPolynomial.X ⟨4 + a.val, by omega⟩ : P16 K) * MvPolynomial.X ⟨8 + b.val, by omega⟩
          else 0 := by
      intro σ
      rw [Finset.sum_eq_single (σ 1), Finset.sum_eq_single (σ 2)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hcond : i ≠ j ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ a ≠ b
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      let f : Fin 4 → Fin 4 := ![i, a, b, j]
      have hfinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [f] at hxy <;>
          first | rfl | exact absurd hxy hcond.1 | exact absurd hxy.symm hcond.1
                | exact absurd hxy hcond.2.1 | exact absurd hxy.symm hcond.2.1
                | exact absurd hxy hcond.2.2.1 | exact absurd hxy.symm hcond.2.2.1
                | exact absurd hxy hcond.2.2.2.1 | exact absurd hxy.symm hcond.2.2.2.1
                | exact absurd hxy hcond.2.2.2.2.1 | exact absurd hxy.symm hcond.2.2.2.2.1
                | exact absurd hxy hcond.2.2.2.2.2 | exact absurd hxy.symm hcond.2.2.2.2.2
      let σ0 : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      rw [Finset.sum_eq_single σ0]
      · simp [σ0, f]
      · intro σ _ hσ
        rw [ite_eq_right_iff]; rintro ⟨h0, h3, h1', h2'⟩
        exfalso; apply hσ; ext x; fin_cases x <;> simp [σ0, f, h0, h1', h2', h3]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [ite_eq_right_iff]; rintro ⟨h0, h3, h1', h2'⟩
      exfalso; apply hcond
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← h0, ← h3]; exact σ.injective.ne (by decide)
      · rw [← h1', ← h0]; exact σ.injective.ne (by decide)
      · rw [← h1', ← h3]; exact σ.injective.ne (by decide)
      · rw [← h2', ← h0]; exact σ.injective.ne (by decide)
      · rw [← h2', ← h3]; exact σ.injective.ne (by decide)
      · rw [← h1', ← h2']; exact σ.injective.ne (by decide)
  rw [hbij]
  fin_cases i <;> fin_cases j <;>
    simp [Perm4S2.TMat, Perm4S2.x1, Perm4S2.x2, Perm4S2.x3, Perm4S2.x4,
          Perm4S2.y1, Perm4S2.y2, Perm4S2.y3, Perm4S2.y4,
          Fin.sum_univ_four, map_add, map_mul]

/-- If the common kernel of `u : Fin 5 → (Fin 16 → K)` is contained in `{row r = 0}`,
    then there exist `P, Pinv : Matrix (Fin 5) (Fin 5) K` with `Pinv * P = 1` such that
    `(P * u) k` (`k < 4`) is the coordinate functional `M ↦ M (r, k)` and `(P * u) 4` has
    zero coefficients on row `r`. -/
lemma exists_outer_basis_of_ker_le_row (u : Fin 5 → (Fin 16 → K)) (r : Fin 4)
    (hker : ∀ M : Fin 4 × Fin 4 → K,
      (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
      ∀ j : Fin 4, M (r, j) = 0) :
    ∃ P Pinv : Matrix (Fin 5) (Fin 5) K, Pinv * P = 1 ∧
      (∀ (j : Fin 4) (m : Fin 16),
        (∑ k : Fin 5, P ⟨j.val, by omega⟩ k * u k m) =
        if m = ⟨4 * r.val + j.val, by omega⟩ then 1 else 0) ∧
      (∀ j : Fin 4, (∑ k : Fin 5, P 4 k * u k ⟨4 * r.val + j.val, by omega⟩) = 0) := by
  classical
  let φ : (Fin 16 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := fun v k => ∑ m : Fin 16, u k m * v m
      map_add' := fun x y => by funext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext k; simp [Finset.mul_sum, mul_left_comm] }
  have he_in_span : ∀ j : Fin 4,
      ∃ a : Fin 5 → K, ∀ m : Fin 16, (∑ k : Fin 5, a k * u k m) =
        if m = ⟨4 * r.val + j.val, by omega⟩ then 1 else 0 := by
    intro j
    let ψ : (Fin 16 → K) →ₗ[K] K :=
      { toFun := fun v => v ⟨4 * r.val + j.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_le : LinearMap.ker φ ≤ LinearMap.ker ψ := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      let M : Fin 4 × Fin 4 → K := fun p => v ⟨4 * p.1.val + p.2.val, by omega⟩
      have hM : ∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0 := by
        intro k
        have hk := congrFun hv k
        change (∑ m : Fin 16, u k m * v m) = 0 at hk
        rw [← hk]
        exact Equiv.sum_comp (pairEquiv 4) (fun m => u k m * v m)
      exact hker M hM j
    let g0 : LinearMap.range φ →ₗ[K] K :=
      (Submodule.liftQ (LinearMap.ker φ) ψ hker_le).comp
        (LinearMap.quotKerEquivRange φ).symm.toLinearMap
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ)
    let g : (Fin 5 → K) →ₗ[K] K := g0.comp (Submodule.linearProjOfIsCompl _ _ hC)
    refine ⟨fun k => g (Pi.single k 1), fun m => ?_⟩
    have hgv : g (φ (Pi.single m 1)) = ψ (Pi.single m 1) := by
      have hmem : φ (Pi.single m 1) ∈ LinearMap.range φ := ⟨Pi.single m 1, rfl⟩
      have hproj : Submodule.linearProjOfIsCompl (LinearMap.range φ) C hC (φ (Pi.single m 1)) =
          ⟨φ (Pi.single m 1), hmem⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hC ⟨φ (Pi.single m 1), hmem⟩
      change g0 (Submodule.linearProjOfIsCompl (LinearMap.range φ) C hC (φ (Pi.single m 1))) = _
      rw [hproj]
      have hq : (LinearMap.quotKerEquivRange φ).symm ⟨φ (Pi.single m 1), hmem⟩ =
          Submodule.Quotient.mk (Pi.single m 1) := by
        apply (LinearMap.quotKerEquivRange φ).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      change Submodule.liftQ (LinearMap.ker φ) ψ hker_le
          ((LinearMap.quotKerEquivRange φ).symm ⟨φ (Pi.single m 1), hmem⟩) = _
      rw [hq]; rfl
    have hφ_eq : φ (Pi.single m 1) = ∑ k : Fin 5, u k m • Pi.single k (1 : K) := by
      funext k
      simp [φ, Pi.single_apply, Finset.sum_ite_eq']
    rw [hφ_eq, map_sum] at hgv
    simp only [map_smul, smul_eq_mul, ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at hgv
    have hite : (if (⟨4 * r.val + j.val, by omega⟩ : Fin 16) = m then (1 : K) else 0) =
        if m = ⟨4 * r.val + j.val, by omega⟩ then 1 else 0 := by simp [eq_comm]
    rw [hite] at hgv
    rw [← hgv]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  choose A hA using he_in_span
  have hAli : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    intro j
    have hsum := congrArg (fun w : Fin 5 → K => ∑ k : Fin 5, w k * u k ⟨4 * r.val + j.val, by omega⟩) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
               Finset.sum_const_zero] at hsum
    have hexp : (∑ k : Fin 5, (∑ i : Fin 4, g i * A i k) * u k ⟨4 * r.val + j.val, by omega⟩) =
        ∑ i : Fin 4, g i * (∑ k : Fin 5, A i k * u k ⟨4 * r.val + j.val, by omega⟩) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hexp] at hsum
    have h1 : ∀ i : Fin 4, (∑ k : Fin 5, A i k * u k ⟨4 * r.val + j.val, by omega⟩) =
        if j = i then 1 else 0 := fun i => by
      rw [hA i ⟨4 * r.val + j.val, by omega⟩]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : (⟨4 * r.val + j.val, by omega⟩ : Fin 16) ≠ ⟨4 * r.val + i.val, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hij, hne]
    simp_rw [h1] at hsum
    simpa [Finset.sum_ite_eq'] using hsum
  have hex_a4 : ∃ a4 : Fin 5 → K, a4 ∉ Submodule.span K (Set.range A) := by
    by_contra hall; push Not at hall
    have htop : Submodule.span K (Set.range A) = ⊤ :=
      Submodule.eq_top_iff'.mpr fun x => hall x
    have hdim5 : Module.finrank K (Submodule.span K (Set.range A)) = 5 := by
      rw [htop, finrank_top]; simp
    have hdim4 : Module.finrank K (Submodule.span K (Set.range A)) = 4 := by
      rw [finrank_span_eq_card hAli, Fintype.card_fin]
    omega
  obtain ⟨a4, ha4⟩ := hex_a4
  let P0 : Matrix (Fin 5) (Fin 5) K := fun i k =>
    if hi : i.val < 4 then A ⟨i.val, hi⟩ k else a4 k
  have hP0_li : LinearIndependent K (fun i : Fin 5 => P0 i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg4 : g 4 = 0 := by
      by_contra hne
      apply ha4
      have h4eq : a4 = ∑ i : Fin 4, (-(g 4)⁻¹ * g ⟨i.val, by omega⟩) • A i := by
        funext k
        have hk := congrFun hg k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_five,
                   Fin.sum_univ_four, P0, show (0 : Fin 5).val < 4 by decide,
                   show (1 : Fin 5).val < 4 by decide, show (2 : Fin 5).val < 4 by decide,
                   show (3 : Fin 5).val < 4 by decide, show ¬((4 : Fin 5).val < 4) by decide,
                   ↓reduceDIte] at hk ⊢
        change g 0 * A 0 k + g 1 * A 1 k + g 2 * A 2 k + g 3 * A 3 k + g 4 * a4 k = 0 at hk
        change a4 k = -(g 4)⁻¹ * g 0 * A 0 k + -(g 4)⁻¹ * g 1 * A 1 k + -(g 4)⁻¹ * g 2 * A 2 k + -(g 4)⁻¹ * g 3 * A 3 k
        have hinv : (g 4)⁻¹ * g 4 = 1 := inv_mul_cancel₀ hne
        linear_combination (g 4)⁻¹ * hk - a4 k * hinv
      rw [h4eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hg_lo : ∀ i : Fin 4, g ⟨i.val, by omega⟩ = 0 := by
      have hsum : ∑ i : Fin 4, g ⟨i.val, by omega⟩ • A i = 0 := by
        funext k
        have hk := congrFun hg k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_five,
                   Fin.sum_univ_four, hg4, zero_mul, add_zero, P0,
                   show (0 : Fin 5).val < 4 by decide, show (1 : Fin 5).val < 4 by decide,
                   show (2 : Fin 5).val < 4 by decide, show (3 : Fin 5).val < 4 by decide,
                   ↓reduceDIte] at hk ⊢
        exact hk
      exact Fintype.linearIndependent_iff.mp hAli (fun i => g ⟨i.val, by omega⟩) hsum
    intro i
    by_cases hi : i.val < 4
    · exact hg_lo ⟨i.val, hi⟩
    · have : i = 4 := Fin.ext (by omega); rw [this]; exact hg4
  have hP0_det : P0.det ≠ 0 := by
    have hsurj : Function.Surjective P0.transpose.mulVecLin := by
      have hli_t : LinearIndependent K (fun i => P0.transpose.mulVecLin (Pi.single i 1)) := by
        convert hP0_li using 1
        ext i k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have htop : LinearMap.range P0.transpose.mulVecLin = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        have hle : Submodule.span K (Set.range fun i => P0.transpose.mulVecLin (Pi.single i 1)) ≤
            LinearMap.range P0.transpose.mulVecLin := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, rfl⟩
        have h1 : 5 ≤ Module.finrank K (LinearMap.range P0.transpose.mulVecLin) := by
          calc 5 = Module.finrank K (Submodule.span K (Set.range fun i => P0.transpose.mulVecLin (Pi.single i 1))) := by
                rw [finrank_span_eq_card hli_t, Fintype.card_fin]
            _ ≤ Module.finrank K (LinearMap.range P0.transpose.mulVecLin) := Submodule.finrank_mono hle
        have h2 : Module.finrank K (LinearMap.range P0.transpose.mulVecLin) ≤ 5 := by
          have := Submodule.finrank_le (LinearMap.range P0.transpose.mulVecLin); simpa using this
        have h3 : Module.finrank K (Fin 5 → K) = 5 := by simp
        omega
      exact LinearMap.range_eq_top.mp htop
    intro h0
    have h0t : P0.transpose.det = 0 := by rw [Matrix.det_transpose]; exact h0
    have hinj : Function.Injective P0.transpose.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
    have hbij : Function.Bijective (Matrix.toLin (Pi.basisFun K (Fin 5)) (Pi.basisFun K (Fin 5)) P0.transpose) :=
      ⟨hinj, hsurj⟩
    have hunit := LinearEquiv.isUnit_det (LinearEquiv.ofBijective _ hbij)
      (Pi.basisFun K (Fin 5)) (Pi.basisFun K (Fin 5))
    have hmat : LinearMap.toMatrix (Pi.basisFun K (Fin 5)) (Pi.basisFun K (Fin 5))
        (LinearEquiv.ofBijective _ hbij).toLinearMap = P0.transpose :=
      LinearMap.toMatrix_toLin (Pi.basisFun K (Fin 5)) (Pi.basisFun K (Fin 5)) P0.transpose
    rw [hmat] at hunit
    exact hunit.ne_zero h0t
  let P0inv : Matrix (Fin 5) (Fin 5) K := P0⁻¹
  have hP0inv : P0inv * P0 = 1 := Matrix.nonsing_inv_mul P0 (isUnit_iff_ne_zero.mpr hP0_det)
  let α : Fin 4 → K := fun j => ∑ k : Fin 5, P0 4 k * u k ⟨4 * r.val + j.val, by omega⟩
  let P : Matrix (Fin 5) (Fin 5) K := elimLastRow α * P0
  let Pinv : Matrix (Fin 5) (Fin 5) K := P0inv * elimLastRow (-α)
  refine ⟨P, Pinv, ?_, ?_, ?_⟩
  · calc Pinv * P = P0inv * (elimLastRow (-α) * elimLastRow α) * P0 := by simp [P, Pinv, Matrix.mul_assoc]
      _ = P0inv * P0 := by rw [elimLastRow_mul_neg, Matrix.mul_one]
      _ = 1 := hP0inv
  · intro j m
    have h1 : (∑ k : Fin 5, P ⟨j.val, by omega⟩ k * u k m) =
        (elimLastRow α *ᵥ (fun i => ∑ k : Fin 5, P0 i k * u k m)) ⟨j.val, by omega⟩ := by
      simp [P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, (elimLastRow_mulVec α _).2 j]
    simpa [P0, j.isLt] using hA j m
  · intro j
    have h1 : (∑ k : Fin 5, P 4 k * u k ⟨4 * r.val + j.val, by omega⟩) =
        (elimLastRow α *ᵥ (fun i => ∑ k : Fin 5, P0 i k * u k ⟨4 * r.val + j.val, by omega⟩)) 4 := by
      simp [P, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, (elimLastRow_mulVec α _).1]
    have hA_j : ∀ i : Fin 4, (∑ k : Fin 5, P0 ⟨i.val, by omega⟩ k * u k ⟨4 * r.val + j.val, by omega⟩) =
        if j = i then 1 else 0 := fun i => by
      simp only [P0, i.isLt, ↓reduceDIte]
      rw [hA i ⟨4 * r.val + j.val, by omega⟩]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : (⟨4 * r.val + j.val, by omega⟩ : Fin 16) ≠ ⟨4 * r.val + i.val, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        simp [hij, hne]
    simp_rw [hA_j]
    simp [α]

set_option maxHeartbeats 2000000 in
/-- **Proposition 2.4 (Complete Outer Normalization Bridge)**:
    Any width-5 homogeneous ABP computing `genericPerm4` over `ℂ` yields a `NormalForm5 ℂ`
    with `N.abpPoly = NormalForm5.targetPerm4 ℂ` and all `A₀, B₀, a₀, b₀, ℓ₀, μ₀` homogeneous
    of degree 1 in `P8 ℂ`. -/
theorem exists_normalForm5_of_width5_genericPerm4
    (u v : Fin 5 → (Fin 16 → ℂ))
    (A B : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ))
    (habp : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      (∑ m : Fin 16, MvPolynomial.C (u i m) * MvPolynomial.X m) *
      (∑ m : Fin 16, MvPolynomial.C (A i j m) * MvPolynomial.X m) *
      (∑ m : Fin 16, MvPolynomial.C (B j k m) * MvPolynomial.X m) *
      (∑ m : Fin 16, MvPolynomial.C (v k m) * MvPolynomial.X m) : P16 ℂ) =
      permN (varMat16 ℂ)) :
    ∃ (N : NormalForm5 ℂ),
      N.abpPoly = NormalForm5.targetPerm4 ℂ ∧
      N.ℓ₀.IsHomogeneous 1 ∧ N.μ₀.IsHomogeneous 1 ∧
      (∀ i r, (N.A₀ i r).IsHomogeneous 1) ∧
      (∀ r j, (N.B₀ r j).IsHomogeneous 1) ∧
      (∀ r, (N.a₀ r).IsHomogeneous 1) ∧
      (∀ r, (N.b₀ r).IsHomogeneous 1) := by
  have heval_abp : ∀ M : Fin 4 × Fin 4 → ℂ,
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (∑ p : Fin 4 × Fin 4, u i ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
        (∑ p : Fin 4 × Fin 4, A i j ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
        (∑ p : Fin 4 × Fin 4, B j k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
        (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p)) =
      permN M := by
    intro M
    let pt : Fin 16 → ℂ := fun m => M ((pairEquiv 4).symm m)
    have h := congrArg (MvPolynomial.eval pt) habp
    have hlin : ∀ c : Fin 16 → ℂ,
        MvPolynomial.eval pt (∑ m : Fin 16, MvPolynomial.C (c m) * MvPolynomial.X m) =
        ∑ p : Fin 4 × Fin 4, c ⟨4 * p.1.val + p.2.val, by omega⟩ * M p := fun c => by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← Equiv.sum_comp (pairEquiv 4) (fun m => c m * pt m)]
      refine Finset.sum_congr rfl fun p _ => by
        change c (pairEquiv 4 p) * M ((pairEquiv 4).symm (pairEquiv 4 p)) = c (pairEquiv 4 p) * M p
        simp
    have hperm : MvPolynomial.eval pt (permN (varMat16 ℂ)) = permN M := by
      simp only [permN, varMat16, map_sum, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => by
        change M ((pairEquiv 4).symm (pairEquiv 4 (i, σ i))) = M (i, σ i)
        simp
    simpa [map_sum, map_mul, hlin, hperm] using h
  let φu : (Fin 4 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M k => ∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p
      map_add' := fun x y => by funext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext k; simp [Finset.mul_sum, mul_left_comm] }
  let φv : (Fin 4 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun M k => ∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p
      map_add' := fun x y => by funext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext k; simp [Finset.mul_sum, mul_left_comm] }
  have hdim_u : 11 ≤ Module.finrank ℂ (LinearMap.ker φu) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φu
    have h16 : Module.finrank ℂ (Fin 4 × Fin 4 → ℂ) = 16 := by simp
    have h5 : Module.finrank ℂ (LinearMap.range φu) ≤ 5 := by
      have := Submodule.finrank_le (LinearMap.range φu); simpa using this
    omega
  have hdim_v : 11 ≤ Module.finrank ℂ (LinearMap.ker φv) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φv
    have h16 : Module.finrank ℂ (Fin 4 × Fin 4 → ℂ) = 16 := by simp
    have h5 : Module.finrank ℂ (LinearMap.range φv) ≤ 5 := by
      have := Submodule.finrank_le (LinearMap.range φv); simpa using this
    omega
  have hvan_u : ∀ M ∈ LinearMap.ker φu, permN M = 0 := fun M hM => by
    rw [← heval_abp M]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    have hi : (∑ p : Fin 4 × Fin 4, u i ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0 := congrFun hM i
    simp [hi]
  have hvan_v : ∀ M ∈ LinearMap.ker φv, permN M = 0 := fun M hM => by
    rw [← heval_abp M]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    have hk : (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0 := congrFun hM k
    simp [hk]
  have hu_rc := lemma66_vanishing_subspace_zero_row_or_col (by norm_num : (2 : ℂ) ≠ 0) (LinearMap.ker φu) hdim_u hvan_u
  have hv_rc := lemma66_vanishing_subspace_zero_row_or_col (by norm_num : (2 : ℂ) ≠ 0) (LinearMap.ker φv) hdim_v hvan_v
  have hpack_rows : ∀ (u' v' : Fin 5 → (Fin 16 → ℂ)) (A' B' : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ)),
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (∑ m : Fin 16, MvPolynomial.C (u' i m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (A' i j m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (B' j k m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (v' k m) * MvPolynomial.X m) : P16 ℂ) = permN (varMat16 ℂ) →
      (∀ (j : Fin 4) (m : Fin 16), u' ⟨j.val, by omega⟩ m = if m = ⟨j.val, by omega⟩ then 1 else 0) →
      (∀ j : Fin 4, u' 4 ⟨j.val, by omega⟩ = 0) →
      (∀ (j : Fin 4) (m : Fin 16), v' ⟨j.val, by omega⟩ m = if m = ⟨12 + j.val, by omega⟩ then 1 else 0) →
      (∀ j : Fin 4, v' 4 ⟨12 + j.val, by omega⟩ = 0) →
      ∃ (N : NormalForm5 ℂ),
        N.abpPoly = NormalForm5.targetPerm4 ℂ ∧
        N.ℓ₀.IsHomogeneous 1 ∧ N.μ₀.IsHomogeneous 1 ∧
        (∀ i r, (N.A₀ i r).IsHomogeneous 1) ∧ (∀ r j, (N.B₀ r j).IsHomogeneous 1) ∧
        (∀ r, (N.a₀ r).IsHomogeneous 1) ∧ (∀ r, (N.b₀ r).IsHomogeneous 1) := by
    intro u' v' A' B' habp' hu_lt hu4 hv_lt hv4
    let lin8 (c : Fin 16 → ℂ) : P8 ℂ := ∑ m : Fin 8, MvPolynomial.C (c ⟨4 + m.val, by omega⟩) * MvPolynomial.X m
    have hlin8_hom : ∀ c : Fin 16 → ℂ, (lin8 c).IsHomogeneous 1 := fun c =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
        (MvPolynomial.isHomogeneous_X ℂ m).C_mul _
    let N : NormalForm5 ℂ :=
      { ℓ₀ := lin8 (u' 4)
        μ₀ := lin8 (v' 4)
        c₁ := fun i => v' 4 ⟨i.val, by omega⟩
        c₄ := fun j => u' 4 ⟨12 + j.val, by omega⟩
        A₀ := fun i l => lin8 (A' ⟨i.val, by omega⟩ l)
        A₁ := fun p i l => A' ⟨i.val, by omega⟩ l ⟨p.val, by omega⟩
        A₄ := fun q i l => A' ⟨i.val, by omega⟩ l ⟨12 + q.val, by omega⟩
        a₀ := fun l => lin8 (A' 4 l)
        At1 := fun p l => A' 4 l ⟨p.val, by omega⟩
        At4 := fun l q => A' 4 l ⟨12 + q.val, by omega⟩
        B₀ := fun l j => lin8 (B' l ⟨j.val, by omega⟩)
        B₁ := fun p l j => B' l ⟨j.val, by omega⟩ ⟨p.val, by omega⟩
        B₄ := fun q l j => B' l ⟨j.val, by omega⟩ ⟨12 + q.val, by omega⟩
        b₀ := fun l => lin8 (B' l 4)
        Bt1 := fun p l => B' l 4 ⟨p.val, by omega⟩
        Bt4 := fun l q => B' l 4 ⟨12 + q.val, by omega⟩ }
    have hlin16 : ∀ c : Fin 16 → ℂ,
        (∑ m : Fin 16, MvPolynomial.C (c m) * MvPolynomial.X m : P16 ℂ) =
        embed8 (lin8 c) +
          (∑ p : Fin 4, MvPolynomial.C (c ⟨p.val, by omega⟩) * r1Var p) +
          (∑ q : Fin 4, MvPolynomial.C (c ⟨12 + q.val, by omega⟩) * r4Var q) := by
      intro c
      have h16 : ∀ f : Fin 16 → P16 ℂ, (∑ m : Fin 16, f m) =
          (∑ p : Fin 4, f ⟨p.val, by omega⟩) +
          (∑ m : Fin 8, f ⟨4 + m.val, by omega⟩) +
          (∑ q : Fin 4, f ⟨12 + q.val, by omega⟩) := by
        intro f
        simp only [Fin.sum_univ_four, Fin.sum_univ_eight]
        rw [show (Finset.univ : Finset (Fin 16)) =
          {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} by decide]
        simp [Finset.sum_insert, Finset.sum_singleton]; ring
      rw [h16]
      simp only [lin8, r1Var, r4Var, embed8, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      ring
    have huVec_eq : ∀ i : Fin 5, N.uVec i = ∑ m : Fin 16, MvPolynomial.C (u' i m) * MvPolynomial.X m := by
      intro i
      by_cases hi : i.val < 4
      · simp only [NormalForm5.uVec, hi, ↓reduceDIte]
        have hu_i : ∀ m : Fin 16, u' i m = if m = ⟨i.val, by omega⟩ then 1 else 0 := hu_lt ⟨i.val, hi⟩
        rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin 16)]
        · rw [hu_i]; simp [r1Var]
        · intro m _ hm; rw [hu_i]; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4
        rw [hlin16 (u' 4)]
        simp [NormalForm5.uVec, N, hu4]
    have hvVec_eq : ∀ k : Fin 5, N.vVec k = ∑ m : Fin 16, MvPolynomial.C (v' k m) * MvPolynomial.X m := by
      intro k
      by_cases hk : k.val < 4
      · simp only [NormalForm5.vVec, hk, ↓reduceDIte]
        have hv_k : ∀ m : Fin 16, v' k m = if m = ⟨12 + k.val, by omega⟩ then 1 else 0 := hv_lt ⟨k.val, hk⟩
        rw [Finset.sum_eq_single (⟨12 + k.val, by omega⟩ : Fin 16)]
        · rw [hv_k]; simp [r4Var]
        · intro m _ hm; rw [hv_k]; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hk4 : k = 4 := Fin.ext (by omega)
        subst hk4
        rw [hlin16 (v' 4)]
        simp [NormalForm5.vVec, N, hv4]
    have hM2_eq : ∀ i j : Fin 5, N.M2Mat i j = ∑ m : Fin 16, MvPolynomial.C (A' i j m) * MvPolynomial.X m := by
      intro i j
      rw [hlin16 (A' i j)]
      by_cases hi : i.val < 4
      · simp [NormalForm5.M2Mat, hi, N]
      · have hi4 : i = 4 := Fin.ext (by omega); subst hi4; simp [NormalForm5.M2Mat, N]
    have hM3_eq : ∀ j k : Fin 5, N.M3Mat j k = ∑ m : Fin 16, MvPolynomial.C (B' j k m) * MvPolynomial.X m := by
      intro j k
      rw [hlin16 (B' j k)]
      by_cases hk : k.val < 4
      · simp [NormalForm5.M3Mat, hk, N]
      · have hk4 : k = 4 := Fin.ext (by omega); subst hk4; simp [NormalForm5.M3Mat, N]
    refine ⟨N, ?_, hlin8_hom _, hlin8_hom _, fun _ _ => hlin8_hom _, fun _ _ => hlin8_hom _,
            fun _ => hlin8_hom _, fun _ => hlin8_hom _⟩
    rw [← perm4_eq_targetPerm4 ℂ, ← habp', NormalForm5.abpPoly, dot_mulVec_mulVec_eq_sum]
    simp only [huVec_eq, hvVec_eq, hM2_eq, hM3_eq]
  have htwo_rows : ∀ (u0 v0 : Fin 5 → (Fin 16 → ℂ)) (A0 B0 : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ)),
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (∑ m : Fin 16, MvPolynomial.C (u0 i m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (A0 i j m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (B0 j k m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (v0 k m) * MvPolynomial.X m) : P16 ℂ) = permN (varMat16 ℂ) →
      ∀ (ru rv : Fin 4), ru ≠ rv →
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (ru, j) = 0) →
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (rv, j) = 0) →
      ∃ (N : NormalForm5 ℂ),
        N.abpPoly = NormalForm5.targetPerm4 ℂ ∧
        N.ℓ₀.IsHomogeneous 1 ∧ N.μ₀.IsHomogeneous 1 ∧
        (∀ i r, (N.A₀ i r).IsHomogeneous 1) ∧ (∀ r j, (N.B₀ r j).IsHomogeneous 1) ∧
        (∀ r, (N.a₀ r).IsHomogeneous 1) ∧ (∀ r, (N.b₀ r).IsHomogeneous 1) := by
    intro u0 v0 A0 B0 habp0 ru rv hruv hku hkv
    obtain ⟨P, Pinv, hPP, hPu_lt, hPu4⟩ := exists_outer_basis_of_ker_le_row u0 ru hku
    obtain ⟨Q, Qinv, hQQ, hQv_lt, hQv4⟩ := exists_outer_basis_of_ker_le_row v0 rv hkv
    let π1 : Equiv.Perm (Fin 4) := Equiv.swap ru 0
    let π2 : Equiv.Perm (Fin 4) := Equiv.swap (π1 rv) 3
    let π : Equiv.Perm (Fin 4) := (π1.trans π2).symm
    have hπ0 : π 0 = ru := by
      have h20 : π2.symm 0 = 0 := by
        simp only [π2, Equiv.symm_swap]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (by decide)
        intro h; apply hruv; have := congrArg π1 h; simpa [π1] using this
      change π1.symm (π2.symm 0) = ru; rw [h20]; simp [π1]
    have hπ3 : π 3 = rv := by
      change π1.symm (π2.symm 3) = rv; simp [π1, π2]
    let perm16 : Equiv.Perm (Fin 16) :=
      (pairEquiv 4).symm.trans ((Equiv.prodCongr π (Equiv.refl (Fin 4))).trans (pairEquiv 4))
    let ren : P16 ℂ →+* P16 ℂ := MvPolynomial.eval₂Hom MvPolynomial.C (fun m => MvPolynomial.X (perm16.symm m))
    let u' : Fin 5 → (Fin 16 → ℂ) := fun i m => ∑ k : Fin 5, P i k * u0 k (perm16 m)
    let v' : Fin 5 → (Fin 16 → ℂ) := fun k m => ∑ r : Fin 5, Q k r * v0 r (perm16 m)
    let A' : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ) := fun j l m => ∑ r : Fin 5, Pinv r j * A0 r l (perm16 m)
    let B' : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ) := fun l k m => ∑ r : Fin 5, B0 l r (perm16 m) * Qinv r k
    have habp' : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (∑ m : Fin 16, MvPolynomial.C (u' i m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (A' i j m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (B' j k m) * MvPolynomial.X m) *
        (∑ m : Fin 16, MvPolynomial.C (v' k m) * MvPolynomial.X m) : P16 ℂ) = permN (varMat16 ℂ) := by
      have h1 := congrArg ren habp0
      have hperm_ren : ren (permN (varMat16 ℂ)) = permN (varMat16 ℂ) := by
        simp only [permN, varMat16, ren, map_sum, map_prod, MvPolynomial.eval₂Hom_X']
        have hstep : ∀ σ : Equiv.Perm (Fin 4),
            (∏ i : Fin 4, (MvPolynomial.X (perm16.symm ⟨4 * i.val + (σ i).val, by omega⟩) : P16 ℂ)) =
            ∏ i : Fin 4, varMat16 ℂ (π.symm i, σ i) := fun σ =>
          Finset.prod_congr rfl fun i _ => by
            change MvPolynomial.X (perm16.symm (pairEquiv 4 (i, σ i))) = MvPolynomial.X (pairEquiv 4 (π.symm i, σ i))
            simp [perm16]
        simp_rw [hstep]
        exact perm4_perm_rows_cols π.symm (Equiv.refl (Fin 4)) (varMat16 ℂ)
      rw [hperm_ren] at h1
      rw [← h1]
      have hren_lin : ∀ c : Fin 16 → ℂ,
          (∑ m : Fin 16, MvPolynomial.C (c (perm16 m)) * MvPolynomial.X m : P16 ℂ) =
          ren (∑ m : Fin 16, MvPolynomial.C (c m) * MvPolynomial.X m) := fun c => by
        simp only [ren, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        refine (Finset.sum_congr rfl fun m _ => congrArg (MvPolynomial.C (c (perm16 m)) * MvPolynomial.X ·)
          (perm16.symm_apply_apply m).symm).trans ?_
        exact Equiv.sum_comp perm16 (fun m => MvPolynomial.C (c m) * MvPolynomial.X (perm16.symm m))
      let uVec : Fin 5 → P16 ℂ := fun r => ren (∑ m : Fin 16, MvPolynomial.C (u0 r m) * MvPolynomial.X m)
      let vVec : Fin 5 → P16 ℂ := fun k => ren (∑ m : Fin 16, MvPolynomial.C (v0 k m) * MvPolynomial.X m)
      let M2 : Matrix (Fin 5) (Fin 5) (P16 ℂ) := fun r l => ren (∑ m : Fin 16, MvPolynomial.C (A0 r l m) * MvPolynomial.X m)
      let M3 : Matrix (Fin 5) (Fin 5) (P16 ℂ) := fun l k => ren (∑ m : Fin 16, MvPolynomial.C (B0 l k m) * MvPolynomial.X m)
      have hPP_R : (Pinv.map (MvPolynomial.C : ℂ → P16 ℂ)) * (P.map (MvPolynomial.C : ℂ → P16 ℂ)) = 1 := by
        apply Matrix.ext; intro a b
        have h := congrArg (MvPolynomial.C : ℂ → P16 ℂ) (congrFun (congrFun hPP a) b)
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] at h ⊢
        by_cases hab : a = b
        · subst hab; simpa using h
        · simpa [hab] using h
      have hQQ_R : (Qinv.map (MvPolynomial.C : ℂ → P16 ℂ)) * (Q.map (MvPolynomial.C : ℂ → P16 ℂ)) = 1 := by
        apply Matrix.ext; intro a b
        have h := congrArg (MvPolynomial.C : ℂ → P16 ℂ) (congrFun (congrFun hQQ a) b)
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] at h ⊢
        by_cases hab : a = b
        · subst hab; simpa using h
        · simpa [hab] using h
      have hpres := outer_basis_change_preserves_abp uVec vVec M2 M3
        (P.map (MvPolynomial.C : ℂ → P16 ℂ)) (Pinv.map (MvPolynomial.C : ℂ → P16 ℂ))
        (Q.map (MvPolynomial.C : ℂ → P16 ℂ)) (Qinv.map (MvPolynomial.C : ℂ → P16 ℂ)) hPP_R hQQ_R
      have hu_i : ∀ i : Fin 5, (P.map (MvPolynomial.C : ℂ → P16 ℂ) *ᵥ uVec) i =
          ∑ m : Fin 16, MvPolynomial.C (u' i m) * MvPolynomial.X m := fun i => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, uVec, ← hren_lin, u',
                   Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hv_k : ∀ k : Fin 5, (Q.map (MvPolynomial.C : ℂ → P16 ℂ) *ᵥ vVec) k =
          ∑ m : Fin 16, MvPolynomial.C (v' k m) * MvPolynomial.X m := fun k => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vVec, ← hren_lin, v',
                   Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hA_ij : ∀ i j : Fin 5, ((Pinv.map (MvPolynomial.C : ℂ → P16 ℂ))ᵀ * M2) i j =
          ∑ m : Fin 16, MvPolynomial.C (A' i j m) * MvPolynomial.X m := fun i j => by
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.map_apply, M2, ← hren_lin, A',
                   Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      have hB_jk : ∀ j k : Fin 5, (M3 * Qinv.map (MvPolynomial.C : ℂ → P16 ℂ)) j k =
          ∑ m : Fin 16, MvPolynomial.C (B' j k m) * MvPolynomial.X m := fun j k => by
        rw [Matrix.mul_apply]
        simp only [Matrix.map_apply, M3, ← hren_lin, B', Finset.sum_mul, map_sum, map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
      have hL : (P.map (MvPolynomial.C : ℂ → P16 ℂ) *ᵥ uVec) ⬝ᵥ
          (((Pinv.map (MvPolynomial.C : ℂ → P16 ℂ))ᵀ * M2) *ᵥ
            ((M3 * Qinv.map (MvPolynomial.C : ℂ → P16 ℂ)) *ᵥ (Q.map (MvPolynomial.C : ℂ → P16 ℂ) *ᵥ vVec))) =
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
            (∑ m : Fin 16, MvPolynomial.C (u' i m) * MvPolynomial.X m) *
            (∑ m : Fin 16, MvPolynomial.C (A' i j m) * MvPolynomial.X m) *
            (∑ m : Fin 16, MvPolynomial.C (B' j k m) * MvPolynomial.X m) *
            (∑ m : Fin 16, MvPolynomial.C (v' k m) * MvPolynomial.X m) := by
        rw [dot_mulVec_mulVec_eq_sum]
        simp only [hu_i, hv_k, hA_ij, hB_jk]
      rw [← hL, hpres, dot_mulVec_mulVec_eq_sum]
      simp only [uVec, vVec, M2, M3, map_sum, map_mul]
    have hperm_0 : ∀ j : Fin 4, perm16 ⟨j.val, by omega⟩ = ⟨4 * ru.val + j.val, by omega⟩ := fun j => by
      have h0 : (⟨j.val, by omega⟩ : Fin 16) = pairEquiv 4 (0, j) := Fin.ext (by simp [pairEquiv])
      have hr : (⟨4 * ru.val + j.val, by omega⟩ : Fin 16) = pairEquiv 4 (ru, j) := rfl
      rw [h0, hr]; simp [perm16, hπ0]
    have hperm_3 : ∀ j : Fin 4, perm16 ⟨12 + j.val, by omega⟩ = ⟨4 * rv.val + j.val, by omega⟩ := fun j => by
      have h3 : (⟨12 + j.val, by omega⟩ : Fin 16) = pairEquiv 4 (3, j) := Fin.ext (by simp [pairEquiv])
      have hr : (⟨4 * rv.val + j.val, by omega⟩ : Fin 16) = pairEquiv 4 (rv, j) := rfl
      rw [h3, hr]; simp [perm16, hπ3]
    refine hpack_rows u' v' A' B' habp' (fun j m => ?_) (fun j => ?_) (fun j m => ?_) (fun j => ?_)
    · rw [show u' ⟨j.val, by omega⟩ m = ∑ k : Fin 5, P ⟨j.val, by omega⟩ k * u0 k (perm16 m) from rfl,
          hPu_lt j (perm16 m)]
      have hiff : perm16 m = ⟨4 * ru.val + j.val, by omega⟩ ↔ m = ⟨j.val, by omega⟩ := by
        rw [← hperm_0 j]; exact perm16.injective.eq_iff
      simp [hiff]
    · change ∑ k : Fin 5, P 4 k * u0 k (perm16 ⟨j.val, by omega⟩) = 0
      rw [hperm_0 j]; exact hPu4 j
    · rw [show v' ⟨j.val, by omega⟩ m = ∑ r : Fin 5, Q ⟨j.val, by omega⟩ r * v0 r (perm16 m) from rfl,
          hQv_lt j (perm16 m)]
      have hiff : perm16 m = ⟨4 * rv.val + j.val, by omega⟩ ↔ m = ⟨12 + j.val, by omega⟩ := by
        rw [← hperm_3 j]; exact perm16.injective.eq_iff
      simp [hiff]
    · change ∑ r : Fin 5, Q 4 r * v0 r (perm16 ⟨12 + j.val, by omega⟩) = 0
      rw [hperm_3 j]; exact hQv4 j
  have hno_same_row : ∀ (u0 v0 : Fin 5 → (Fin 16 → ℂ)) (A0 B0 : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ)),
      (∀ M : Fin 4 × Fin 4 → ℂ,
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          (∑ p : Fin 4 × Fin 4, u0 i ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p)) = permN M) →
      ∀ r : Fin 4,
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (r, j) = 0) →
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (r, j) = 0) → False := by
    intro u0 v0 A0 B0 hev0 r hku hkv
    obtain ⟨P, Pinv, hPP, hPu_lt, hPu4⟩ := exists_outer_basis_of_ker_le_row u0 r hku
    obtain ⟨Q, Qinv, hQQ, hQv_lt, hQv4⟩ := exists_outer_basis_of_ker_le_row v0 r hkv
    let u4 : Fin 16 → ℂ := fun m => ∑ k : Fin 5, P 4 k * u0 k m
    let v4 : Fin 16 → ℂ := fun m => ∑ k : Fin 5, Q 4 k * v0 k m
    let φ2 : (Fin 4 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun M => ![∑ p : Fin 4 × Fin 4, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * M p,
                            ∑ p : Fin 4 × Fin 4, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * M p]
        map_add' := fun x y => by funext i; fin_cases i <;> simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by funext i; fin_cases i <;> simp [Finset.mul_sum, mul_left_comm] }
    have hdim14 : 14 ≤ Module.finrank ℂ (LinearMap.ker φ2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ2
      have h16 : Module.finrank ℂ (Fin 4 × Fin 4 → ℂ) = 16 := by simp
      have h2 : Module.finrank ℂ (LinearMap.range φ2) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ2); simpa using this
      omega
    have hvan14 : ∀ M ∈ LinearMap.ker φ2, permN M = 0 := by
      intro M hM
      let Mt : ℂ → (Fin 4 × Fin 4 → ℂ) := fun t p => if p.1 = r then t * M p else M p
      have hperm_t : ∀ t : ℂ, permN (Mt t) = t * permN M := fun t => by
        unfold permN
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        simp only [Mt, ↓reduceIte, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      let w0 : Fin 5 → ℂ := fun i => if hi : i.val < 4 then M (r, ⟨i.val, hi⟩) else 0
      let M2_0 : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
        ∑ p : Fin 4 × Fin 4, if p.1 = r then 0 else A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * M p
      let M2_1 : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
        ∑ p : Fin 4 × Fin 4, if p.1 = r then A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * M p else 0
      let M3_0 : Matrix (Fin 5) (Fin 5) ℂ := fun j k =>
        ∑ p : Fin 4 × Fin 4, if p.1 = r then 0 else B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p
      let M3_1 : Matrix (Fin 5) (Fin 5) ℂ := fun j k =>
        ∑ p : Fin 4 × Fin 4, if p.1 = r then B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p else 0
      let c0 : ℂ := w0 ⬝ᵥ ((Pinvᵀ * M2_0) *ᵥ ((M3_0 * Qinv) *ᵥ w0))
      let c1 : ℂ := w0 ⬝ᵥ ((Pinvᵀ * M2_0) *ᵥ ((M3_1 * Qinv) *ᵥ w0)) +
                    w0 ⬝ᵥ ((Pinvᵀ * M2_1) *ᵥ ((M3_0 * Qinv) *ᵥ w0))
      let c2 : ℂ := w0 ⬝ᵥ ((Pinvᵀ * M2_1) *ᵥ ((M3_1 * Qinv) *ᵥ w0))
      have hpoly : ∀ t : ℂ, t * permN M = t ^ 2 * (c0 + t * c1 + t ^ 2 * c2) := by
        intro t
        rw [← hperm_t t, ← hev0 (Mt t)]
        let uVec : Fin 5 → ℂ := fun i => ∑ p : Fin 4 × Fin 4, u0 i ⟨4 * p.1.val + p.2.val, by omega⟩ * Mt t p
        let vVec : Fin 5 → ℂ := fun k => ∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * Mt t p
        let M2 : Matrix (Fin 5) (Fin 5) ℂ := fun i j => ∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * Mt t p
        let M3 : Matrix (Fin 5) (Fin 5) ℂ := fun j k => ∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * Mt t p
        have hM2_split : M2 = M2_0 + t • M2_1 := by
          apply Matrix.ext; intro i j
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [M2, M2_0, M2_1]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = r <;> simp [Mt, h] <;> ring
        have hM3_split : M3 = M3_0 + t • M3_1 := by
          apply Matrix.ext; intro j k
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [M3, M3_0, M3_1]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = r <;> simp [Mt, h] <;> ring
        have hpres := outer_basis_change_preserves_abp uVec vVec M2 M3 P Pinv Q Qinv hPP hQQ
        have hu_t : P *ᵥ uVec = t • w0 := by
          funext i
          have h1 : (P *ᵥ uVec) i = ∑ p : Fin 4 × Fin 4, (∑ k : Fin 5, P i k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * Mt t p := by
            simp only [Matrix.mulVec, dotProduct, uVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          rw [h1]
          by_cases hi : i.val < 4
          · simp only [w0, Pi.smul_apply, smul_eq_mul, hi, ↓reduceDIte]
            have hPu_i : ∀ m : Fin 16, (∑ k : Fin 5, P i k * u0 k m) =
                if m = ⟨4 * r.val + i.val, by omega⟩ then 1 else 0 := hPu_lt ⟨i.val, hi⟩
            rw [Finset.sum_eq_single (r, ⟨i.val, hi⟩)]
            · rw [hPu_i]; simp [Mt]
            · intro p _ hp
              rw [hPu_i]
              have hne : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin 16) ≠ ⟨4 * r.val + i.val, by omega⟩ := by
                intro h; apply hp
                have hval := congrArg Fin.val h; dsimp at hval
                have hp1 : p.1 = r := Fin.ext (by omega)
                have hp2 : p.2 = ⟨i.val, hi⟩ := Fin.ext (by dsimp; omega)
                exact Prod.ext hp1 hp2
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hi4 : i = 4 := Fin.ext (by omega)
            subst hi4
            simp only [w0, Pi.smul_apply, smul_eq_mul, hi, ↓reduceDIte, mul_zero]
            have hu4_0 : (∑ p : Fin 4 × Fin 4, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0 := by
              simpa [φ2] using congrFun hM 0
            rw [← hu4_0]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpr : p.1 = r
            · subst hpr; simp [u4, hPu4 p.2]
            · simp [u4, Mt, hpr]
        have hv_t : Q *ᵥ vVec = t • w0 := by
          funext k
          have h1 : (Q *ᵥ vVec) k = ∑ p : Fin 4 × Fin 4, (∑ l : Fin 5, Q k l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * Mt t p := by
            simp only [Matrix.mulVec, dotProduct, vVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          rw [h1]
          by_cases hk : k.val < 4
          · simp only [w0, Pi.smul_apply, smul_eq_mul, hk, ↓reduceDIte]
            have hQv_k : ∀ m : Fin 16, (∑ l : Fin 5, Q k l * v0 l m) =
                if m = ⟨4 * r.val + k.val, by omega⟩ then 1 else 0 := hQv_lt ⟨k.val, hk⟩
            rw [Finset.sum_eq_single (r, ⟨k.val, hk⟩)]
            · rw [hQv_k]; simp [Mt]
            · intro p _ hp
              rw [hQv_k]
              have hne : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin 16) ≠ ⟨4 * r.val + k.val, by omega⟩ := by
                intro h; apply hp
                have hval := congrArg Fin.val h; dsimp at hval
                have hp1 : p.1 = r := Fin.ext (by omega)
                have hp2 : p.2 = ⟨k.val, hk⟩ := Fin.ext (by dsimp; omega)
                exact Prod.ext hp1 hp2
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hk4 : k = 4 := Fin.ext (by omega)
            subst hk4
            simp only [w0, Pi.smul_apply, smul_eq_mul, hk, ↓reduceDIte, mul_zero]
            have hv4_0 : (∑ p : Fin 4 × Fin 4, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0 := by
              simpa [φ2] using congrFun hM 1
            rw [← hv4_0]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpr : p.1 = r
            · subst hpr; simp [v4, hQv4 p.2]
            · simp [v4, Mt, hpr]
        have hsum_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, uVec i * M2 i j * M3 j k * vVec k) =
            uVec ⬝ᵥ (M2 *ᵥ (M3 *ᵥ vVec)) := by
          simp only [dotProduct, Matrix.mulVec]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_eq, ← hpres, hu_t, hv_t, hM2_split, hM3_split]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                   Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
                   dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, c0, c1, c2]
        ring
      have h1 := hpoly 1; have hm1 := hpoly (-1); have h2' := hpoly 2; have hm2 := hpoly (-2)
      linear_combination (8 * (h1 - hm1) - (h2' - hm2)) / 12
    have hle12 := perm4_vanishing_finrank_le_12 (LinearMap.ker φ2) hvan14
    omega
  have hno_row_col : ∀ (u0 v0 : Fin 5 → (Fin 16 → ℂ)) (A0 B0 : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ)),
      (∀ M : Fin 4 × Fin 4 → ℂ,
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          (∑ p : Fin 4 × Fin 4, u0 i ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) *
          (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p)) = permN M) →
      ∀ (r c : Fin 4),
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (r, j) = 0) →
      (∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ i : Fin 4, M (i, c) = 0) → False := by
    intro u0 v0 A0 B0 hev0 r c hku hkv
    obtain ⟨P, Pinv, hPP, hPu_lt, hPu4⟩ := exists_outer_basis_of_ker_le_row u0 r hku
    let tr16 : Equiv.Perm (Fin 16) :=
      (pairEquiv 4).symm.trans ((Equiv.prodComm (Fin 4) (Fin 4)).trans (pairEquiv 4))
    let v0t : Fin 5 → (Fin 16 → ℂ) := fun k m => v0 k (tr16 m)
    obtain ⟨Q, Qinv, hQQ, hQv_lt, hQv4⟩ := exists_outer_basis_of_ker_le_row v0t c (fun M hM i => by
      have hMt : ∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * M (p.2, p.1)) = 0 := by
        intro k
        rw [← hM k]
        refine (Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4)) _).symm.trans ?_
        refine Finset.sum_congr rfl fun p _ => by
          have htr : tr16 (pairEquiv 4 (p.1, p.2)) = pairEquiv 4 (p.2, p.1) := by simp [tr16, Prod.swap]
          change v0 k (pairEquiv 4 (p.2, p.1)) * M (p.1, p.2) = v0 k (tr16 (pairEquiv 4 (p.1, p.2))) * M (p.1, p.2)
          rw [htr]
      exact hkv (fun p => M (p.2, p.1)) hMt i)
    let u4 : Fin 16 → ℂ := fun m => ∑ k : Fin 5, P 4 k * u0 k m
    let v4 : Fin 16 → ℂ := fun m => ∑ k : Fin 5, Q 4 k * v0 k m
    -- Permute `r ↔ 3` and `c ↔ 3` to embed `Fin 3 × Fin 3 → ℂ` into the top-left `3 × 3` block:
    let πr : Equiv.Perm (Fin 4) := Equiv.swap r 3
    let ρc : Equiv.Perm (Fin 4) := Equiv.swap c 3
    let emb (t : ℂ) (N : Fin 3 × Fin 3 → ℂ) : Fin 4 × Fin 4 → ℂ := fun p =>
      let i := πr p.1; let j := ρc p.2
      if hi : i.val < 3 then
        if hj : j.val < 3 then N (⟨i.val, hi⟩, ⟨j.val, hj⟩) else 0
      else if j = 3 then t else 0
    have hperm_emb : ∀ (t : ℂ) (N : Fin 3 × Fin 3 → ℂ), permN (emb t N) = t * permN N := by
      intro t N
      rw [← perm4_perm_rows_cols πr ρc (emb t N)]
      let M3 : Fin 4 × Fin 4 → ℂ := fun p => emb t N (πr p.1, ρc p.2)
      have hM3_eq : ∀ p : Fin 4 × Fin 4, M3 p =
          if hi : p.1.val < 3 then
            if hj : p.2.val < 3 then N (⟨p.1.val, hi⟩, ⟨p.2.val, hj⟩) else 0
          else if p.2 = 3 then t else 0 := fun p => by
        simp [M3, emb, πr, ρc]
      change permN M3 = t * permN N
      unfold permN
      rw [Finset.mul_sum]
      let to4 : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) := fun τ =>
        Equiv.ofBijective (fun i : Fin 4 => if hi : i.val < 3 then (τ ⟨i.val, hi⟩).castSucc else 3)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
            by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
            · simp only [ha, hb, ↓reduceDIte] at hab
              have := τ.injective (Fin.castSucc_injective 3 hab)
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd (congrArg Fin.val hab) (by have := (τ ⟨a.val, ha⟩).isLt; dsimp; omega)
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact absurd (congrArg Fin.val hab) (by have := (τ ⟨b.val, hb⟩).isLt; dsimp; omega)
            · exact Fin.ext (by omega), rfl⟩)
      have hto4_3 : ∀ τ : Equiv.Perm (Fin 3), to4 τ 3 = 3 := fun τ => by simp [to4]
      have hto4_lt : ∀ (τ : Equiv.Perm (Fin 3)) (i : Fin 3), to4 τ i.castSucc = (τ i).castSucc := fun τ i => by
        simp [to4, i.isLt]
      have hsub : (Finset.univ.image to4 : Finset (Equiv.Perm (Fin 4))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun τ₁ _ τ₂ _ h => by
          ext i; have := congrArg (fun f : Equiv.Perm (Fin 4) => f i.castSucc) h
          rw [hto4_lt, hto4_lt] at this; exact congrArg Fin.val (Fin.castSucc_injective 3 this))]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fin.prod_univ_four, Fin.prod_univ_three]
        have h0 : to4 τ 0 = (τ 0).castSucc := hto4_lt τ 0
        have h1 : to4 τ 1 = (τ 1).castSucc := hto4_lt τ 1
        have h2 : to4 τ 2 = (τ 2).castSucc := hto4_lt τ 2
        rw [hM3_eq, hM3_eq, hM3_eq, hM3_eq, hto4_3, h0, h1, h2]
        simp only [Fin.val_castSucc, show (0 : Fin 4).val < 3 by decide, show (1 : Fin 4).val < 3 by decide,
          show (2 : Fin 4).val < 3 by decide, show ¬((3 : Fin 4).val < 3) by decide,
          (τ 0).isLt, (τ 1).isLt, (τ 2).isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
        change N (0, τ 0) * N (1, τ 1) * N (2, τ 2) * t = t * (N (0, τ 0) * N (1, τ 1) * N (2, τ 2))
        ring
      · intro σ _ hσ
        by_cases h3 : σ 3 = 3
        · exfalso; apply hσ; rw [Finset.mem_image]
          have hlt3 : ∀ i : Fin 3, (σ i.castSucc).val < 3 := fun i => by
            have hne : σ i.castSucc ≠ 3 := by rw [← h3]; exact σ.injective.ne (Fin.castSucc_ne_last i)
            have : (σ i.castSucc).val < 4 := (σ i.castSucc).isLt
            have : (σ i.castSucc).val ≠ 3 := fun hv => hne (Fin.ext hv)
            omega
          let τ : Equiv.Perm (Fin 3) :=
            Equiv.ofBijective (fun i : Fin 3 => ⟨(σ i.castSucc).val, hlt3 i⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
                have : σ a.castSucc = σ b.castSucc := Fin.ext (by simpa using congrArg Fin.val hab)
                exact Fin.castSucc_injective 3 (σ.injective this), rfl⟩)
          refine ⟨τ, Finset.mem_univ _, ?_⟩
          ext x
          by_cases hx : x.val < 3
          · have hx' : x = (⟨x.val, hx⟩ : Fin 3).castSucc := rfl
            rw [hx', hto4_lt]; rfl
          · have hx3 : x = 3 := Fin.ext (by omega)
            rw [hx3, hto4_3, h3]
        · exact Finset.prod_eq_zero (Finset.mem_univ 3) (by rw [hM3_eq]; simp [h3])
    let φ2_3 : (Fin 3 × Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun N => ![∑ p : Fin 4 × Fin 4, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p,
                            ∑ p : Fin 4 × Fin 4, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p]
        map_add' := fun x y => by
          funext i; fin_cases i
          · change (∑ p, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 (x + y) p) =
                (∑ p, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 x p) +
                (∑ p, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 y p)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by dsimp only [emb]; split_ifs <;> simp [mul_add]
          · change (∑ p, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 (x + y) p) =
                (∑ p, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 x p) +
                (∑ p, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 y p)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => by dsimp only [emb]; split_ifs <;> simp [mul_add]
        map_smul' := fun s x => by
          funext i; fin_cases i
          · change (∑ p, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 (s • x) p) =
                s * ∑ p, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 x p
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by dsimp only [emb]; split_ifs <;> simp [mul_left_comm]
          · change (∑ p, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 (s • x) p) =
                s * ∑ p, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 x p
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by dsimp only [emb]; split_ifs <;> simp [mul_left_comm] }
    have hdim7 : 7 ≤ Module.finrank ℂ (LinearMap.ker φ2_3) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ2_3
      have h9 : Module.finrank ℂ (Fin 3 × Fin 3 → ℂ) = 9 := by simp
      have h2 : Module.finrank ℂ (LinearMap.range φ2_3) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ2_3); simpa using this
      omega
    have hvan7 : ∀ N ∈ LinearMap.ker φ2_3, permN N = 0 := by
      intro N hN
      let wu : Fin 5 → ℂ := Pi.single ⟨c.val, by omega⟩ 1
      let wv : Fin 5 → ℂ := Pi.single ⟨r.val, by omega⟩ 1
      let M2_0 : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
        ∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p
      let M2_1 : Matrix (Fin 5) (Fin 5) ℂ := fun i j => A0 i j ⟨4 * r.val + c.val, by omega⟩
      let M3_0 : Matrix (Fin 5) (Fin 5) ℂ := fun j k =>
        ∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p
      let M3_1 : Matrix (Fin 5) (Fin 5) ℂ := fun j k => B0 j k ⟨4 * r.val + c.val, by omega⟩
      let c0 : ℂ := wu ⬝ᵥ ((Pinvᵀ * M2_0) *ᵥ ((M3_0 * Qinv) *ᵥ wv))
      let c1 : ℂ := wu ⬝ᵥ ((Pinvᵀ * M2_0) *ᵥ ((M3_1 * Qinv) *ᵥ wv)) +
                    wu ⬝ᵥ ((Pinvᵀ * M2_1) *ᵥ ((M3_0 * Qinv) *ᵥ wv))
      let c2 : ℂ := wu ⬝ᵥ ((Pinvᵀ * M2_1) *ᵥ ((M3_1 * Qinv) *ᵥ wv))
      have hemb_split : ∀ (t : ℂ) (p : Fin 4 × Fin 4),
          emb t N p = emb 0 N p + if p = (r, c) then t else 0 := fun t p => by
        by_cases hrc : p = (r, c)
        · subst hrc; simp [emb, πr, ρc]
        · have hne : ¬ (πr p.1 = 3 ∧ ρc p.2 = 3) := by
            rintro ⟨h1, h2⟩; apply hrc
            exact Prod.ext (by have := congrArg πr h1; simpa [πr] using this)
                           (by have := congrArg ρc h2; simpa [ρc] using this)
          simp only [hrc, ↓reduceIte, add_zero, emb]
          by_cases h1 : (πr p.1).val < 3
          · simp [h1]
          · have h1' : πr p.1 = 3 := Fin.ext (by omega)
            have h2' : ρc p.2 ≠ 3 := fun h => hne ⟨h1', h⟩
            simp [h1, h2']
      have hpoly : ∀ t : ℂ, t * permN N = t ^ 2 * (c0 + t * c1 + t ^ 2 * c2) := by
        intro t
        rw [← hperm_emb t N, ← hev0 (emb t N)]
        let uVec : Fin 5 → ℂ := fun i => ∑ p : Fin 4 × Fin 4, u0 i ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p
        let vVec : Fin 5 → ℂ := fun k => ∑ p : Fin 4 × Fin 4, v0 k ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p
        let M2 : Matrix (Fin 5) (Fin 5) ℂ := fun i j => ∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p
        let M3 : Matrix (Fin 5) (Fin 5) ℂ := fun j k => ∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p
        have hM2_split : M2 = M2_0 + t • M2_1 := by
          apply Matrix.ext; intro i j
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [M2, M2_0, M2_1]
          have hcongr : (∑ p : Fin 4 × Fin 4, A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p) =
              ∑ p : Fin 4 × Fin 4, (A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p +
                if p = (r, c) then A0 i j ⟨4 * p.1.val + p.2.val, by omega⟩ * t else 0) :=
            Finset.sum_congr rfl fun p _ => by rw [hemb_split t p, mul_add, mul_ite, mul_zero]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [mul_comm]
        have hM3_split : M3 = M3_0 + t • M3_1 := by
          apply Matrix.ext; intro j k
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          dsimp only [M3, M3_0, M3_1]
          have hcongr : (∑ p : Fin 4 × Fin 4, B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * emb t N p) =
              ∑ p : Fin 4 × Fin 4, (B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p +
                if p = (r, c) then B0 j k ⟨4 * p.1.val + p.2.val, by omega⟩ * t else 0) :=
            Finset.sum_congr rfl fun p _ => by rw [hemb_split t p, mul_add, mul_ite, mul_zero]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [mul_comm]
        have hpres := outer_basis_change_preserves_abp uVec vVec M2 M3 P Pinv Q Qinv hPP hQQ
        have hu_t : P *ᵥ uVec = t • wu := by
          funext i
          have h1 : (P *ᵥ uVec) i = ∑ p : Fin 4 × Fin 4, (∑ k : Fin 5, P i k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * emb t N p := by
            simp only [Matrix.mulVec, dotProduct, uVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          rw [h1]
          by_cases hi : i.val < 4
          · have hPu_i : ∀ m : Fin 16, (∑ k : Fin 5, P i k * u0 k m) =
                if m = ⟨4 * r.val + i.val, by omega⟩ then 1 else 0 := hPu_lt ⟨i.val, hi⟩
            rw [Finset.sum_eq_single (r, ⟨i.val, hi⟩)]
            · rw [hPu_i]; simp only [↓reduceIte, one_mul, wu, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              by_cases hic : i.val = c.val
              · have hi_eq : i = ⟨c.val, by omega⟩ := Fin.ext hic
                have hc_eq : (⟨i.val, hi⟩ : Fin 4) = c := Fin.ext hic
                simp [hi_eq, hc_eq, emb, πr, ρc]
              · have hi_ne : i ≠ ⟨c.val, by omega⟩ := fun h => hic (congrArg Fin.val h)
                have hc_ne : (⟨i.val, hi⟩ : Fin 4) ≠ c := fun h => hic (congrArg Fin.val h)
                have hρ_ne : ρc ⟨i.val, hi⟩ ≠ 3 := fun h => hc_ne (by have := congrArg ρc h; simpa [ρc] using this)
                simp [hi_ne, emb, πr, hρ_ne]
            · intro p _ hp
              rw [hPu_i]
              have hne : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin 16) ≠ ⟨4 * r.val + i.val, by omega⟩ := by
                intro h; apply hp
                have hval := congrArg Fin.val h; dsimp at hval
                have hp1 : p.1 = r := Fin.ext (by omega)
                have hp2 : p.2 = ⟨i.val, hi⟩ := Fin.ext (by dsimp; omega)
                exact Prod.ext hp1 hp2
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hi4 : i = 4 := Fin.ext (by omega)
            subst hi4
            have hne : (4 : Fin 5) ≠ ⟨c.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [wu, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne, ↓reduceIte, mul_zero]
            have hu4_0 : (∑ p : Fin 4 × Fin 4, u4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p) = 0 := by
              simpa [φ2_3] using congrFun hN 0
            have hcongr : (∑ p : Fin 4 × Fin 4, (∑ k : Fin 5, P 4 k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * emb t N p) =
                ∑ p : Fin 4 × Fin 4, ((∑ k : Fin 5, P 4 k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * emb 0 N p +
                  if p = (r, c) then (∑ k : Fin 5, P 4 k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * t else 0) :=
              Finset.sum_congr rfl fun p _ => by rw [hemb_split t p, mul_add, mul_ite, mul_zero]
            rw [hcongr, Finset.sum_add_distrib, show (∑ p : Fin 4 × Fin 4, (∑ k : Fin 5, P 4 k * u0 k ⟨4 * p.1.val + p.2.val, by omega⟩) * emb 0 N p) = 0 from hu4_0, zero_add, Finset.sum_ite_eq']
            simp [hPu4 c]
        have hv_t : Q *ᵥ vVec = t • wv := by
          funext k
          have h1 : (Q *ᵥ vVec) k = ∑ p : Fin 4 × Fin 4, (∑ l : Fin 5, Q k l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * emb t N p := by
            simp only [Matrix.mulVec, dotProduct, vVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          rw [h1]
          by_cases hk : k.val < 4
          · have hQv_k : ∀ p : Fin 4 × Fin 4, (∑ l : Fin 5, Q k l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) =
                if p = (⟨k.val, hk⟩, c) then 1 else 0 := fun p => by
              have htr : (⟨4 * p.1.val + p.2.val, by omega⟩ : Fin 16) = tr16 (pairEquiv 4 (p.2, p.1)) := by
                change pairEquiv 4 (p.1, p.2) = tr16 (pairEquiv 4 (p.2, p.1)); simp [tr16]
              rw [htr]
              have h := hQv_lt ⟨k.val, hk⟩ (pairEquiv 4 (p.2, p.1))
              change (∑ l : Fin 5, Q k l * v0 l (tr16 (pairEquiv 4 (p.2, p.1)))) =
                if pairEquiv 4 (p.2, p.1) = pairEquiv 4 (c, ⟨k.val, hk⟩) then 1 else 0 at h
              rw [h]; simp only [(pairEquiv 4).injective.eq_iff]
              by_cases hp : p = (⟨k.val, hk⟩, c)
              · subst hp; simp
              · have hp' : (p.2, p.1) ≠ (c, ⟨k.val, hk⟩) := fun h' => hp (by cases p; simp at h'; exact Prod.ext h'.2 h'.1)
                simp [hp, hp']
            rw [Finset.sum_eq_single (⟨k.val, hk⟩, c)]
            · rw [hQv_k]; simp only [↓reduceIte, one_mul, wv, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              by_cases hkr : k.val = r.val
              · have hk_eq : k = ⟨r.val, by omega⟩ := Fin.ext hkr
                have hr_eq : (⟨k.val, hk⟩ : Fin 4) = r := Fin.ext hkr
                simp [hk_eq, hr_eq, emb, πr, ρc]
              · have hk_ne : k ≠ ⟨r.val, by omega⟩ := fun h => hkr (congrArg Fin.val h)
                have hr_ne : (⟨k.val, hk⟩ : Fin 4) ≠ r := fun h => hkr (congrArg Fin.val h)
                have hπ_lt : (πr ⟨k.val, hk⟩).val < 3 := by
                  have hne : πr ⟨k.val, hk⟩ ≠ 3 := fun h => hr_ne (by have := congrArg πr h; simpa [πr] using this)
                  have : (πr ⟨k.val, hk⟩).val < 4 := (πr ⟨k.val, hk⟩).isLt
                  have : (πr ⟨k.val, hk⟩).val ≠ 3 := fun hv => hne (Fin.ext hv)
                  omega
                simp [hk_ne, emb, ρc, hπ_lt]
            · intro p _ hp; rw [hQv_k]; simp [hp]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hk4 : k = 4 := Fin.ext (by omega)
            subst hk4
            have hne : (4 : Fin 5) ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [wv, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hne, ↓reduceIte, mul_zero]
            have hv4_0 : (∑ p : Fin 4 × Fin 4, v4 ⟨4 * p.1.val + p.2.val, by omega⟩ * emb 0 N p) = 0 := by
              simpa [φ2_3] using congrFun hN 1
            have hcongr : (∑ p : Fin 4 × Fin 4, (∑ l : Fin 5, Q 4 l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * emb t N p) =
                ∑ p : Fin 4 × Fin 4, ((∑ l : Fin 5, Q 4 l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * emb 0 N p +
                  if p = (r, c) then (∑ l : Fin 5, Q 4 l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * t else 0) :=
              Finset.sum_congr rfl fun p _ => by rw [hemb_split t p, mul_add, mul_ite, mul_zero]
            rw [hcongr, Finset.sum_add_distrib, show (∑ p : Fin 4 × Fin 4, (∑ l : Fin 5, Q 4 l * v0 l ⟨4 * p.1.val + p.2.val, by omega⟩) * emb 0 N p) = 0 from hv4_0, zero_add, Finset.sum_ite_eq']
            have hrc_0 : (∑ l : Fin 5, Q 4 l * v0 l ⟨4 * r.val + c.val, by omega⟩) = 0 := by
              have htr : (⟨4 * r.val + c.val, by omega⟩ : Fin 16) = tr16 ⟨4 * c.val + r.val, by omega⟩ := by
                change pairEquiv 4 (r, c) = tr16 (pairEquiv 4 (c, r)); simp [tr16]
              rw [htr]; exact hQv4 r
            simp [hrc_0]
        have hsum_eq : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, uVec i * M2 i j * M3 j k * vVec k) =
            uVec ⬝ᵥ (M2 *ᵥ (M3 *ᵥ vVec)) := by
          simp only [dotProduct, Matrix.mulVec]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_eq, ← hpres, hu_t, hv_t, hM2_split, hM3_split]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                   Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
                   dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, c0, c1, c2]
        ring
      have h1 := hpoly 1; have hm1 := hpoly (-1); have h2' := hpoly 2; have hm2 := hpoly (-2)
      linear_combination (8 * (h1 - hm1) - (h2' - hm2)) / 12
    have hle6 := perm3_vanishing_finrank_le_6 (LinearMap.ker φ2_3) hvan7
    omega
  -- Dispatch the 4 cases of `(hu_rc, hv_rc)`:
  rcases hu_rc with ⟨ru, hru⟩ | ⟨cu, hcu⟩
  · have hru' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ j : Fin 4, M (ru, j) = 0 := fun M hM => hru M (funext hM)
    rcases hv_rc with ⟨rv, hrv⟩ | ⟨cv, hcv⟩
    · have hrv' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ j : Fin 4, M (rv, j) = 0 := fun M hM => hrv M (funext hM)
      by_cases hruv : ru = rv
      · subst hruv; exact absurd (hno_same_row u v A B heval_abp ru hru' hrv') id
      · exact htwo_rows u v A B habp ru rv hruv hru' hrv'
    · have hcv' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ i : Fin 4, M (i, cv) = 0 := fun M hM => hcv M (funext hM)
      exact absurd (hno_row_col u v A B heval_abp ru cv hru' hcv') id
  · have hcu' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
        ∀ i : Fin 4, M (i, cu) = 0 := fun M hM => hcu M (funext hM)
    rcases hv_rc with ⟨rv, hrv⟩ | ⟨cv, hcv⟩
    · have hrv' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ j : Fin 4, M (rv, j) = 0 := fun M hM => hrv M (funext hM)
      exact absurd (hno_row_col v u B.transpose A.transpose (fun M => by
        rw [← heval_abp M]
        have hswap3 : ∀ f : Fin 5 → Fin 5 → Fin 5 → ℂ,
            (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, f i j k) =
            ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5, f i j k := fun f => by
          calc (∑ i, ∑ j, ∑ k, f i j k)
              = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, f i j k := Finset.sum_comm
            _ = ∑ k, ∑ j, ∑ i, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap3]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by dsimp only [Matrix.transpose_apply]; ring)
        rv cu hrv' hcu') id
    · have hcv' : ∀ M : Fin 4 × Fin 4 → ℂ, (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ i : Fin 4, M (i, cv) = 0 := fun M hM => hcv M (funext hM)
      let tr16 : Equiv.Perm (Fin 16) :=
        (pairEquiv 4).symm.trans ((Equiv.prodComm (Fin 4) (Fin 4)).trans (pairEquiv 4))
      let ut : Fin 5 → (Fin 16 → ℂ) := fun i m => u i (tr16 m)
      let vt : Fin 5 → (Fin 16 → ℂ) := fun k m => v k (tr16 m)
      let At : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ) := fun i j m => A i j (tr16 m)
      let Bt : Matrix (Fin 5) (Fin 5) (Fin 16 → ℂ) := fun j k m => B j k (tr16 m)
      let renT : P16 ℂ →+* P16 ℂ := MvPolynomial.eval₂Hom MvPolynomial.C (fun m => MvPolynomial.X (tr16 m))
      have habp_t : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          (∑ m : Fin 16, MvPolynomial.C (ut i m) * MvPolynomial.X m) *
          (∑ m : Fin 16, MvPolynomial.C (At i j m) * MvPolynomial.X m) *
          (∑ m : Fin 16, MvPolynomial.C (Bt j k m) * MvPolynomial.X m) *
          (∑ m : Fin 16, MvPolynomial.C (vt k m) * MvPolynomial.X m) : P16 ℂ) = permN (varMat16 ℂ) := by
        have h1 := congrArg renT habp
        have hperm_t : renT (permN (varMat16 ℂ)) = permN (varMat16 ℂ) := by
          simp only [permN, varMat16, renT, map_sum, map_prod, MvPolynomial.eval₂Hom_X']
          have hstep : ∀ σ : Equiv.Perm (Fin 4),
              (∏ i : Fin 4, (MvPolynomial.X (tr16 ⟨4 * i.val + (σ i).val, by omega⟩) : P16 ℂ)) =
              ∏ i : Fin 4, varMat16 ℂ (σ i, i) := fun σ =>
            Finset.prod_congr rfl fun i _ => by
              change MvPolynomial.X (tr16 (pairEquiv 4 (i, σ i))) = MvPolynomial.X (pairEquiv 4 (σ i, i))
              simp [tr16]
          simp_rw [hstep]
          exact perm4_transpose (varMat16 ℂ)
        rw [hperm_t] at h1
        rw [← h1]
        have hren_lin : ∀ c : Fin 16 → ℂ,
            (∑ m : Fin 16, MvPolynomial.C (c (tr16 m)) * MvPolynomial.X m : P16 ℂ) =
            renT (∑ m : Fin 16, MvPolynomial.C (c m) * MvPolynomial.X m) := fun c => by
          simp only [renT, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
          have hinv : ∀ m : Fin 16, tr16 (tr16 m) = m := fun m => by
            change (pairEquiv 4) (Equiv.prodComm _ _ ((pairEquiv 4).symm (pairEquiv 4 (Equiv.prodComm _ _ ((pairEquiv 4).symm m))))) = m
            simp
          refine (Finset.sum_congr rfl fun m _ => congrArg (MvPolynomial.C (c (tr16 m)) * MvPolynomial.X ·) (hinv m).symm).trans ?_
          exact Equiv.sum_comp tr16 (fun m => MvPolynomial.C (c m) * MvPolynomial.X (tr16 m))
        simp only [ut, vt, At, Bt, hren_lin, map_sum, map_mul]
      have hku_t : ∀ M : Fin 4 × Fin 4 → ℂ,
          (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, ut k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ j : Fin 4, M (cu, j) = 0 := fun M hM j => by
        have hMt : ∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, u k ⟨4 * p.1.val + p.2.val, by omega⟩ * M (p.2, p.1)) = 0 := by
          intro k; rw [← hM k]
          refine (Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4)) _).symm.trans ?_
          refine Finset.sum_congr rfl fun p _ => by
            have htr : tr16 (pairEquiv 4 (p.1, p.2)) = pairEquiv 4 (p.2, p.1) := by simp [tr16, Prod.swap]
            change u k (pairEquiv 4 (p.2, p.1)) * M (p.1, p.2) = u k (tr16 (pairEquiv 4 (p.1, p.2))) * M (p.1, p.2)
            rw [htr]
        exact hcu' (fun p => M (p.2, p.1)) hMt j
      have hkv_t : ∀ M : Fin 4 × Fin 4 → ℂ,
          (∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, vt k ⟨4 * p.1.val + p.2.val, by omega⟩ * M p) = 0) →
          ∀ j : Fin 4, M (cv, j) = 0 := fun M hM j => by
        have hMt : ∀ k : Fin 5, (∑ p : Fin 4 × Fin 4, v k ⟨4 * p.1.val + p.2.val, by omega⟩ * M (p.2, p.1)) = 0 := by
          intro k; rw [← hM k]
          refine (Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4)) _).symm.trans ?_
          refine Finset.sum_congr rfl fun p _ => by
            have htr : tr16 (pairEquiv 4 (p.1, p.2)) = pairEquiv 4 (p.2, p.1) := by simp [tr16, Prod.swap]
            change v k (pairEquiv 4 (p.2, p.1)) * M (p.1, p.2) = v k (tr16 (pairEquiv 4 (p.1, p.2))) * M (p.1, p.2)
            rw [htr]
        exact hcv' (fun p => M (p.2, p.1)) hMt j
      by_cases hcuv : cu = cv
      · subst hcuv
        exact absurd (hno_same_row ut vt At Bt (fun M => by
          have h := heval_abp (fun p => M (p.2, p.1))
          rw [perm4_transpose] at h; rw [← h]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hlin : ∀ c : Fin 16 → ℂ,
              (∑ p : Fin 4 × Fin 4, c (tr16 ⟨4 * p.1.val + p.2.val, by omega⟩) * M p) =
              ∑ p : Fin 4 × Fin 4, c ⟨4 * p.1.val + p.2.val, by omega⟩ * M (p.2, p.1) := fun c => by
            refine (Finset.sum_congr rfl fun p _ => by
              have htr : tr16 (pairEquiv 4 (p.1, p.2)) = pairEquiv 4 (p.2, p.1) := by simp [tr16, Prod.swap]
              change c (tr16 (pairEquiv 4 (p.1, p.2))) * M (p.1, p.2) = c (pairEquiv 4 (p.2, p.1)) * M (p.1, p.2)
              rw [htr]).trans ?_
            exact Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4))
              (fun p : Fin 4 × Fin 4 => c ⟨4 * p.1.val + p.2.val, by omega⟩ * M (p.2, p.1))
          exact congrArg₂ (· * ·)
            (congrArg₂ (· * ·)
              (congrArg₂ (· * ·) (hlin (u i)) (hlin (A i j)))
              (hlin (B j k)))
            (hlin (v k))) cu hku_t hkv_t) id
      · exact htwo_rows ut vt At Bt habp_t cu cv hcuv hku_t hkv_t
end

end Perm4.OuterNorm
