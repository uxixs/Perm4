import Perm4.Bridge43
import Perm4.BridgeS
import Perm4.BridgeVk
import Perm4.NonOrthogonal
import Perm4.S2.Prop43_Theorem
import Perm4.S3.Prop45.Main

/-!
# The linearly independent branch of Theorem 5.2

For a width-5 normal form with `ℓ₀`, `μ₀` linearly independent we show `False`.
-/

namespace Perm4.BridgeIndep

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-! ### Linear forms -/

lemma eval_lin1 {f : MvPolynomial (Fin 8) K} (hf : f.IsHomogeneous 1)
    (p q : Fin 8 → K) (t : K) :
    eval (fun m => p m + t * q m) f = eval p f + t * eval q f :=
  Perm4.Bridge43.eval_homog1_add_smul f hf p q t

lemma eval_lin2 {f : MvPolynomial (Fin 8) K} (hf : f.IsHomogeneous 1)
    (p q q' : Fin 8 → K) (s t : K) :
    eval (fun m => p m + s * q m + t * q' m) f = eval p f + s * eval q f + t * eval q' f := by
  rw [eval_lin1 hf (fun m => p m + s * q m) q' t, eval_lin1 hf p q s]

lemma eval_zero_of_homog1 {f : MvPolynomial (Fin 8) K} (hf : f.IsHomogeneous 1) :
    eval 0 f = 0 := by
  have h := eval_lin1 hf 0 0 1
  have h0 : (fun m : Fin 8 => (0 : Fin 8 → K) m + 1 * (0 : Fin 8 → K) m) = 0 := by
    funext m; simp
  rw [h0] at h
  linear_combination -h

/-- A degree-1 homogeneous polynomial in 8 variables is a `linForm8`. -/
lemma homog1_eq_linForm8 (p : MvPolynomial (Fin 8) K) (hp : p.IsHomogeneous 1) :
    p = Perm4.NonOrthogonal.linForm8 (fun m => p.coeff (Finsupp.single m 1)) := by
  unfold Perm4.NonOrthogonal.linForm8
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
        have hpair : ({m, k} : Finset (Fin 8)) ⊆ d.support := by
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

lemma eval_eq_sum_of_homog1 {p : MvPolynomial (Fin 8) K} (hp : p.IsHomogeneous 1)
    (v : Fin 8 → K) :
    eval v p = ∑ m : Fin 8, p.coeff (Finsupp.single m 1) * v m := by
  conv_lhs => rw [homog1_eq_linForm8 p hp]
  simp [Perm4.NonOrthogonal.linForm8]

/-- A one-variable argument: if `X` is linear and `X(p + t q) + t c = 0` for all `t ≠ 0`,
    then `X(p) = 0`. -/
lemma vanish_of_line (h2 : (2 : K) ≠ 0) {X : MvPolynomial (Fin 8) K} (hX : X.IsHomogeneous 1)
    (p q : Fin 8 → K) (c : K)
    (h : ∀ t : K, t ≠ 0 → eval (fun m => p m + t * q m) X + t * c = 0) : eval p X = 0 := by
  have h1 := h 1 one_ne_zero
  have h3 := h (-1) (neg_ne_zero.mpr one_ne_zero)
  rw [eval_lin1 hX] at h1 h3
  have h4 : (2 : K) * eval p X = 0 := by linear_combination h1 + h3
  exact (mul_eq_zero.mp h4).resolve_left h2

/-- Density on `W = {ℓ = μ = 0}`. -/
lemma density [Infinite K] {ℓ μ : MvPolynomial (Fin 8) K} (hℓ : ℓ.IsHomogeneous 1)
    (hμ : μ.IsHomogeneous 1) (F g : MvPolynomial (Fin 8) K)
    (hFg : ∀ p, eval p ℓ = 0 → eval p μ = 0 → eval p g ≠ 0 → eval p F = 0)
    (q : Fin 8 → K) (hqℓ : eval q ℓ = 0) (hqμ : eval q μ = 0) (hqg : eval q g ≠ 0) :
    ∀ p, eval p ℓ = 0 → eval p μ = 0 → eval p F = 0 := by
  intro p hpℓ hpμ
  set d : Fin 8 → K := fun m => q m - p m with hd
  have hdq : (fun m => q m + -1 * p m) = d := by funext m; simp only [hd]; ring
  have hdℓ : eval d ℓ = 0 := by
    have := eval_lin1 hℓ q p (-1); rw [hdq] at this; rw [this, hqℓ, hpℓ]; ring
  have hdμ : eval d μ = 0 := by
    have := eval_lin1 hμ q p (-1); rw [hdq] at this; rw [this, hqμ, hpμ]; ring
  let P : MvPolynomial (Fin 8) K → Polynomial K := fun f =>
    MvPolynomial.eval₂ Polynomial.C
      (fun m : Fin 8 => Polynomial.C (p m) + Polynomial.X * Polynomial.C (d m)) f
  have hP : ∀ f t, (P f).eval t = eval (fun m => p m + t * d m) f := by
    intro f t
    change Polynomial.evalRingHom t (P f) = _
    dsimp only [P]
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext c; simp
    rw [hcomp, MvPolynomial.eval₂_id]
    apply congrArg (fun f' => MvPolynomial.eval f' f)
    funext m
    simp
    ring
  have hline : ∀ t : K, eval (fun m => p m + t * d m) ℓ = 0 ∧
      eval (fun m => p m + t * d m) μ = 0 := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [eval_lin1 hℓ, hpℓ, hdℓ]; ring
    · rw [eval_lin1 hμ, hpμ, hdμ]; ring
  have hq1 : (fun m => p m + 1 * d m) = q := by funext m; simp only [hd]; ring
  have hPg : P g ≠ 0 := by
    intro h0
    have := hP g 1
    rw [h0, hq1, Polynomial.eval_zero] at this
    exact hqg this.symm
  have hprod : P F * P g = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul, Polynomial.eval_zero, hP, hP]
    by_cases hg : eval (fun m => p m + t * d m) g = 0
    · rw [hg, mul_zero]
    · rw [hFg _ (hline t).1 (hline t).2 hg, zero_mul]
  have hPF : P F = 0 := (mul_eq_zero.mp hprod).resolve_right hPg
  have h0 := hP F 0
  rw [hPF, Polynomial.eval_zero] at h0
  have hp0 : (fun m => p m + 0 * d m) = p := by funext m; ring
  rw [hp0] at h0
  exact h0.symm

/-- Two functions, each nonzero somewhere on `W`, are simultaneously nonzero somewhere on `W`. -/
lemma exists_common_nonzero [Infinite K] {ℓ μ : MvPolynomial (Fin 8) K}
    (hℓ : ℓ.IsHomogeneous 1) (hμ : μ.IsHomogeneous 1) (f g : MvPolynomial (Fin 8) K)
    (qf : Fin 8 → K) (hfℓ : eval qf ℓ = 0) (hfμ : eval qf μ = 0) (hf : eval qf f ≠ 0)
    (qg : Fin 8 → K) (hgℓ : eval qg ℓ = 0) (hgμ : eval qg μ = 0) (hg : eval qg g ≠ 0) :
    ∃ q, eval q ℓ = 0 ∧ eval q μ = 0 ∧ eval q f ≠ 0 ∧ eval q g ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have := density hℓ hμ f g (fun p hpℓ hpμ hpg => by
      by_contra hpf; exact hpg (hcon p hpℓ hpμ hpf)) qg hgℓ hgμ hg qf hfℓ hfμ
  exact hf this

/-- A linear form vanishing on `W` lies in `span(ℓ, μ)`. -/
lemma eq_span_of_vanish [Infinite K] {ℓ μ f : MvPolynomial (Fin 8) K}
    (hℓ : ℓ.IsHomogeneous 1) (hμ : μ.IsHomogeneous 1) (hf : f.IsHomogeneous 1)
    (q₁ q₂ : Fin 8 → K) (h1ℓ : eval q₁ ℓ = 1) (h1μ : eval q₁ μ = 0)
    (h2ℓ : eval q₂ ℓ = 0) (h2μ : eval q₂ μ = 1)
    (hvan : ∀ p, eval p ℓ = 0 → eval p μ = 0 → eval p f = 0) :
    f = C (eval q₁ f) * ℓ + C (eval q₂ f) * μ := by
  rw [← sub_eq_zero]
  set g := f - (C (eval q₁ f) * ℓ + C (eval q₂ f) * μ) with hgdef
  have hg : g.IsHomogeneous 1 := by
    refine hf.sub (MvPolynomial.IsHomogeneous.add ?_ ?_)
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 8) (eval q₁ f)).mul hℓ
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 8) (eval q₂ f)).mul hμ
  apply MvPolynomial.funext
  intro p
  rw [map_zero]
  have hp'ℓ : eval (fun m => p m + (-eval p ℓ) * q₁ m + (-eval p μ) * q₂ m) ℓ = 0 := by
    rw [eval_lin2 hℓ, h1ℓ, h2ℓ]; ring
  have hp'μ : eval (fun m => p m + (-eval p ℓ) * q₁ m + (-eval p μ) * q₂ m) μ = 0 := by
    rw [eval_lin2 hμ, h1μ, h2μ]; ring
  have hgp' : eval (fun m => p m + (-eval p ℓ) * q₁ m + (-eval p μ) * q₂ m) g = 0 := by
    simp only [hgdef, map_sub, map_add, map_mul, eval_C]
    rw [hvan _ hp'ℓ hp'μ, hp'ℓ, hp'μ]; ring
  have hg1 : eval q₁ g = 0 := by simp [hgdef, h1ℓ, h1μ]
  have hg2 : eval q₂ g = 0 := by simp [hgdef, h2ℓ, h2μ]
  have := eval_lin2 hg p q₁ q₂ (-eval p ℓ) (-eval p μ)
  rw [hgp', hg1, hg2] at this
  linear_combination -this

/-! ### Coordinate subspaces -/

open Perm4.BridgeS in
lemma renIdx_inv (σ : Equiv.Perm (Fin 4)) (s : Bool) (m : Fin 8) :
    renIdx σ.symm s (renIdx σ s m) = m := by
  apply Fin.ext
  unfold renIdx
  by_cases hm : m.val < 4 <;> cases s <;> simp [hm] <;> omega

open Perm4.BridgeS in
lemma embedS_surj (σ : Equiv.Perm (Fin 4)) (s : Bool) (q : Fin 8 → K)
    (h0 : q (renIdx σ.symm s 0) = 0) (h1 : q (renIdx σ.symm s 1) = 0) :
    ∃ u : Fin 6 → K, embedS σ s u = q := by
  refine ⟨![q (renIdx σ.symm s 7), q (renIdx σ.symm s 2), q (renIdx σ.symm s 3),
    q (renIdx σ.symm s 6), q (renIdx σ.symm s 4), q (renIdx σ.symm s 5)], ?_⟩
  funext m
  simp only [embedS, varMapS_eq]
  conv_rhs => rw [← renIdx_inv σ s m]
  generalize renIdx σ s m = n
  fin_cases n <;> simp [stdVarMapS, h0, h1]

/-- The `{x_i = x_j = 0}` / `{y_i = y_j = 0}` branch: degree `≤ 1` orthogonal kernel vectors
    on `W` contradict Proposition 4.5. -/
theorem false_of_coord [Infinite K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (s : Bool)
    (hin : ∀ u : Fin 6 → K, eval (Perm4.BridgeS.embedS σ s u) N.ℓ₀ = 0 ∧
      eval (Perm4.BridgeS.embedS σ s u) N.μ₀ = 0)
    (hsurj : ∀ q : Fin 8 → K, eval q N.ℓ₀ = 0 → eval q N.μ₀ = 0 →
      ∃ u, Perm4.BridgeS.embedS σ s u = q)
    (v w : Fin 5 → MvPolynomial (Fin 8) K)
    (hvdeg : ∀ r, (v r).IsHomogeneous 1 ∨ ∃ c, v r = C c)
    (hwdeg : ∀ r, (w r).IsHomogeneous 1 ∨ ∃ c, w r = C c)
    (hvne : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (v r) ≠ 0)
    (hwne : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (w r) ≠ 0)
    (hAv : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      N.A₀.map (eval p) *ᵥ (fun r => eval p (v r)) = 0)
    (hwB : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      (fun r => eval p (w r)) ᵥ* N.B₀.map (eval p) = 0)
    (hwv : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      (fun r => eval p (w r)) ⬝ᵥ (fun r => eval p (v r)) = 0) : False := by
  set e := Perm4S2.s2ToS3Equiv
  let ψ : MvPolynomial (Fin 8) K →+* MvPolynomial (Fin 6) K :=
    (rename e).toRingHom.comp (Perm4.BridgeS.phiS K σ s)
  have hψ : ∀ f, ψ f = rename e (Perm4.BridgeS.phiS K σ s f) := fun f => rfl
  have heval : ∀ (u : Fin 6 → K) f, eval u (ψ f) = eval (Perm4.BridgeS.embedS σ s (u ∘ e)) f := by
    intro u f
    rw [hψ, eval_rename, Perm4.BridgeS.eval_phiS]
  have hkill : ∀ f, (∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 → eval p f = 0) → ψ f = 0 :=
    fun f hf => MvPolynomial.funext fun u => by
      rw [heval, map_zero]; exact hf _ (hin _).1 (hin _).2
  have hne : ∀ f, (∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ eval q f ≠ 0) → ψ f ≠ 0 := by
    rintro f ⟨q, hqℓ, hqμ, hq⟩ h0
    obtain ⟨u, rfl⟩ := hsurj q hqℓ hqμ
    apply hq
    have h1 := heval (u ∘ e.symm) f
    have hu : (u ∘ e.symm) ∘ e = u := by funext k; simp
    rw [h0, map_zero, hu] at h1
    exact h1.symm
  have hhom : ∀ f : MvPolynomial (Fin 8) K, f.IsHomogeneous 1 → (ψ f).IsHomogeneous 1 := by
    intro f hf
    rw [hψ]
    exact (Perm4.BridgeS.phiS_isHomogeneous1 σ s hf).rename_isHomogeneous
  have hdeg : ∀ f : MvPolynomial (Fin 8) K, (f.IsHomogeneous 1 ∨ ∃ c, f = C c) →
      (ψ f).totalDegree ≤ 1 := by
    rintro f (hf | ⟨c, rfl⟩)
    · exact (hhom f hf).totalDegree_le
    · rw [hψ, Perm4.BridgeS.phiS_C, rename_C, totalDegree_C]; omega
  let A' : Matrix (Fin 4) (Fin 5) (MvPolynomial (Fin 6) K) := fun i r => ψ (N.A₀ (σ.symm i) r)
  let B' : Matrix (Fin 5) (Fin 4) (MvPolynomial (Fin 6) K) := fun r j => ψ (N.B₀ r (σ.symm j))
  let v' : Fin 5 → MvPolynomial (Fin 6) K := fun r => ψ (v r)
  let w' : Fin 5 → MvPolynomial (Fin 6) K := fun r => ψ (w r)
  refine Perm4.S3.Prop45.prop45 h2 A' B' (fun i r => hhom _ (hA0 _ _))
    (fun r j => hhom _ (hB0 _ _)) ?_ v' w' (fun r => hdeg _ (hvdeg r))
    (fun r => hdeg _ (hwdeg r)) ?_ ?_ ?_ ?_ ?_
  · have hT : ∀ i j, ψ ((N.A₀ * N.B₀) i j) = ψ (Perm4S2.TMat K i j) := by
      intro i j
      rw [← sub_eq_zero, ← map_sub]
      apply hkill
      intro p hpℓ hpμ
      have := congrFun (congrFun
        (Perm4.Bridge43.eval_A0_mul_B0_eq_TMat N h hℓ hμ p hpℓ hpμ) i) j
      rw [map_sub, sub_eq_zero]
      simpa [Matrix.mul_apply, map_sum, map_mul] using this
    have hTS : ∀ i j, ψ (Perm4S2.TMat K (σ.symm i) (σ.symm j)) =
        GapB.KerSpan.TMat (GapB.QIrred.X3 (K := K)) GapB.QIrred.X4
          GapB.QIrred.Y1 GapB.QIrred.Y2 GapB.QIrred.Y3 GapB.QIrred.Y4 i j := by
      intro i j
      have h1 := congrFun (congrFun (Perm4.BridgeS.TMat_submatrix_map_phiS (K := K) σ s) i) j
      have h2' := congrFun (congrFun (Perm4S2.TMat_S_map_s2ToS3 (K := K)) i) j
      simp only [Matrix.map_apply, Matrix.submatrix_apply] at h1 h2'
      rw [hψ, h1]
      exact h2'
    apply Matrix.ext
    intro i j
    rw [← hTS, ← hT, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    simp only [map_mul, A', B']
  · intro h0
    obtain ⟨q, hqℓ, hqμ, r, hr⟩ := hvne
    exact hne (v r) ⟨q, hqℓ, hqμ, hr⟩ (congrFun h0 r)
  · intro h0
    obtain ⟨q, hqℓ, hqμ, r, hr⟩ := hwne
    exact hne (w r) ⟨q, hqℓ, hqμ, hr⟩ (congrFun h0 r)
  · funext i
    have hi : (A' *ᵥ v') i = ψ ((N.A₀ *ᵥ v) (σ.symm i)) := by
      simp [A', v', Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hi, Pi.zero_apply]
    apply hkill
    intro p hpℓ hpμ
    have := congrFun (hAv p hpℓ hpμ) (σ.symm i)
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  · funext j
    have hj : (w' ᵥ* B') j = ψ ((w ᵥ* N.B₀) (σ.symm j)) := by
      simp [B', w', Matrix.vecMul, dotProduct, map_sum, map_mul]
    rw [hj, Pi.zero_apply]
    apply hkill
    intro p hpℓ hpμ
    have := congrFun (hwB p hpℓ hpμ) (σ.symm j)
    simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using this
  · have hd : w' ⬝ᵥ v' = ψ (w ⬝ᵥ v) := by
      simp [w', v', dotProduct, map_sum, map_mul]
    rw [hd]
    apply hkill
    intro p hpℓ hpμ
    have := hwv p hpℓ hpμ
    simpa [dotProduct, map_sum, map_mul] using this

/-- Orthogonal kernel data on `W` (degree `≤ 1`, nonzero) give `False`:
    first `F8 = 0` on `W` (Lemma 4.2 + density), then Proposition 4.3 and the three branches. -/
theorem false_of_kernel_data [Infinite K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1) (hμ1 : N.μ₀.IsHomogeneous 1)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (hli : ∀ a b : K, (∀ m : Fin 8, a * N.ℓ₀.coeff (Finsupp.single m 1) +
      b * N.μ₀.coeff (Finsupp.single m 1) = 0) → a = 0 ∧ b = 0)
    (v w : Fin 5 → MvPolynomial (Fin 8) K)
    (hvdeg : ∀ r, (v r).IsHomogeneous 1 ∨ ∃ c, v r = C c)
    (hwdeg : ∀ r, (w r).IsHomogeneous 1 ∨ ∃ c, w r = C c)
    (hvne : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (v r) ≠ 0)
    (hwne : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (w r) ≠ 0)
    (hAv : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      N.A₀.map (eval p) *ᵥ (fun r => eval p (v r)) = 0)
    (hwB : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      (fun r => eval p (w r)) ᵥ* N.B₀.map (eval p) = 0)
    (hwv : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
      (fun r => eval p (w r)) ⬝ᵥ (fun r => eval p (v r)) = 0) : False := by
  have hevℓ := eval_eq_sum_of_homog1 hℓ1
  have hevμ := eval_eq_sum_of_homog1 hμ1
  obtain ⟨qv, hqvℓ, hqvμ, rv, hrv⟩ := id hvne
  obtain ⟨qw, hqwℓ, hqwμ, rw', hrw⟩ := id hwne
  obtain ⟨q, hqℓ, hqμ, hq1, hq2⟩ := exists_common_nonzero hℓ1 hμ1 (v rv) (w rw')
    qv hqvℓ hqvμ hrv qw hqwℓ hqwμ hrw
  have hF8 : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 → eval p (Perm4S2.F8 K) = 0 := by
    refine density hℓ1 hμ1 _ (v rv * w rw') ?_ q hqℓ hqμ
      (by rw [map_mul]; exact mul_ne_zero hq1 hq2)
    intro p hpℓ hpμ hpg
    rw [map_mul] at hpg
    have hvp : (fun r => eval p (v r)) ≠ 0 := fun h0 =>
      (mul_ne_zero_iff.mp hpg).1 (congrFun h0 rv)
    have hwp : (fun r => eval p (w r)) ≠ 0 := fun h0 =>
      (mul_ne_zero_iff.mp hpg).2 (congrFun h0 rw')
    have hdetAB := Perm4.Bidegree.lemma42_orth_kernel_det_zero _ _ _ _ hvp hwp
      (hAv p hpℓ hpμ) (hwB p hpℓ hpμ) (hwv p hpℓ hpμ)
    rw [Perm4.Bridge43.eval_A0_mul_B0_eq_TMat N h hℓ hμ p hpℓ hpμ] at hdetAB
    have hmd := RingHom.map_det (MvPolynomial.eval p) (Perm4S2.TMat K)
    rw [Perm4S2.det_TMat_eq] at hmd
    have hdet_eq : ((Perm4S2.TMat K).map (MvPolynomial.eval p)).det =
        -4 * MvPolynomial.eval p (Perm4S2.F8 K) := by
      simpa [RingHom.mapMatrix_apply] using hmd.symm
    rw [hdet_eq] at hdetAB
    have h4 : (-4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      exact neg_ne_zero.mpr (by rw [this]; exact mul_ne_zero h2 h2)
    exact (mul_eq_zero.mp hdetAB).resolve_left h4
  have hvan : ∀ p : Fin 8 → K,
      (∑ m : Fin 8, N.ℓ₀.coeff (Finsupp.single m 1) * p m = 0) →
      (∑ m : Fin 8, N.μ₀.coeff (Finsupp.single m 1) * p m = 0) →
      MvPolynomial.eval p (Perm4S2.F8 K) = 0 := fun p h1 h2' =>
    hF8 p (by rw [hevℓ]; exact h1) (by rw [hevμ]; exact h2')
  rcases Perm4S2.prop43_six_dim_subspace_F8_zero h2 _ _ hli hvan with
    ⟨k, hk⟩ | ⟨i, j, hij, hS⟩ | ⟨i, j, hij, hS⟩
  · refine Perm4.BridgeVk.false_of_contains_Vk h2 N hA0 hB0 h hℓ hμ k (fun p hp => ?_)
    have := (hk p).mpr hp
    exact ⟨by rw [hevℓ]; exact this.1, by rw [hevμ]; exact this.2⟩
  · have hσi : (Perm4.BridgeS.permIJ i j hij).symm 0 = i := by
      rw [Equiv.symm_apply_eq]; exact (Perm4.BridgeS.permIJ_apply_i i j hij).symm
    have hσj : (Perm4.BridgeS.permIJ i j hij).symm 1 = j := by
      rw [Equiv.symm_apply_eq]; exact (Perm4.BridgeS.permIJ_apply_j i j hij).symm
    refine false_of_coord h2 N hA0 hB0 h hℓ hμ (Perm4.BridgeS.permIJ i j hij) false ?_ ?_
      v w hvdeg hwdeg hvne hwne hAv hwB hwv
    · intro u
      have := (hS _).mpr (Perm4.BridgeS.embedS_splitX_eq_zero i j hij u)
      exact ⟨by rw [hevℓ]; exact this.1, by rw [hevμ]; exact this.2⟩
    · intro q hqℓ hqμ
      have hsp := (hS q).mp ⟨by rw [← hevℓ]; exact hqℓ, by rw [← hevμ]; exact hqμ⟩
      apply embedS_surj
      · have h0 : Perm4.BridgeS.renIdx (Perm4.BridgeS.permIJ i j hij).symm false 0 =
            ⟨i.val, by omega⟩ := by
          apply Fin.ext; simp [Perm4.BridgeS.renIdx, hσi]
        rw [h0]; exact hsp.1
      · have h1 : Perm4.BridgeS.renIdx (Perm4.BridgeS.permIJ i j hij).symm false 1 =
            ⟨j.val, by omega⟩ := by
          apply Fin.ext; simp [Perm4.BridgeS.renIdx, hσj]
        rw [h1]; exact hsp.2
  · have hσi : (Perm4.BridgeS.permIJ i j hij).symm 0 = i := by
      rw [Equiv.symm_apply_eq]; exact (Perm4.BridgeS.permIJ_apply_i i j hij).symm
    have hσj : (Perm4.BridgeS.permIJ i j hij).symm 1 = j := by
      rw [Equiv.symm_apply_eq]; exact (Perm4.BridgeS.permIJ_apply_j i j hij).symm
    refine false_of_coord h2 N hA0 hB0 h hℓ hμ (Perm4.BridgeS.permIJ i j hij) true ?_ ?_
      v w hvdeg hwdeg hvne hwne hAv hwB hwv
    · intro u
      have := (hS _).mpr (Perm4.BridgeS.embedS_splitY_eq_zero i j hij u)
      exact ⟨by rw [hevℓ]; exact this.1, by rw [hevμ]; exact this.2⟩
    · intro q hqℓ hqμ
      have hsp := (hS q).mp ⟨by rw [← hevℓ]; exact hqℓ, by rw [← hevμ]; exact hqμ⟩
      apply embedS_surj
      · have h0 : Perm4.BridgeS.renIdx (Perm4.BridgeS.permIJ i j hij).symm true 0 =
            ⟨i.val + 4, by omega⟩ := by
          apply Fin.ext; simp [Perm4.BridgeS.renIdx, hσi]
        rw [h0]; exact hsp.1
      · have h1 : Perm4.BridgeS.renIdx (Perm4.BridgeS.permIJ i j hij).symm true 1 =
            ⟨j.val + 4, by omega⟩ := by
          apply Fin.ext; simp [Perm4.BridgeS.renIdx, hσj]
        rw [h1]; exact hsp.2

lemma homog_sum_mul_C {f : Fin 5 → MvPolynomial (Fin 8) K} (hf : ∀ r, (f r).IsHomogeneous 1)
    (c : Fin 5 → K) : (∑ r, f r * C (c r)).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => by
    simpa using (hf r).mul (MvPolynomial.isHomogeneous_C (Fin 8) (c r))

lemma homog_sum_C_mul {f : Fin 5 → MvPolynomial (Fin 8) K} (hf : ∀ r, (f r).IsHomogeneous 1)
    (c : Fin 5 → K) : (∑ r, C (c r) * f r).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 8) (c r)).mul (hf r)

/-- `t * X(p + t q) = 0` for every `t ≠ 0` forces `X(p) = 0`. -/
lemma line_kill (h2 : (2 : K) ≠ 0) {X : MvPolynomial (Fin 8) K} (hX : X.IsHomogeneous 1)
    (p q : Fin 8 → K)
    (hfac : ∀ t : K, t ≠ 0 → t * eval (fun m => p m + t * q m) X = 0) : eval p X = 0 :=
  vanish_of_line h2 hX p q 0 fun t ht => by
    rw [mul_zero, add_zero]; exact (mul_eq_zero.mp (hfac t ht)).resolve_left ht

/-- **The independent case**: `ℓ₀ ≠ 0`, `μ₀ ≠ 0` and `μ₀` is not a nonzero multiple of `ℓ₀`. -/
theorem false_of_indep [Infinite K] (h2 : (2 : K) ≠ 0)
    (N : Perm4.Bidegree.NormalForm5 K)
    (hℓ1 : N.ℓ₀.IsHomogeneous 1) (hμ1 : N.μ₀.IsHomogeneous 1)
    (hA0 : ∀ i r, (N.A₀ i r).IsHomogeneous 1)
    (hB0 : ∀ r j, (N.B₀ r j).IsHomogeneous 1)
    (ha0 : ∀ r, (N.a₀ r).IsHomogeneous 1) (hb0 : ∀ r, (N.b₀ r).IsHomogeneous 1)
    (h : N.abpPoly = Perm4.Bidegree.NormalForm5.targetPerm4 K)
    (hℓ : N.ℓ₀ ≠ 0) (hμ : N.μ₀ ≠ 0)
    (hind : ¬ ∃ lam : K, lam ≠ 0 ∧ N.μ₀ = C lam * N.ℓ₀) : False := by
  set cℓ : Fin 8 → K := fun m => N.ℓ₀.coeff (Finsupp.single m 1) with hcℓ
  set cμ : Fin 8 → K := fun m => N.μ₀.coeff (Finsupp.single m 1) with hcμ
  have hℓlin : N.ℓ₀ = Perm4.NonOrthogonal.linForm8 cℓ := homog1_eq_linForm8 _ hℓ1
  have hμlin : N.μ₀ = Perm4.NonOrthogonal.linForm8 cμ := homog1_eq_linForm8 _ hμ1
  -- linear independence of the coefficient vectors
  have hli : ∀ a b : K, (∀ m : Fin 8, a * cℓ m + b * cμ m = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    have hpoly : C a * N.ℓ₀ + C b * N.μ₀ = 0 := by
      rw [hℓlin, hμlin]
      simp only [Perm4.NonOrthogonal.linForm8, Finset.mul_sum, ← mul_assoc, ← C_mul,
        ← Finset.sum_add_distrib, ← add_mul, ← C_add, hab, C_0, zero_mul,
        Finset.sum_const_zero]
    by_cases hb : b = 0
    · subst hb
      simp only [C_0, zero_mul, add_zero, mul_eq_zero, C_eq_zero] at hpoly
      exact ⟨hpoly.resolve_right hℓ, rfl⟩
    · exfalso
      apply hind
      refine ⟨-a / b, ?_, ?_⟩
      · intro h0
        rw [div_eq_zero_iff, neg_eq_zero] at h0
        rcases h0 with ha | hb'
        · subst ha
          simp only [C_0, zero_mul, zero_add, mul_eq_zero, C_eq_zero] at hpoly
          exact hμ (hpoly.resolve_left hb)
        · exact hb hb'
      · have h1 : N.μ₀ = C b⁻¹ * (C b * N.μ₀) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb, C_1, one_mul]
        rw [h1, eq_neg_of_add_eq_zero_right hpoly, div_eq_mul_inv, C_mul, C_neg]
        ring
  obtain ⟨q₁, q₂, ⟨h1ℓ', h1μ'⟩, ⟨h2ℓ', h2μ'⟩⟩ :=
    Perm4.NonOrthogonal.exists_dual_points_of_linIndep cℓ cμ hli
  rw [← hℓlin] at h1ℓ' h2ℓ'
  rw [← hμlin] at h1μ' h2μ'
  have h1ℓ : eval q₁ N.ℓ₀ = 1 := h1ℓ'
  have h1μ : eval q₁ N.μ₀ = 0 := h1μ'
  have h2ℓ : eval q₂ N.ℓ₀ = 0 := h2ℓ'
  have h2μ : eval q₂ N.μ₀ = 1 := h2μ'
  have h0ℓ : eval 0 N.ℓ₀ = 0 := eval_zero_of_homog1 hℓ1
  have h0μ : eval 0 N.μ₀ = 0 := eval_zero_of_homog1 hμ1
  have hab0 := Perm4.Bridge43.dot_a0_b0_eq_zero N h hℓ hμ
  have hAb := fun p (hp : eval p N.ℓ₀ = 0) =>
    Perm4.Bridge43.eval_A0_mulVec_b0_eq_zero N h hℓ hμ p hp
  have haB := fun p (hp : eval p N.μ₀ = 0) =>
    Perm4.Bridge43.eval_a0_vecMul_B0_eq_zero N h hℓ hμ p hp
  have hdot : ∀ p, (fun r => eval p (N.a₀ r)) ⬝ᵥ (fun r => eval p (N.b₀ r)) = 0 := by
    intro p
    have := congrArg (eval p) hab0
    simpa [dotProduct, map_sum, map_mul] using this
  have kd := false_of_kernel_data h2 N hℓ1 hμ1 hA0 hB0 h hℓ hμ hli
  -- points on the lines `p + t q₁`, `p + t q₂`
  have hL1 : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 → ∀ t : K,
      eval (fun m => p m + t * q₁ m) N.ℓ₀ = t ∧ eval (fun m => p m + t * q₁ m) N.μ₀ = 0 := by
    intro p hpℓ hpμ t
    refine ⟨?_, ?_⟩
    · rw [eval_lin1 hℓ1, hpℓ, h1ℓ]; ring
    · rw [eval_lin1 hμ1, hpμ, h1μ]; ring
  have hL2 : ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 → ∀ t : K,
      eval (fun m => p m + t * q₂ m) N.ℓ₀ = 0 ∧ eval (fun m => p m + t * q₂ m) N.μ₀ = t := by
    intro p hpℓ hpμ t
    refine ⟨?_, ?_⟩
    · rw [eval_lin1 hℓ1, hpℓ, h2ℓ]; ring
    · rw [eval_lin1 hμ1, hpμ, h2μ]; ring
  -- constant vectors are nonzero somewhere on `W`
  have hCne : ∀ z : Fin 5 → K, z ≠ 0 →
      ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (C (z r)) ≠ 0 := by
    intro z hz
    obtain ⟨r, hr⟩ : ∃ r, z r ≠ 0 := by
      by_contra hc; push_neg at hc; exact hz (funext hc)
    exact ⟨0, h0ℓ, h0μ, r, by simpa using hr⟩
  have hCdeg : ∀ (z : Fin 5 → K) r,
      (C (z r) : MvPolynomial (Fin 8) K).IsHomogeneous 1 ∨
        ∃ c : K, (C (z r) : MvPolynomial (Fin 8) K) = C c :=
    fun z r => Or.inr ⟨z r, rfl⟩
  -- left constant kernel: if `a₀ = ℓ₀ z₁ + μ₀ z₂` then `z₁ B₀ = 0` on `W`
  have hleftC : ∀ z₁ z₂ : Fin 5 → K, (∀ r, N.a₀ r = C (z₁ r) * N.ℓ₀ + C (z₂ r) * N.μ₀) →
      ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
        (fun r => eval p (C (z₁ r))) ᵥ* N.B₀.map (eval p) = 0 := by
    intro z₁ z₂ hrep p hpℓ hpμ
    funext j
    have hX := homog_sum_C_mul (fun r => hB0 r j) z₁
    have hgoal : ((fun r => eval p (C (z₁ r))) ᵥ* N.B₀.map (eval p)) j =
        eval p (∑ r, C (z₁ r) * N.B₀ r j) := by
      simp [Matrix.vecMul, dotProduct, map_sum]
    rw [hgoal, Pi.zero_apply]
    refine line_kill h2 hX p q₁ fun t _ => ?_
    obtain ⟨hℓt, hμt⟩ := hL1 p hpℓ hpμ t
    have hat : ∀ r, eval (fun m => p m + t * q₁ m) (N.a₀ r) = t * z₁ r := by
      intro r; rw [hrep r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have := congrFun (haB _ hμt) j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hat, Pi.zero_apply,
      Fin.sum_univ_five] at this
    simp only [map_sum, map_mul, eval_C]
    simp only [Fin.sum_univ_five]
    linear_combination this
  -- right constant kernel: if `b₀ = ℓ₀ v₁ + μ₀ v₂` then `A₀ v₂ = 0` on `W`
  have hrightC : ∀ v₁ v₂ : Fin 5 → K, (∀ r, N.b₀ r = C (v₁ r) * N.ℓ₀ + C (v₂ r) * N.μ₀) →
      ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
        N.A₀.map (eval p) *ᵥ (fun r => eval p (C (v₂ r))) = 0 := by
    intro v₁ v₂ hrep p hpℓ hpμ
    funext i
    have hX := homog_sum_mul_C (fun r => hA0 i r) v₂
    have hgoal : (N.A₀.map (eval p) *ᵥ (fun r => eval p (C (v₂ r)))) i =
        eval p (∑ r, N.A₀ i r * C (v₂ r)) := by
      simp [Matrix.mulVec, dotProduct, map_sum]
    rw [hgoal, Pi.zero_apply]
    refine line_kill h2 hX p q₂ fun t _ => ?_
    obtain ⟨hℓt, hμt⟩ := hL2 p hpℓ hpμ t
    have hbt : ∀ r, eval (fun m => p m + t * q₂ m) (N.b₀ r) = t * v₂ r := by
      intro r; rw [hrep r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have := congrFun (hAb _ hℓt) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hbt, Pi.zero_apply,
      Fin.sum_univ_five] at this
    simp only [map_sum, map_mul, eval_C]
    simp only [Fin.sum_univ_five]
    linear_combination this
  -- `z₁ ⬝ b₀ = 0` on `W`
  have hdotL : ∀ z₁ z₂ : Fin 5 → K, (∀ r, N.a₀ r = C (z₁ r) * N.ℓ₀ + C (z₂ r) * N.μ₀) →
      ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
        (fun r => eval p (C (z₁ r))) ⬝ᵥ (fun r => eval p (N.b₀ r)) = 0 := by
    intro z₁ z₂ hrep p hpℓ hpμ
    have hX := homog_sum_C_mul hb0 z₁
    have hgoal : (fun r => eval p (C (z₁ r))) ⬝ᵥ (fun r => eval p (N.b₀ r)) =
        eval p (∑ r, C (z₁ r) * N.b₀ r) := by
      simp [dotProduct, map_sum]
    rw [hgoal]
    refine line_kill h2 hX p q₁ fun t _ => ?_
    obtain ⟨hℓt, hμt⟩ := hL1 p hpℓ hpμ t
    have hat : ∀ r, eval (fun m => p m + t * q₁ m) (N.a₀ r) = t * z₁ r := by
      intro r; rw [hrep r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have := hdot (fun m => p m + t * q₁ m)
    simp only [dotProduct, hat, Fin.sum_univ_five] at this
    simp only [map_sum, map_mul, eval_C]
    simp only [Fin.sum_univ_five]
    linear_combination this
  -- `a₀ ⬝ v₂ = 0` on `W`
  have hdotR : ∀ v₁ v₂ : Fin 5 → K, (∀ r, N.b₀ r = C (v₁ r) * N.ℓ₀ + C (v₂ r) * N.μ₀) →
      ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
        (fun r => eval p (N.a₀ r)) ⬝ᵥ (fun r => eval p (C (v₂ r))) = 0 := by
    intro v₁ v₂ hrep p hpℓ hpμ
    have hX := homog_sum_mul_C ha0 v₂
    have hgoal : (fun r => eval p (N.a₀ r)) ⬝ᵥ (fun r => eval p (C (v₂ r))) =
        eval p (∑ r, N.a₀ r * C (v₂ r)) := by
      simp [dotProduct, map_sum]
    rw [hgoal]
    refine line_kill h2 hX p q₂ fun t _ => ?_
    obtain ⟨hℓt, hμt⟩ := hL2 p hpℓ hpμ t
    have hbt : ∀ r, eval (fun m => p m + t * q₂ m) (N.b₀ r) = t * v₂ r := by
      intro r; rw [hrep r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have := hdot (fun m => p m + t * q₂ m)
    simp only [dotProduct, hbt, Fin.sum_univ_five] at this
    simp only [map_sum, map_mul, eval_C]
    simp only [Fin.sum_univ_five]
    linear_combination this
  -- the first-order identity `A₀ b₀ + ℓ₀ (Ã₁ b₀ + B̃₁ a₀) = 0`
  have hsum : ∀ i, (N.A₀ *ᵥ N.b₀) i +
      N.ℓ₀ * ((N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i +
              (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i) = 0 := by
    intro i
    have h10 := congrFun (N.bideg_10 h) i
    simp only [hab0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
               Pi.zero_apply] at h10
    have hfact : N.μ₀ * ((N.A₀ *ᵥ N.b₀) i +
        N.ℓ₀ * ((N.At1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.b₀) i +
                (N.Bt1.map (MvPolynomial.C : K → MvPolynomial (Fin 8) K) *ᵥ N.a₀) i)) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp hfact).resolve_left hμ
  -- both in span: `A₀ v₁ = 0` on `W`
  have hrightC1 : ∀ z₁ z₂ v₁ v₂ : Fin 5 → K,
      (∀ r, N.a₀ r = C (z₁ r) * N.ℓ₀ + C (z₂ r) * N.μ₀) →
      (∀ r, N.b₀ r = C (v₁ r) * N.ℓ₀ + C (v₂ r) * N.μ₀) →
      ∀ p, eval p N.ℓ₀ = 0 → eval p N.μ₀ = 0 →
        N.A₀.map (eval p) *ᵥ (fun r => eval p (C (v₁ r))) = 0 := by
    intro z₁ z₂ v₁ v₂ hrepa hrepb p hpℓ hpμ
    funext i
    have hX := homog_sum_mul_C (fun r => hA0 i r) v₁
    have hgoal : (N.A₀.map (eval p) *ᵥ (fun r => eval p (C (v₁ r)))) i =
        eval p (∑ r, N.A₀ i r * C (v₁ r)) := by
      simp [Matrix.mulVec, dotProduct, map_sum]
    rw [hgoal, Pi.zero_apply]
    refine vanish_of_line h2 hX p q₁
      ((∑ r, N.At1 i r * v₁ r) + ∑ r, N.Bt1 i r * z₁ r) fun t ht => ?_
    obtain ⟨hℓt, hμt⟩ := hL1 p hpℓ hpμ t
    have hat : ∀ r, eval (fun m => p m + t * q₁ m) (N.a₀ r) = t * z₁ r := by
      intro r; rw [hrepa r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have hbt : ∀ r, eval (fun m => p m + t * q₁ m) (N.b₀ r) = t * v₁ r := by
      intro r; rw [hrepb r]; simp only [map_add, map_mul, eval_C, hℓt, hμt]; ring
    have := congrArg (eval (fun m => p m + t * q₁ m)) (hsum i)
    simp only [map_add, map_mul, map_zero, Matrix.mulVec, dotProduct, map_sum,
      Matrix.map_apply, eval_C, hat, hbt, hℓt, Fin.sum_univ_five] at this
    have key : t * (eval (fun m => p m + t * q₁ m) (∑ r, N.A₀ i r * C (v₁ r)) +
        t * ((∑ r, N.At1 i r * v₁ r) + ∑ r, N.Bt1 i r * z₁ r)) = 0 := by
      simp only [map_sum, map_mul, eval_C]
      simp only [Fin.sum_univ_five]
      linear_combination this
    exact (mul_eq_zero.mp key).resolve_left ht
  -- the case split
  have hrepOf : ∀ f : Fin 5 → MvPolynomial (Fin 8) K, (∀ r, (f r).IsHomogeneous 1) →
      ¬ (∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (f r) ≠ 0) →
      ∀ r, f r = C (eval q₁ (f r)) * N.ℓ₀ + C (eval q₂ (f r)) * N.μ₀ := by
    intro f hf hW r
    exact eq_span_of_vanish hℓ1 hμ1 (hf r) q₁ q₂ h1ℓ h1μ h2ℓ h2μ fun p hpℓ hpμ => by
      by_contra hne; exact hW ⟨p, hpℓ, hpμ, r, hne⟩
  -- absorption shortcuts
  have habsA : ∀ z₁ z₂ : Fin 5 → K, (∀ r, N.a₀ r = C (z₁ r) * N.ℓ₀ + C (z₂ r) * N.μ₀) →
      z₁ = 0 → False := by
    intro z₁ z₂ hrep hz
    refine Perm4.Bridge32ToThmC.lemma41_absorption_a0_impossible h2 N hA0 hB0 hℓ1 hμ1 h hℓ hμ
      z₂ ?_
    funext r
    rw [hrep r, show z₁ r = 0 from congrFun hz r]
    simp only [Pi.smul_apply, smul_eq_mul, C_0, zero_mul, zero_add]
    ring
  have habsB : ∀ v₁ v₂ : Fin 5 → K, (∀ r, N.b₀ r = C (v₁ r) * N.ℓ₀ + C (v₂ r) * N.μ₀) →
      v₂ = 0 → False := by
    intro v₁ v₂ hrep hv
    refine Perm4.Bridge32ToThmC.lemma41_absorption_impossible h2 N hA0 hB0 hℓ1 hμ1 h hℓ hμ
      v₁ ?_
    funext r
    rw [hrep r, show v₂ r = 0 from congrFun hv r]
    simp only [Pi.smul_apply, smul_eq_mul, C_0, zero_mul, add_zero]
    ring
  by_cases hbW : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (N.b₀ r) ≠ 0
  · by_cases haW : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (N.a₀ r) ≠ 0
    · -- a₀|_W ≠ 0, b₀|_W ≠ 0
      exact kd N.b₀ N.a₀ (fun r => Or.inl (hb0 r)) (fun r => Or.inl (ha0 r)) hbW haW
        (fun p hpℓ _ => hAb p hpℓ) (fun p _ hpμ => haB p hpμ) (fun p _ _ => hdot p)
    · -- a₀ ∈ span(ℓ₀, μ₀), b₀|_W ≠ 0
      have hrepa := hrepOf N.a₀ ha0 haW
      by_cases hz₁ : (fun r => eval q₁ (N.a₀ r)) = 0
      · exact habsA _ _ hrepa hz₁
      · exact kd N.b₀ (fun r => C (eval q₁ (N.a₀ r))) (fun r => Or.inl (hb0 r))
          (hCdeg _) hbW (hCne _ hz₁) (fun p hpℓ _ => hAb p hpℓ)
          (hleftC _ _ hrepa) (hdotL _ _ hrepa)
  · have hrepb := hrepOf N.b₀ hb0 hbW
    by_cases hv₂ : (fun r => eval q₂ (N.b₀ r)) = 0
    · exact habsB _ _ hrepb hv₂
    by_cases haW : ∃ q, eval q N.ℓ₀ = 0 ∧ eval q N.μ₀ = 0 ∧ ∃ r, eval q (N.a₀ r) ≠ 0
    · -- b₀ ∈ span(ℓ₀, μ₀), a₀|_W ≠ 0
      exact kd (fun r => C (eval q₂ (N.b₀ r))) N.a₀ (hCdeg _) (fun r => Or.inl (ha0 r))
        (hCne _ hv₂) haW (hrightC _ _ hrepb) (fun p _ hpμ => haB p hpμ) (hdotR _ _ hrepb)
    · -- both in span(ℓ₀, μ₀)
      have hrepa := hrepOf N.a₀ ha0 haW
      by_cases hz₁ : (fun r => eval q₁ (N.a₀ r)) = 0
      · exact habsA _ _ hrepa hz₁
      set z₁ : Fin 5 → K := fun r => eval q₁ (N.a₀ r) with hz₁def
      set z₂ : Fin 5 → K := fun r => eval q₂ (N.a₀ r) with hz₂def
      set v₁ : Fin 5 → K := fun r => eval q₁ (N.b₀ r) with hv₁def
      set v₂ : Fin 5 → K := fun r => eval q₂ (N.b₀ r) with hv₂def
      by_cases hγ : z₁ ⬝ᵥ v₂ = 0
      · -- orthogonal constant kernels `v₂`, `z₁`
        exact kd (fun r => C (v₂ r)) (fun r => C (z₁ r)) (hCdeg _) (hCdeg _) (hCne _ hv₂)
          (hCne _ hz₁) (hrightC _ _ hrepb) (hleftC _ _ hrepa)
          (fun p _ _ => by simpa [dotProduct] using hγ)
      · -- non-orthogonal: use the constant kernel `v₁` instead (`z₁ ⬝ v₁ = 0`)
        have h11 : z₁ ⬝ᵥ v₁ = 0 := hdot q₁
        have h22 : z₂ ⬝ᵥ v₂ = 0 := hdot q₂
        have hQℓ : eval (fun m => q₁ m + 1 * q₂ m) N.ℓ₀ = 1 := by
          rw [eval_lin1 hℓ1, h1ℓ, h2ℓ]; ring
        have hQμ : eval (fun m => q₁ m + 1 * q₂ m) N.μ₀ = 1 := by
          rw [eval_lin1 hμ1, h1μ, h2μ]; ring
        have h12 := hdot (fun m => q₁ m + 1 * q₂ m)
        have haQ : ∀ r, eval (fun m => q₁ m + 1 * q₂ m) (N.a₀ r) = z₁ r + z₂ r := by
          intro r; rw [hrepa r]; simp only [map_add, map_mul, eval_C, hQℓ, hQμ]; ring
        have hbQ : ∀ r, eval (fun m => q₁ m + 1 * q₂ m) (N.b₀ r) = v₁ r + v₂ r := by
          intro r; rw [hrepb r]; simp only [map_add, map_mul, eval_C, hQℓ, hQμ]; ring
        simp only [dotProduct, haQ, hbQ, Fin.sum_univ_five] at h12
        have hv₁ : v₁ ≠ 0 := by
          intro h0
          apply hγ
          have h0' : ∀ r, v₁ r = 0 := fun r => congrFun h0 r
          simp only [dotProduct, Fin.sum_univ_five] at h11 h22 ⊢
          simp only [h0'] at h12
          linear_combination h12 - h22
        exact kd (fun r => C (v₁ r)) (fun r => C (z₁ r)) (hCdeg _) (hCdeg _) (hCne _ hv₁)
          (hCne _ hz₁) (hrightC1 _ _ _ _ hrepa hrepb) (hleftC _ _ hrepa)
          (fun p _ _ => by simpa [dotProduct] using h11)

end

end Perm4.BridgeIndep
