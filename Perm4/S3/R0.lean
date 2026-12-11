import Perm4.S3.QIrred

namespace GapB.R0

noncomputable section

variable {K : Type*} [CommRing K] {n : ℕ}

def pairing (v w : Fin n → K) : K :=
  ∑ i : Fin n, v i * w i

lemma pairing_zero_left (v : Fin n → K) : pairing (0 : Fin n → K) v = 0 := by
  simp [pairing]

lemma pairing_zero_right (v : Fin n → K) : pairing v (0 : Fin n → K) = 0 := by
  simp [pairing]

/-- R0's homogeneous-part choice. The polynomial argument supplies the six split
    hypotheses: each homogeneous part remains in its corresponding kernel, and
    the constant, linear, and quadratic parts of the orthogonality equation vanish. -/
theorem homogeneous_kernel_choice
    (rightKernel leftKernel : (Fin n → K) → Prop)
    (v₀ v₁ w₀ w₁ : Fin n → K)
    (hv₀ : rightKernel v₀) (hv₁ : rightKernel v₁)
    (hw₀ : leftKernel w₀) (hw₁ : leftKernel w₁)
    (hv : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hw : w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hnotBothConstant : v₁ ≠ 0 ∨ w₁ ≠ 0)
    (hlinear : pairing v₀ w₁ + pairing v₁ w₀ = 0)
    (hquadratic : pairing v₁ w₁ = 0) :
    ∃ v w : Fin n → K,
      rightKernel v ∧ leftKernel w ∧ v ≠ 0 ∧ w ≠ 0 ∧ pairing v w = 0 ∧
      ((v = v₁ ∧ w = w₁ ∧ v₁ ≠ 0 ∧ w₁ ≠ 0) ∨
       (v = v₁ ∧ w = w₀ ∧ v₁ ≠ 0 ∧ w₁ = 0) ∨
       (v = v₀ ∧ w = w₁ ∧ v₁ = 0 ∧ w₁ ≠ 0)) := by
  classical
  by_cases hv₁0 : v₁ = 0
  · by_cases hw₁0 : w₁ = 0
    · rcases hnotBothConstant with hv₁ne | hw₁ne
      · exact (hv₁ne hv₁0).elim
      · exact (hw₁ne hw₁0).elim
    · have hv₀0 : v₀ ≠ 0 := by
        rcases hv with hv₀ne | hv₁ne
        · exact hv₀ne
        · exact (hv₁ne hv₁0).elim
      have hpair : pairing v₀ w₁ = 0 := by
        simpa [hv₁0, pairing] using hlinear
      refine ⟨v₀, w₁, hv₀, hw₁, hv₀0, hw₁0, hpair, ?_⟩
      exact Or.inr (Or.inr ⟨rfl, rfl, hv₁0, hw₁0⟩)
  · by_cases hw₁0 : w₁ = 0
    · have hw₀0 : w₀ ≠ 0 := by
        rcases hw with hw₀ne | hw₁ne
        · exact hw₀ne
        · exact (hw₁ne hw₁0).elim
      have hpair : pairing v₁ w₀ = 0 := by
        simpa [hw₁0, pairing] using hlinear
      refine ⟨v₁, w₀, hv₁, hw₀, hv₁0, hw₀0, hpair, ?_⟩
      exact Or.inr (Or.inl ⟨rfl, rfl, hv₁0, hw₁0⟩)
    · exact ⟨v₁, w₁, hv₁, hw₁, hv₁0, hw₁0, hquadratic,
        Or.inl ⟨rfl, rfl, hv₁0, hw₁0⟩⟩

end

end GapB.R0

namespace AffinePolynomial

noncomputable section

open MvPolynomial GapB.QIrred

variable {K : Type*} [CommRing K] {n : ℕ}

abbrev PolyVec (K : Type*) [CommRing K] (n : ℕ) := Fin n → P6 K
abbrev ScalarVec (K : Type*) (n : ℕ) := Fin n → K

noncomputable def constVec (v : ScalarVec K n) : PolyVec K n := fun i => C (v i)
noncomputable def dotPoly (v w : PolyVec K n) : P6 K := ∑ i : Fin n, v i * w i

noncomputable def crossConstLinear (v : ScalarVec K n) (w : PolyVec K n) : P6 K :=
  dotPoly (constVec v) w

noncomputable def crossLinearConst (v : PolyVec K n) (w : ScalarVec K n) : P6 K :=
  dotPoly v (constVec w)

noncomputable def pairLinear (v w : PolyVec K n) : P6 K := dotPoly v w

noncomputable def affinePair (v₀ v₁ w₀ w₁ : PolyVec K n) : P6 K :=
  dotPoly (fun i => v₀ i + v₁ i) (fun i => w₀ i + w₁ i)

lemma dotPoly_add_left (v w z : PolyVec K n) :
    dotPoly (fun i => v i + w i) z = dotPoly v z + dotPoly w z := by
  classical
  simp [dotPoly, Finset.sum_add_distrib, add_mul]

lemma dotPoly_add_right (v w z : PolyVec K n) :
    dotPoly v (fun i => w i + z i) = dotPoly v w + dotPoly v z := by
  classical
  simp [dotPoly, Finset.sum_add_distrib, mul_add]

lemma affinePair_decomp (v₀ v₁ w₀ w₁ : PolyVec K n) :
    affinePair v₀ v₁ w₀ w₁ = dotPoly v₀ w₀ + dotPoly v₀ w₁ +
      dotPoly v₁ w₀ + dotPoly v₁ w₁ := by
  rw [affinePair, dotPoly_add_left, dotPoly_add_right, dotPoly_add_right]
  abel

lemma pairComponents_zero
    (v₀ w₀ : ScalarVec K n) (v₁ w₁ : PolyVec K n)
    (hv₁ : ∀ i, (v₁ i).IsHomogeneous 1)
    (hw₁ : ∀ i, (w₁ i).IsHomogeneous 1)
    (hpair : affinePair (constVec v₀) v₁ (constVec w₀) w₁ = 0) :
    crossConstLinear v₀ w₁ + crossLinearConst v₁ w₀ = 0 ∧
    pairLinear v₁ w₁ = 0 := by
  classical
  have hzero : (dotPoly (constVec v₀) (constVec w₀)).IsHomogeneous 0 := by
    apply IsHomogeneous.sum
    intro i hi
    exact (MvPolynomial.isHomogeneous_C (Fin 6) (R := K) (v₀ i)).mul
      (MvPolynomial.isHomogeneous_C (Fin 6) (R := K) (w₀ i))
  have hlin₁ : (dotPoly (constVec v₀) w₁).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i hi
    exact (MvPolynomial.isHomogeneous_C (Fin 6) (R := K) (v₀ i)).mul (hw₁ i)
  have hlin₂ : (dotPoly v₁ (constVec w₀)).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i hi
    exact (hv₁ i).mul (MvPolynomial.isHomogeneous_C (Fin 6) (R := K) (w₀ i))
  have hquad : (dotPoly v₁ w₁).IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro i hi
    exact (hv₁ i).mul (hw₁ i)
  have hdecomp := affinePair_decomp (constVec v₀) v₁ (constVec w₀) w₁
  have project {d k : ℕ} {f : P6 K} (hf : f.IsHomogeneous k) (hdk : d ≠ k) :
      MvPolynomial.homogeneousComponent d f = 0 := by
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hf)]
    simp [hdk]
  have hc1 : MvPolynomial.homogeneousComponent 1 (dotPoly (constVec v₀) (constVec w₀)) = 0 :=
    project hzero (by decide)
  have hl11 : MvPolynomial.homogeneousComponent 1 (dotPoly (constVec v₀) w₁) =
      dotPoly (constVec v₀) w₁ := by
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hlin₁)]
    simp
  have hl21 : MvPolynomial.homogeneousComponent 1 (dotPoly v₁ (constVec w₀)) =
      dotPoly v₁ (constVec w₀) := by
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hlin₂)]
    simp
  have hq1 : MvPolynomial.homogeneousComponent 1 (dotPoly v₁ w₁) = 0 :=
    project hquad (by decide)
  have hc2 : MvPolynomial.homogeneousComponent 2 (dotPoly (constVec v₀) (constVec w₀)) = 0 :=
    project hzero (by decide)
  have hl12 : MvPolynomial.homogeneousComponent 2 (dotPoly (constVec v₀) w₁) = 0 :=
    project hlin₁ (by decide)
  have hl22 : MvPolynomial.homogeneousComponent 2 (dotPoly v₁ (constVec w₀)) = 0 :=
    project hlin₂ (by decide)
  have hq2 : MvPolynomial.homogeneousComponent 2 (dotPoly v₁ w₁) = dotPoly v₁ w₁ := by
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hquad)]
    simp
  have h1 := congrArg (MvPolynomial.homogeneousComponent 1) hpair
  have h2 := congrArg (MvPolynomial.homogeneousComponent 2) hpair
  rw [hdecomp] at h1 h2
  simp only [map_add, hc1, hl11, hl21, hq1] at h1
  simp only [map_add, hc2, hl12, hl22, hq2] at h2
  exact ⟨by simpa [crossConstLinear, crossLinearConst] using h1,
    by simpa [pairLinear] using h2⟩

end

end AffinePolynomial


namespace AffinePolynomial

open MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K] {m n : ℕ}

noncomputable def matVec (A : Matrix (Fin m) (Fin n) (P6 K)) (v : PolyVec K n) :
    Fin m → P6 K := fun i => ∑ j : Fin n, A i j * v j

lemma matVec_affine_decomp (A : Matrix (Fin m) (Fin n) (P6 K))
    (v₀ : ScalarVec K n) (v₁ : PolyVec K n) (i : Fin m) :
    matVec A (fun j => C (v₀ j) + v₁ j) i =
      matVec A (constVec v₀) i + matVec A v₁ i := by
  simp [matVec, constVec, Finset.sum_add_distrib, mul_add]

lemma matrix_action_split
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (v₀ : ScalarVec K n) (v₁ : PolyVec K n)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hv₁ : ∀ j, (v₁ j).IsHomogeneous 1)
    (hAv : ∀ i, matVec A (fun j => C (v₀ j) + v₁ j) i = 0) :
    (∀ i, matVec A (constVec v₀) i = 0) ∧ (∀ i, matVec A v₁ i = 0) := by
  classical
  have hleft : ∀ i, (matVec A (constVec v₀) i).IsHomogeneous 1 := by
    intro i
    apply IsHomogeneous.sum
    intro j hj
    exact (hA i j).mul (MvPolynomial.isHomogeneous_C (Fin 6) (R := K) (v₀ j))
  have hright : ∀ i, (matVec A v₁ i).IsHomogeneous 2 := by
    intro i
    apply IsHomogeneous.sum
    intro j hj
    exact (hA i j).mul (hv₁ j)
  constructor
  · intro i
    have hsum := matVec_affine_decomp A v₀ v₁ i
    have heq : matVec A (constVec v₀) i + matVec A v₁ i = 0 := by
      rw [← hsum]
      exact hAv i
    have hcomp := congrArg (MvPolynomial.homogeneousComponent 1) heq
    rw [map_add] at hcomp
    have hleftSelf : MvPolynomial.homogeneousComponent 1 (matVec A (constVec v₀) i) =
        matVec A (constVec v₀) i := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hleft i))]
      simp
    have hrightZero : MvPolynomial.homogeneousComponent 1 (matVec A v₁ i) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hright i))]
      simp
    simpa [hleftSelf, hrightZero] using hcomp
  · intro i
    have hsum := matVec_affine_decomp A v₀ v₁ i
    have heq : matVec A (constVec v₀) i + matVec A v₁ i = 0 := by
      rw [← hsum]
      exact hAv i
    have hcomp := congrArg (MvPolynomial.homogeneousComponent 2) heq
    rw [map_add] at hcomp
    have hleftZero : MvPolynomial.homogeneousComponent 2 (matVec A (constVec v₀) i) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hleft i))]
      simp
    have hrightSelf : MvPolynomial.homogeneousComponent 2 (matVec A v₁ i) =
        matVec A v₁ i := by
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hright i))]
      simp
    simpa [hleftZero, hrightSelf] using hcomp

lemma matrix_pairing_split
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (v₀ : ScalarVec K n) (v₁ : PolyVec K n)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hv₁ : ∀ j, (v₁ j).IsHomogeneous 1)
    (hAv : ∀ i, matVec A (fun j => C (v₀ j) + v₁ j) i = 0) :
    (∀ i, matVec A (constVec v₀) i = 0) ∧ (∀ i, matVec A v₁ i = 0) :=
  matrix_action_split A v₀ v₁ hA hv₁ hAv

end

end AffinePolynomial

namespace AffinePolynomial

open GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K] {n : ℕ}

theorem R0_from_affine_pair
    (rightKernel leftKernel : PolyVec K n → Prop)
    (v₀ w₀ : ScalarVec K n) (v₁ w₁ : PolyVec K n)
    (hv₁ : ∀ i, (v₁ i).IsHomogeneous 1)
    (hw₁ : ∀ i, (w₁ i).IsHomogeneous 1)
    (hR₀ : rightKernel (constVec v₀)) (hR₁ : rightKernel v₁)
    (hL₀ : leftKernel (constVec w₀)) (hL₁ : leftKernel w₁)
    (hv : constVec v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hw : constVec w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hnotBothConstant : v₁ ≠ 0 ∨ w₁ ≠ 0)
    (hpair : affinePair (constVec v₀) v₁ (constVec w₀) w₁ = 0) :
    ∃ v w : PolyVec K n,
      rightKernel v ∧ leftKernel w ∧ v ≠ 0 ∧ w ≠ 0 ∧ pairLinear v w = 0 ∧
      ((v = v₁ ∧ w = w₁ ∧ v₁ ≠ 0 ∧ w₁ ≠ 0) ∨
       (v = v₁ ∧ w = constVec w₀ ∧ v₁ ≠ 0 ∧ w₁ = 0) ∨
       (v = constVec v₀ ∧ w = w₁ ∧ v₁ = 0 ∧ w₁ ≠ 0)) := by
  classical
  obtain ⟨hlinear, hquadratic⟩ :=
    pairComponents_zero v₀ w₀ v₁ w₁ hv₁ hw₁ hpair
  by_cases hv₁0 : v₁ = 0
  · by_cases hw₁0 : w₁ = 0
    · rcases hnotBothConstant with hv₁ne | hw₁ne
      · exact (hv₁ne hv₁0).elim
      · exact (hw₁ne hw₁0).elim
    · have hv₀0 : constVec v₀ ≠ 0 := by
        rcases hv with hv₀ne | hv₁ne
        · exact hv₀ne
        · exact (hv₁ne hv₁0).elim
      have hcross : crossConstLinear v₀ w₁ = 0 := by
        simpa [crossLinearConst, dotPoly, hv₁0] using hlinear
      refine ⟨constVec v₀, w₁, hR₀, hL₁, hv₀0, hw₁0, hcross, ?_⟩
      exact Or.inr (Or.inr ⟨rfl, rfl, hv₁0, hw₁0⟩)
  · by_cases hw₁0 : w₁ = 0
    · have hw₀0 : constVec w₀ ≠ 0 := by
        rcases hw with hw₀ne | hw₁ne
        · exact hw₀ne
        · exact (hw₁ne hw₁0).elim
      have hcross : crossLinearConst v₁ w₀ = 0 := by
        simpa [crossConstLinear, dotPoly, hw₁0] using hlinear
      refine ⟨v₁, constVec w₀, hR₁, hL₀, hv₁0, hw₀0, hcross, ?_⟩
      exact Or.inr (Or.inl ⟨rfl, rfl, hv₁0, hw₁0⟩)
    · exact ⟨v₁, w₁, hR₁, hL₁, hv₁0, hw₁0, hquadratic,
        Or.inl ⟨rfl, rfl, hv₁0, hw₁0⟩⟩

end

end AffinePolynomial

namespace AffinePolynomial

open MvPolynomial GapB.QIrred

noncomputable section
variable {K : Type*} [CommRing K] {m n : ℕ}

theorem R0_affine_matrix_normalization
    (A : Matrix (Fin m) (Fin n) (P6 K))
    (B : Matrix (Fin n) (Fin m) (P6 K))
    (v₀ w₀ : ScalarVec K n) (v₁ w₁ : PolyVec K n)
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hB : ∀ i j, (B i j).IsHomogeneous 1)
    (hv₁ : ∀ i, (v₁ i).IsHomogeneous 1)
    (hw₁ : ∀ i, (w₁ i).IsHomogeneous 1)
    (hAv : ∀ i, matVec A (fun j => C (v₀ j) + v₁ j) i = 0)
    (hwB : ∀ i, matVec (Matrix.transpose B) (fun j => C (w₀ j) + w₁ j) i = 0)
    (hv : constVec v₀ ≠ 0 ∨ v₁ ≠ 0)
    (hw : constVec w₀ ≠ 0 ∨ w₁ ≠ 0)
    (hnotBothConstant : v₁ ≠ 0 ∨ w₁ ≠ 0)
    (hpair : affinePair (constVec v₀) v₁ (constVec w₀) w₁ = 0) :
    ∃ v w : PolyVec K n,
      (∀ i, matVec A v i = 0) ∧
      (∀ i, matVec (Matrix.transpose B) w i = 0) ∧
      v ≠ 0 ∧ w ≠ 0 ∧ pairLinear v w = 0 ∧
      ((v = v₁ ∧ w = w₁ ∧ v₁ ≠ 0 ∧ w₁ ≠ 0) ∨
       (v = v₁ ∧ w = constVec w₀ ∧ v₁ ≠ 0 ∧ w₁ = 0) ∨
       (v = constVec v₀ ∧ w = w₁ ∧ v₁ = 0 ∧ w₁ ≠ 0)) := by
  have hRight := matrix_action_split A v₀ v₁ hA hv₁ hAv
  have hLeft := matrix_action_split (Matrix.transpose B) w₀ w₁ (by
    intro i j
    exact hB j i) hw₁ hwB
  let rightKernel : PolyVec K n → Prop := fun v => ∀ i, matVec A v i = 0
  let leftKernel : PolyVec K n → Prop := fun w => ∀ i, matVec (Matrix.transpose B) w i = 0
  have hchoose := R0_from_affine_pair rightKernel leftKernel v₀ w₀ v₁ w₁
    hv₁ hw₁ hRight.1 hRight.2 hLeft.1 hLeft.2 hv hw hnotBothConstant hpair
  rcases hchoose with ⟨v, w, hvK, hwK, hvne, hwne, horth, hcase⟩
  exact ⟨v, w, hvK, hwK, hvne, hwne, horth, hcase⟩

end

end AffinePolynomial
