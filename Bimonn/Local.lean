/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.AlmostBinary
public import Bimonn.Bounds

/-!
# The local form of Theorem 4.1

Everything happens at one pixel, on the vector `a k` of the image values seen through the
kernel. There is no group structure: the index type `ι` is any type with decidable equality.
This is Lemma 4.1 of the manuscript.

## Main results

* `sum_le_lower`, `upper_le_sum`: the sandwich, for both operators.
* `local_equiv_strict`, `local_equiv_large`: the local form of Theorem 4.1.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {ι : Type*} [DecidableEq ι]

/-- `op.holds A S`: the set `S` meets `A` (dilation) or is contained in `A` (erosion). -/
def Op.holds (op : Op) (A : Set ι) (S : Finset ι) : Prop :=
  match op with
  | .dil => ∃ s ∈ S, s ∈ A
  | .ero => ∀ s ∈ S, s ∈ A

omit [DecidableEq ι] in
/-- Unfolding of `Op.holds` for the dilation. -/
theorem Op.holds_dil {A : Set ι} {S : Finset ι} : Op.dil.holds A S ↔ ∃ s ∈ S, s ∈ A :=
  Iff.rfl

omit [DecidableEq ι] in
/-- Unfolding of `Op.holds` for the erosion. -/
theorem Op.holds_ero {A : Set ι} {S : Finset ι} : Op.ero.holds A S ↔ ∀ s ∈ S, s ∈ A :=
  Iff.rfl

omit [DecidableEq ι] in
/-- Duality: the erosion holds exactly when the dilation fails on the complement. -/
theorem Op.holds_ero_iff {A : Set ι} {S : Finset ι} : Op.ero.holds A S ↔ ¬ Op.dil.holds Aᶜ S := by
  constructor
  · rintro h ⟨s, hs, hs'⟩
    exact hs' (h s hs)
  · intro h s hs
    by_contra hc
    exact h ⟨s, hs, hc⟩

/-! ## The sandwich -/

/-- Pointwise version of the sandwich: if no element of `S` is in the binary image, the sum is
at most `L⊕`. -/
theorem sum_le_lowerDil {α : ℝ} (hα : 0 < α) {W : ι → ℝ} {Ω S : Finset ι} (hSΩ : S ⊆ Ω)
    {a : ι → ℝ} (ha : AlmostBinary α a) (h : ∀ s ∈ S, s ∉ binarize a) :
    ∑ k ∈ Ω, a k * W k ≤ lowerDil W Ω S α := by
  have hout : ∀ k ∈ Ω \ S, a k * W k ≤ max (W k) 0 := by
    intro k _
    obtain ⟨h0, h1⟩ := ha.mem_Icc hα k
    rcases le_total (W k) 0 with hw | hw
    · rw [max_eq_right hw]
      exact mul_nonpos_of_nonneg_of_nonpos h0 hw
    · rw [max_eq_left hw]
      exact mul_le_of_le_one_left hw h1
  have hin : ∀ s ∈ S, a s * W s ≤ (1 / 2 - α) * max (W s) 0 := by
    intro s hs
    have hle : a s ≤ 1 / 2 - α := ha.le_of_notMem hα (h s hs)
    obtain ⟨h0, _⟩ := ha.mem_Icc hα s
    rcases le_total (W s) 0 with hw | hw
    · rw [max_eq_right hw, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h0 hw
    · rw [max_eq_left hw]
      exact mul_le_mul_of_nonneg_right hle hw
  calc ∑ k ∈ Ω, a k * W k
      = ∑ k ∈ Ω \ S, a k * W k + ∑ s ∈ S, a s * W s := (Finset.sum_sdiff hSΩ).symm
    _ ≤ ∑ k ∈ Ω \ S, max (W k) 0 + ∑ s ∈ S, (1 / 2 - α) * max (W s) 0 :=
        add_le_add (Finset.sum_le_sum hout) (Finset.sum_le_sum hin)
    _ = lowerDil W Ω S α := by rw [lowerDil, Finset.mul_sum]

omit [DecidableEq ι] in
/-- Pointwise version of the sandwich: if some element of `S` is in the binary image, the sum is
at least `U⊕`. -/
theorem upperDil_le_sum {α : ℝ} (hα : 0 < α) {W : ι → ℝ} {Ω S : Finset ι} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {a : ι → ℝ} (ha : AlmostBinary α a) (h : ∃ s ∈ S, s ∈ binarize a) :
    upperDil W Ω S hS α ≤ ∑ k ∈ Ω, a k * W k := by
  classical
  obtain ⟨j, hj, hxj⟩ := h
  have hjΩ : j ∈ Ω := hSΩ hj
  have hge : 1 / 2 + α ≤ a j := ha.le_of_mem hxj
  obtain ⟨_, hle1⟩ := ha.mem_Icc hα j
  have hmin : S.inf' hS W ≤ W j := Finset.inf'_le W hj
  have hrest : ∀ k ∈ Ω.erase j, min (W k) 0 ≤ a k * W k := by
    intro k _
    obtain ⟨h0, h1⟩ := ha.mem_Icc hα k
    rcases le_total (W k) 0 with hw | hw
    · rw [min_eq_left hw]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) hw
      linarith
    · rw [min_eq_right hw]
      exact mul_nonneg h0 hw
  have hjterm : (1 / 2 + α) * S.inf' hS W + min (W j) 0 ≤ a j * W j := by
    rcases le_total (W j) 0 with hw | hw
    · rw [min_eq_left hw]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle1) hw
      have h2 : (1 / 2 + α) * S.inf' hS W ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (hmin.trans hw)
      linarith
    · rw [min_eq_right hw]
      have h1 : (1 / 2 + α) * S.inf' hS W ≤ (1 / 2 + α) * W j :=
        mul_le_mul_of_nonneg_left hmin (by linarith)
      have h2 : (1 / 2 + α) * W j ≤ a j * W j := mul_le_mul_of_nonneg_right hge hw
      linarith
  have hsplit : min (W j) 0 + ∑ k ∈ Ω.erase j, min (W k) 0 = ∑ k ∈ Ω, min (W k) 0 :=
    Finset.add_sum_erase Ω (fun k => min (W k) 0) hjΩ
  calc upperDil W Ω S hS α
      = ((1 / 2 + α) * S.inf' hS W + min (W j) 0) + ∑ k ∈ Ω.erase j, min (W k) 0 := by
        rw [upperDil, ← hsplit]
        ring
    _ ≤ a j * W j + ∑ k ∈ Ω.erase j, a k * W k :=
        add_le_add hjterm (Finset.sum_le_sum hrest)
    _ = ∑ k ∈ Ω, a k * W k := Finset.add_sum_erase Ω (fun k => a k * W k) hjΩ

omit [DecidableEq ι] in
/-- The sum of the complemented vector. -/
theorem sum_one_sub_mul (a W : ι → ℝ) (Ω : Finset ι) :
    ∑ k ∈ Ω, (1 - a k) * W k = ∑ k ∈ Ω, W k - ∑ k ∈ Ω, a k * W k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Outside the operator, the sum is at most `L⋄`. -/
theorem sum_le_lower (op : Op) {α : ℝ} (hα : 0 < α) {W : ι → ℝ} {Ω S : Finset ι}
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {a : ι → ℝ} (ha : AlmostBinary α a)
    (h : ¬ op.holds (binarize a) S) : ∑ k ∈ Ω, a k * W k ≤ lower op W Ω S hS α := by
  cases op
  · exact sum_le_lowerDil hα hSΩ ha fun s hs hm => h ⟨s, hs, hm⟩
  · have h' : Op.dil.holds (binarize fun k => 1 - a k) S := by
      rw [binarize_one_sub hα ha]
      by_contra hc
      exact h (Op.holds_ero_iff.2 hc)
    have := upperDil_le_sum hα hSΩ hS ha.one_sub h' (W := W)
    rw [sum_one_sub_mul] at this
    change _ ≤ ∑ k ∈ Ω, W k - upperDil W Ω S hS α
    linarith

/-- Inside the operator, the sum is at least `U⋄`. -/
theorem upper_le_sum (op : Op) {α : ℝ} (hα : 0 < α) {W : ι → ℝ} {Ω S : Finset ι}
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {a : ι → ℝ} (ha : AlmostBinary α a)
    (h : op.holds (binarize a) S) : upper op W Ω S hS α ≤ ∑ k ∈ Ω, a k * W k := by
  cases op
  · exact upperDil_le_sum hα hSΩ hS ha h
  · have h' : ∀ s ∈ S, s ∉ binarize fun k => 1 - a k := by
      rw [binarize_one_sub hα ha]
      exact fun s hs hc => hc (h s hs)
    have := sum_le_lowerDil hα hSΩ ha.one_sub h' (W := W)
    rw [sum_one_sub_mul] at this
    change ∑ k ∈ Ω, W k - lowerDil W Ω S α ≤ _
    linarith

/-! ## The bounds are reached: two extremal vectors -/

/-- Extremal vector for the lower bound: on `S` it takes the value `1/2 - α` where the weight is
positive, outside `S` the value `1` where the weight is positive, and `0` elsewhere. -/
def lowerVec (W : ι → ℝ) (S : Finset ι) (α : ℝ) (k : ι) : ℝ :=
  if k ∈ S then (if 0 < W k then 1 / 2 - α else 0) else (if 0 < W k then 1 else 0)

/-- Extremal vector for the upper bound: the value `1/2 + α` in front of the weight `j`, the
value `1` in front of the negative weights, and `0` elsewhere. -/
def upperVec (W : ι → ℝ) (j : ι) (α : ℝ) (k : ι) : ℝ :=
  if k = j then 1 / 2 + α else (if W k < 0 then 1 else 0)

/-- The lower extremal vector is almost binary. -/
theorem almostBinary_lowerVec {α : ℝ} (hα' : α ≤ 1 / 2) (W : ι → ℝ) (S : Finset ι) :
    AlmostBinary α (lowerVec W S α) := by
  intro y
  unfold lowerVec
  split_ifs
  · exact Or.inl ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩

/-- The upper extremal vector is almost binary. -/
theorem almostBinary_upperVec {α : ℝ} (hα' : α ≤ 1 / 2) (W : ι → ℝ) (j : ι) :
    AlmostBinary α (upperVec W j α) := by
  intro y
  unfold upperVec
  split_ifs
  · exact Or.inr ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩

/-- No element of `S` is in the binary image of the lower extremal vector. -/
theorem lowerVec_notMem {α : ℝ} (hα : 0 < α) (W : ι → ℝ) {S : Finset ι} {s : ι} (hs : s ∈ S) :
    s ∉ binarize (lowerVec W S α) := by
  intro hmem
  rw [mem_binarize] at hmem
  simp only [lowerVec, hs, ↓reduceIte] at hmem
  split_ifs at hmem <;> linarith

/-- The element `j` is in the binary image of the upper extremal vector. -/
theorem upperVec_mem {α : ℝ} (hα : 0 < α) (W : ι → ℝ) (j : ι) :
    j ∈ binarize (upperVec W j α) := by
  rw [mem_binarize]
  simp only [upperVec, ↓reduceIte]
  linarith

/-- The lower extremal vector reaches the lower bound `L⊕`. -/
theorem sum_lowerVec (W : ι → ℝ) {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (α : ℝ) :
    ∑ k ∈ Ω, lowerVec W S α k * W k = lowerDil W Ω S α := by
  have hout : ∀ k ∈ Ω \ S, lowerVec W S α k * W k = max (W k) 0 := by
    intro k hk
    have hkS : k ∉ S := (Finset.mem_sdiff.1 hk).2
    simp only [lowerVec, hkS, ↓reduceIte]
    split_ifs with hw
    · rw [one_mul, max_eq_left hw.le]
    · rw [zero_mul, max_eq_right (not_lt.1 hw)]
  have hin : ∀ s ∈ S, lowerVec W S α s * W s = (1 / 2 - α) * max (W s) 0 := by
    intro s hs
    simp only [lowerVec, hs, ↓reduceIte]
    split_ifs with hw
    · rw [max_eq_left hw.le]
    · rw [zero_mul, max_eq_right (not_lt.1 hw), mul_zero]
  calc ∑ k ∈ Ω, lowerVec W S α k * W k
      = ∑ k ∈ Ω \ S, lowerVec W S α k * W k + ∑ s ∈ S, lowerVec W S α s * W s :=
        (Finset.sum_sdiff hSΩ).symm
    _ = ∑ k ∈ Ω \ S, max (W k) 0 + ∑ s ∈ S, (1 / 2 - α) * max (W s) 0 := by
        rw [Finset.sum_congr rfl hout, Finset.sum_congr rfl hin]
    _ = lowerDil W Ω S α := by rw [lowerDil, Finset.mul_sum]

/-- Value of the sum of the upper extremal vector. -/
theorem sum_upperVec (W : ι → ℝ) {Ω : Finset ι} {j : ι} (hj : j ∈ Ω) (α : ℝ) :
    ∑ k ∈ Ω, upperVec W j α k * W k = (1 / 2 + α) * W j + ∑ k ∈ Ω.erase j, min (W k) 0 := by
  have hrest : ∀ k ∈ Ω.erase j, upperVec W j α k * W k = min (W k) 0 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp only [upperVec, hkj, ↓reduceIte]
    split_ifs with hw
    · rw [one_mul, min_eq_left hw.le]
    · rw [zero_mul, min_eq_right (not_lt.1 hw)]
  have hjterm : upperVec W j α j * W j = (1 / 2 + α) * W j := by
    simp only [upperVec, ↓reduceIte]
  calc ∑ k ∈ Ω, upperVec W j α k * W k
      = upperVec W j α j * W j + ∑ k ∈ Ω.erase j, upperVec W j α k * W k :=
        (Finset.add_sum_erase Ω (fun k => upperVec W j α k * W k) hj).symm
    _ = (1 / 2 + α) * W j + ∑ k ∈ Ω.erase j, min (W k) 0 := by
        rw [hjterm, Finset.sum_congr rfl hrest]

/-- If `j` realises the minimum of the weights on `S`, the sum of the upper extremal vector is
either below `U⊕` or nonpositive. -/
theorem sum_upperVec_le (W : ι → ℝ) {Ω S : Finset ι} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {α : ℝ} (hα : 0 < α) {j : ι} (hj : j ∈ S) (hjmin : S.inf' hS W = W j) :
    ∑ k ∈ Ω, upperVec W j α k * W k ≤ upperDil W Ω S hS α ∨
      ∑ k ∈ Ω, upperVec W j α k * W k ≤ 0 := by
  have hjΩ : j ∈ Ω := hSΩ hj
  have hsplit : min (W j) 0 + ∑ k ∈ Ω.erase j, min (W k) 0 = ∑ k ∈ Ω, min (W k) 0 :=
    Finset.add_sum_erase Ω (fun k => min (W k) 0) hjΩ
  have hrest : ∑ k ∈ Ω.erase j, min (W k) 0 ≤ 0 := sum_min_zero_nonpos W (Ω.erase j)
  rw [sum_upperVec W hjΩ α, upperDil, hjmin, ← hsplit]
  rcases le_total (W j) 0 with hw | hw
  · right
    have : (1 / 2 + α) * W j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hw
    linarith
  · left
    rw [min_eq_right hw]
    linarith

/-! ## The local form for the dilation -/

/-- Local Theorem 4.1, dilation, strict threshold. -/
theorem local_dil_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → ((∃ s ∈ S, s ∈ binarize a) ↔ b < ∑ k ∈ Ω, a k * W k)) ↔
      lowerDil W Ω S α ≤ b ∧ b < upperDil W Ω S hS α := by
  constructor
  · intro H
    have hL : lowerDil W Ω S α ≤ b := by
      have h1 : ¬ b < ∑ k ∈ Ω, lowerVec W S α k * W k := fun hb => by
        obtain ⟨s, hs, hm⟩ := ((H _ (almostBinary_lowerVec hα' W S)).2 hb)
        exact lowerVec_notMem hα W hs hm
      rw [sum_lowerVec W hSΩ α] at h1
      exact not_lt.1 h1
    refine ⟨hL, ?_⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h1 : b < ∑ k ∈ Ω, upperVec W j α k * W k :=
      (H _ (almostBinary_upperVec hα' W j)).1 ⟨j, hj, upperVec_mem hα W j⟩
    have hnonneg := lowerDil_nonneg hα' W Ω S
    rcases sum_upperVec_le W hSΩ hS hα hj hjmin with h | h <;> linarith
  · rintro ⟨hL, hU⟩ a ha
    constructor
    · intro h
      exact lt_of_lt_of_le hU (upperDil_le_sum hα hSΩ hS ha h)
    · intro hb
      by_contra hcon
      have := sum_le_lowerDil hα hSΩ ha (fun s hs hm => hcon ⟨s, hs, hm⟩) (W := W)
      linarith

/-- Local Theorem 4.1, dilation, large threshold. -/
theorem local_dil_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → ((∃ s ∈ S, s ∈ binarize a) ↔ b ≤ ∑ k ∈ Ω, a k * W k)) ↔
      lowerDil W Ω S α < b ∧ b ≤ upperDil W Ω S hS α := by
  constructor
  · intro H
    have hL : lowerDil W Ω S α < b := by
      have h1 : ¬ b ≤ ∑ k ∈ Ω, lowerVec W S α k * W k := fun hb => by
        obtain ⟨s, hs, hm⟩ := ((H _ (almostBinary_lowerVec hα' W S)).2 hb)
        exact lowerVec_notMem hα W hs hm
      rw [sum_lowerVec W hSΩ α] at h1
      exact not_le.1 h1
    refine ⟨hL, ?_⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h1 : b ≤ ∑ k ∈ Ω, upperVec W j α k * W k :=
      (H _ (almostBinary_upperVec hα' W j)).1 ⟨j, hj, upperVec_mem hα W j⟩
    have hnonneg := lowerDil_nonneg hα' W Ω S
    rcases sum_upperVec_le W hSΩ hS hα hj hjmin with h | h <;> linarith
  · rintro ⟨hL, hU⟩ a ha
    constructor
    · intro h
      exact le_trans hU (upperDil_le_sum hα hSΩ hS ha h)
    · intro hb
      by_contra hcon
      have := sum_le_lowerDil hα hSΩ ha (fun s hs hm => hcon ⟨s, hs, hm⟩) (W := W)
      linarith

/-! ## The local form for the erosion, by duality -/

omit [DecidableEq ι] in
/-- Duality transfer: a statement on the erosion of all almost binary vectors is a statement on
the dilation of all almost binary vectors, through `a ↦ 1 - a`. -/
theorem forall_ero_iff_forall_dil {α : ℝ} (hα : 0 < α) (W : ι → ℝ) (Ω S : Finset ι)
    (P Q : ℝ → Prop) (hPQ : ∀ c, P c ↔ ¬ Q (∑ k ∈ Ω, W k - c)) :
    (∀ a : ι → ℝ, AlmostBinary α a → (Op.ero.holds (binarize a) S ↔ P (∑ k ∈ Ω, a k * W k))) ↔
      (∀ a : ι → ℝ, AlmostBinary α a → (Op.dil.holds (binarize a) S ↔ Q (∑ k ∈ Ω, a k * W k))) := by
  have key : ∀ a : ι → ℝ, AlmostBinary α a →
      ((Op.ero.holds (binarize a) S ↔ P (∑ k ∈ Ω, a k * W k)) ↔
        (Op.dil.holds (binarize fun k => 1 - a k) S ↔
          Q (∑ k ∈ Ω, (1 - a k) * W k))) := by
    intro a ha
    rw [binarize_one_sub hα ha, sum_one_sub_mul, Op.holds_ero_iff, hPQ]
    exact not_iff_not
  constructor
  · intro H J hJ
    have h := (key _ hJ.one_sub).1 (H _ hJ.one_sub)
    simpa only [sub_sub_cancel] using h
  · intro H a ha
    exact (key a ha).2 (H _ ha.one_sub)

/-- Local Theorem 4.1, erosion, strict threshold. -/
theorem local_ero_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → (Op.ero.holds (binarize a) S ↔ b < ∑ k ∈ Ω, a k * W k)) ↔
      lowerEro W Ω S hS α ≤ b ∧ b < upperEro W Ω S α := by
  refine (forall_ero_iff_forall_dil hα W Ω S (fun c => b < c)
    (fun c => ∑ k ∈ Ω, W k - b ≤ c) ?_).trans ?_
  · intro c
    constructor
    · intro h h'
      linarith
    · intro h
      by_contra hc
      exact h (by linarith)
  · refine (local_dil_large hα hα' W hSΩ hS (∑ k ∈ Ω, W k - b)).trans ?_
    rw [lowerEro, upperEro]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Local Theorem 4.1, erosion, large threshold. -/
theorem local_ero_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → (Op.ero.holds (binarize a) S ↔ b ≤ ∑ k ∈ Ω, a k * W k)) ↔
      lowerEro W Ω S hS α < b ∧ b ≤ upperEro W Ω S α := by
  refine (forall_ero_iff_forall_dil hα W Ω S (fun c => b ≤ c)
    (fun c => ∑ k ∈ Ω, W k - b < c) ?_).trans ?_
  · intro c
    constructor
    · intro h h'
      linarith
    · intro h
      by_contra hc
      exact h (by linarith)
  · refine (local_dil_strict hα hα' W hSΩ hS (∑ k ∈ Ω, W k - b)).trans ?_
    rw [lowerEro, upperEro]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Both operators in one statement -/

/-- Local form of Theorem 4.1, strict threshold. -/
theorem local_equiv_strict (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → (op.holds (binarize a) S ↔ b < ∑ k ∈ Ω, a k * W k)) ↔
      lower op W Ω S hS α ≤ b ∧ b < upper op W Ω S hS α := by
  cases op
  · exact local_dil_strict hα hα' W hSΩ hS b
  · exact local_ero_strict hα hα' W hSΩ hS b

/-- Local form of Theorem 4.1, large threshold. -/
theorem local_equiv_large (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : ι → ℝ)
    {Ω S : Finset ι} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ a : ι → ℝ, AlmostBinary α a → (op.holds (binarize a) S ↔ b ≤ ∑ k ∈ Ω, a k * W k)) ↔
      lower op W Ω S hS α < b ∧ b ≤ upper op W Ω S hS α := by
  cases op
  · exact local_dil_large hα hα' W hSΩ hS b
  · exact local_ero_large hα hα' W hSΩ hS b

end Bimonn
