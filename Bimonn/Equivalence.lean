/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.AlmostBinary
public import Bimonn.Bounds
public import Bimonn.Local

/-!
# Almost binary morphological equivalence

Theorem 4.1 of the manuscript, the foundation of the thesis: a thresholded convolution is a
dilation (or an erosion) by the structuring element `S` on every almost binary image if and
only if the bias lies between two explicit bounds.

## Main results

* `conv_le_lowerDil`, `upperDil_le_conv`: outside the dilation the convolution is at most
  `L⊕`, inside it is at least `U⊕` (the "sandwich").
* `dilation_equiv_strict`, `dilation_equiv_large`: Theorem 4.1 for the dilation, with the
  strict and the large threshold.
* `erosion_equiv_strict`, `erosion_equiv_large`: Theorem 4.1 for the erosion, by duality.
* `morpho_equiv_strict`, `morpho_equiv_large`: both operators in one statement.
* `activated_of_le`: Proposition 4.3 (with the direction corrected), as a corollary.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## The sandwich: the convolution avoids the interval `]L⊕, U⊕[` -/

/-- Outside the dilation of the binary image, the convolution is at most `L⊕`. -/
theorem conv_le_lowerDil {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    {I : G → ℝ} (hI : AlmostBinary α I) {x : G} (hx : x ∉ dilation (binarize I) S) :
    conv I W Ω x ≤ lowerDil W Ω S α := by
  exact sum_le_lowerDil hα hSΩ (a := fun k => I (x - k)) (fun k => hI (x - k))
    fun s hs hm => hx ⟨s, hs, hm⟩

omit [DecidableEq G] in
/-- Inside the dilation of the binary image, the convolution is at least `U⊕`. -/
theorem upperDil_le_conv {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {I : G → ℝ} (hI : AlmostBinary α I) {x : G}
    (hx : x ∈ dilation (binarize I) S) :
    upperDil W Ω S hS α ≤ conv I W Ω x := by
  obtain ⟨j, hj, hxj⟩ := hx
  exact upperDil_le_sum hα hSΩ hS (a := fun k => I (x - k)) (fun k => hI (x - k))
    ⟨j, hj, hxj⟩

/-! ## The bounds are reached: two extremal images -/

/-- Extremal image for the lower bound, seen from the pixel `0`: on `S` it takes the value
`1/2 - α` where the weight is positive, outside `S` the value `1` where the weight is positive,
and `0` elsewhere. -/
noncomputable def lowerImage (W : G → ℝ) (S : Finset G) (α : ℝ) (y : G) : ℝ :=
  if -y ∈ S then (if 0 < W (-y) then 1 / 2 - α else 0) else (if 0 < W (-y) then 1 else 0)

/-- Extremal image for the upper bound, seen from the pixel `0`: the value `1/2 + α` in front
of the weight `j`, the value `1` in front of the negative weights, and `0` elsewhere. -/
noncomputable def upperImage (W : G → ℝ) (j : G) (α : ℝ) (y : G) : ℝ :=
  if -y = j then 1 / 2 + α else (if W (-y) < 0 then 1 else 0)

theorem almostBinary_lowerImage {α : ℝ} (hα' : α ≤ 1 / 2) (W : G → ℝ)
    (S : Finset G) : AlmostBinary α (lowerImage W S α) := by
  intro y
  unfold lowerImage
  split_ifs
  · exact Or.inl ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩

theorem almostBinary_upperImage {α : ℝ} (hα' : α ≤ 1 / 2) (W : G → ℝ) (j : G) :
    AlmostBinary α (upperImage W j α) := by
  intro y
  unfold upperImage
  split_ifs
  · exact Or.inr ⟨le_rfl, by linarith⟩
  · exact Or.inr ⟨by linarith, le_rfl⟩
  · exact Or.inl ⟨le_rfl, by linarith⟩

/-- The pixel `0` is outside the dilation of the lower extremal image. -/
theorem zero_notMem_dilation_lowerImage {α : ℝ} (hα : 0 < α) (W : G → ℝ) (S : Finset G) :
    (0 : G) ∉ dilation (binarize (lowerImage W S α)) S := by
  rintro ⟨s, hs, hmem⟩
  rw [mem_binarize] at hmem
  simp only [lowerImage, zero_sub, neg_neg, hs, ↓reduceIte] at hmem
  split_ifs at hmem <;> linarith

/-- The pixel `0` is inside the dilation of the upper extremal image. -/
theorem zero_mem_dilation_upperImage {α : ℝ} (hα : 0 < α) (W : G → ℝ) {S : Finset G} {j : G}
    (hj : j ∈ S) : (0 : G) ∈ dilation (binarize (upperImage W j α)) S := by
  refine ⟨j, hj, ?_⟩
  rw [mem_binarize]
  simp only [upperImage, zero_sub, neg_neg, ↓reduceIte]
  linarith

/-- The lower extremal image reaches the lower bound `L⊕`. -/
theorem conv_lowerImage (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (α : ℝ) :
    conv (lowerImage W S α) W Ω 0 = lowerDil W Ω S α := by
  have hout : ∀ k ∈ Ω \ S, lowerImage W S α (0 - k) * W k = max (W k) 0 := by
    intro k hk
    have hkS : k ∉ S := (Finset.mem_sdiff.1 hk).2
    simp only [lowerImage, zero_sub, neg_neg, hkS, ↓reduceIte]
    split_ifs with hw
    · rw [one_mul, max_eq_left hw.le]
    · rw [zero_mul, max_eq_right (not_lt.1 hw)]
  have hin : ∀ s ∈ S, lowerImage W S α (0 - s) * W s = (1 / 2 - α) * max (W s) 0 := by
    intro s hs
    simp only [lowerImage, zero_sub, neg_neg, hs, ↓reduceIte]
    split_ifs with hw
    · rw [max_eq_left hw.le]
    · rw [zero_mul, max_eq_right (not_lt.1 hw), mul_zero]
  calc conv (lowerImage W S α) W Ω 0
      = ∑ k ∈ Ω \ S, lowerImage W S α (0 - k) * W k
          + ∑ s ∈ S, lowerImage W S α (0 - s) * W s := (Finset.sum_sdiff hSΩ).symm
    _ = ∑ k ∈ Ω \ S, max (W k) 0 + ∑ s ∈ S, (1 / 2 - α) * max (W s) 0 := by
        rw [Finset.sum_congr rfl hout, Finset.sum_congr rfl hin]
    _ = lowerDil W Ω S α := by rw [lowerDil, Finset.mul_sum]

/-- Value of the convolution of the upper extremal image at the pixel `0`. -/
theorem conv_upperImage (W : G → ℝ) {Ω : Finset G} {j : G} (hj : j ∈ Ω) (α : ℝ) :
    conv (upperImage W j α) W Ω 0 = (1 / 2 + α) * W j + ∑ k ∈ Ω.erase j, min (W k) 0 := by
  have hrest : ∀ k ∈ Ω.erase j, upperImage W j α (0 - k) * W k = min (W k) 0 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp only [upperImage, zero_sub, neg_neg, hkj, ↓reduceIte]
    split_ifs with hw
    · rw [one_mul, min_eq_left hw.le]
    · rw [zero_mul, min_eq_right (not_lt.1 hw)]
  have hjterm : upperImage W j α (0 - j) * W j = (1 / 2 + α) * W j := by
    simp only [upperImage, zero_sub, neg_neg, ↓reduceIte]
  calc conv (upperImage W j α) W Ω 0
      = upperImage W j α (0 - j) * W j + ∑ k ∈ Ω.erase j, upperImage W j α (0 - k) * W k :=
        (Finset.add_sum_erase Ω (fun k => upperImage W j α (0 - k) * W k) hj).symm
    _ = (1 / 2 + α) * W j + ∑ k ∈ Ω.erase j, min (W k) 0 := by
        rw [hjterm, Finset.sum_congr rfl hrest]

/-- If `j` realises the minimum of the weights on `S`, the upper extremal image either reaches
a value below `U⊕`, or a nonpositive value. -/
theorem conv_upperImage_le (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {α : ℝ} (hα : 0 < α) {j : G} (hj : j ∈ S) (hjmin : S.inf' hS W = W j) :
    conv (upperImage W j α) W Ω 0 ≤ upperDil W Ω S hS α ∨
      conv (upperImage W j α) W Ω 0 ≤ 0 := by
  have hjΩ : j ∈ Ω := hSΩ hj
  have hsplit : min (W j) 0 + ∑ k ∈ Ω.erase j, min (W k) 0 = ∑ k ∈ Ω, min (W k) 0 :=
    Finset.add_sum_erase Ω (fun k => min (W k) 0) hjΩ
  have hrest : ∑ k ∈ Ω.erase j, min (W k) 0 ≤ 0 := sum_min_zero_nonpos W (Ω.erase j)
  rw [conv_upperImage W hjΩ α, upperDil, hjmin, ← hsplit]
  rcases le_total (W j) 0 with hw | hw
  · right
    have : (1 / 2 + α) * W j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hw
    linarith
  · left
    rw [min_eq_right hw]
    linarith

/-! ## Theorem 4.1 for the dilation -/

/-- **Theorem 4.1, dilation, strict threshold.** The thresholded convolution `I ⋆ W > b` is the
dilation by `S` on every almost binary image of parameter `α` if and only if
`L⊕ ≤ b < U⊕`. -/
theorem dilation_equiv_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → dilation (binarize I) S = {x | b < conv I W Ω x}) ↔
      lowerDil W Ω S α ≤ b ∧ b < upperDil W Ω S hS α := by
  constructor
  · intro H
    have hL : lowerDil W Ω S α ≤ b := by
      have h0 := zero_notMem_dilation_lowerImage hα W S
      rw [H _ (almostBinary_lowerImage hα' W S)] at h0
      have h1 : ¬ b < conv (lowerImage W S α) W Ω 0 := h0
      rw [conv_lowerImage W hSΩ α] at h1
      exact not_lt.1 h1
    refine ⟨hL, ?_⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h0 := zero_mem_dilation_upperImage hα W hj
    rw [H _ (almostBinary_upperImage hα' W j)] at h0
    have h1 : b < conv (upperImage W j α) W Ω 0 := h0
    have hnonneg := lowerDil_nonneg hα' W Ω S
    rcases conv_upperImage_le W hSΩ hS hα hj hjmin with h | h <;> linarith
  · rintro ⟨hL, hU⟩ I hI
    ext x
    constructor
    · intro hx
      exact lt_of_lt_of_le hU (upperDil_le_conv hα hSΩ hS hI hx)
    · intro hx
      have hx' : b < conv I W Ω x := hx
      by_contra hcon
      have := conv_le_lowerDil hα hSΩ hI hcon (W := W)
      linarith

/-- **Theorem 4.1, dilation, large threshold.** The thresholded convolution `I ⋆ W ≥ b` is the
dilation by `S` on every almost binary image of parameter `α` if and only if
`L⊕ < b ≤ U⊕`. -/
theorem dilation_equiv_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → dilation (binarize I) S = {x | b ≤ conv I W Ω x}) ↔
      lowerDil W Ω S α < b ∧ b ≤ upperDil W Ω S hS α := by
  constructor
  · intro H
    have hL : lowerDil W Ω S α < b := by
      have h0 := zero_notMem_dilation_lowerImage hα W S
      rw [H _ (almostBinary_lowerImage hα' W S)] at h0
      have h1 : ¬ b ≤ conv (lowerImage W S α) W Ω 0 := h0
      rw [conv_lowerImage W hSΩ α] at h1
      exact not_le.1 h1
    refine ⟨hL, ?_⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' hS W
    have h0 := zero_mem_dilation_upperImage hα W hj
    rw [H _ (almostBinary_upperImage hα' W j)] at h0
    have h1 : b ≤ conv (upperImage W j α) W Ω 0 := h0
    have hnonneg := lowerDil_nonneg hα' W Ω S
    rcases conv_upperImage_le W hSΩ hS hα hj hjmin with h | h <;> linarith
  · rintro ⟨hL, hU⟩ I hI
    ext x
    constructor
    · intro hx
      exact le_trans hU (upperDil_le_conv hα hSΩ hS hI hx)
    · intro hx
      have hx' : b ≤ conv I W Ω x := hx
      by_contra hcon
      have := conv_le_lowerDil hα hSΩ hI hcon (W := W)
      linarith

/-! ## Theorem 4.1 for the erosion, by duality -/

omit [DecidableEq G] in
/-- Duality transfer: a statement on the erosion of all almost binary images is a statement on
the dilation of all almost binary images, through `I ↦ 1 - I`. -/
theorem forall_erosion_iff_forall_dilation {α : ℝ} (hα : 0 < α) (W : G → ℝ) (Ω S : Finset G)
    (P : ℝ → Prop) :
    (∀ I : G → ℝ, AlmostBinary α I → erosion (binarize I) S = {x | P (conv I W Ω x)}) ↔
      (∀ I : G → ℝ, AlmostBinary α I →
        dilation (binarize I) S = {x | ¬ P (∑ k ∈ Ω, W k - conv I W Ω x)}) := by
  have key : ∀ I : G → ℝ, AlmostBinary α I →
      (erosion (binarize I) S = {x | P (conv I W Ω x)} ↔
        dilation (binarize fun y => 1 - I y) S =
          {x | ¬ P (∑ k ∈ Ω, W k - conv (fun y => 1 - I y) W Ω x)}) := by
    intro I hI
    have h1 : erosion (binarize I) S = (dilation (binarize fun y => 1 - I y) S)ᶜ := by
      rw [erosion_eq_compl_dilation_compl, binarize_one_sub hα hI]
    have h2 : {x | ¬ P (∑ k ∈ Ω, W k - conv (fun y => 1 - I y) W Ω x)} =
        {x | P (conv I W Ω x)}ᶜ := by
      ext x
      change ¬ P (∑ k ∈ Ω, W k - conv (fun y => 1 - I y) W Ω x) ↔ ¬ P (conv I W Ω x)
      rw [conv_one_sub, sub_sub_cancel]
    rw [h1, h2]
    exact compl_eq_comm.trans eq_comm
  constructor
  · intro H J hJ
    have h := (key _ hJ.one_sub).1 (H _ hJ.one_sub)
    simpa only [sub_sub_cancel] using h
  · intro H I hI
    exact (key I hI).2 (H _ hI.one_sub)

/-- **Theorem 4.1, erosion, strict threshold.** The thresholded convolution `I ⋆ W > b` is the
erosion by `S` on every almost binary image of parameter `α` if and only if
`L⊖ ≤ b < U⊖`. -/
theorem erosion_equiv_strict {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → erosion (binarize I) S = {x | b < conv I W Ω x}) ↔
      lowerEro W Ω S hS α ≤ b ∧ b < upperEro W Ω S α := by
  refine (forall_erosion_iff_forall_dilation hα W Ω S fun c => b < c).trans ?_
  refine Iff.trans ?_ ((dilation_equiv_large hα hα' W hSΩ hS (∑ k ∈ Ω, W k - b)).trans ?_)
  · refine forall₂_congr fun I _ => ?_
    have hset : ({x | ¬ b < ∑ k ∈ Ω, W k - conv I W Ω x} : Set G) =
        {x | ∑ k ∈ Ω, W k - b ≤ conv I W Ω x} := by
      ext x
      change ¬ b < ∑ k ∈ Ω, W k - conv I W Ω x ↔ ∑ k ∈ Ω, W k - b ≤ conv I W Ω x
      rw [not_lt]
      constructor <;> intro h <;> linarith
    exact Eq.congr_right hset
  · rw [lowerEro, upperEro]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Theorem 4.1, erosion, large threshold.** The thresholded convolution `I ⋆ W ≥ b` is the
erosion by `S` on every almost binary image of parameter `α` if and only if
`L⊖ < b ≤ U⊖`. -/
theorem erosion_equiv_large {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → erosion (binarize I) S = {x | b ≤ conv I W Ω x}) ↔
      lowerEro W Ω S hS α < b ∧ b ≤ upperEro W Ω S α := by
  refine (forall_erosion_iff_forall_dilation hα W Ω S fun c => b ≤ c).trans ?_
  refine Iff.trans ?_ ((dilation_equiv_strict hα hα' W hSΩ hS (∑ k ∈ Ω, W k - b)).trans ?_)
  · refine forall₂_congr fun I _ => ?_
    have hset : ({x | ¬ b ≤ ∑ k ∈ Ω, W k - conv I W Ω x} : Set G) =
        {x | ∑ k ∈ Ω, W k - b < conv I W Ω x} := by
      ext x
      change ¬ b ≤ ∑ k ∈ Ω, W k - conv I W Ω x ↔ ∑ k ∈ Ω, W k - b < conv I W Ω x
      rw [not_le]
      constructor <;> intro h <;> linarith
    exact Eq.congr_right hset
  · rw [lowerEro, upperEro]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

omit [DecidableEq G] in
/-- Outside the erosion of the binary image, the convolution is at most `L⊖`. -/
theorem conv_le_lowerEro {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {I : G → ℝ} (hI : AlmostBinary α I) {x : G}
    (hx : x ∉ erosion (binarize I) S) :
    conv I W Ω x ≤ lowerEro W Ω S hS α := by
  have hx' : x ∈ dilation (binarize fun y => 1 - I y) S := by
    rw [erosion_eq_compl_dilation_compl, Set.notMem_compl_iff,
      ← binarize_one_sub hα hI] at hx
    exact hx
  have h := upperDil_le_conv hα hSΩ hS hI.one_sub hx' (W := W)
  rw [conv_one_sub] at h
  rw [lowerEro]
  linarith

/-- Inside the erosion of the binary image, the convolution is at least `U⊖`. -/
theorem upperEro_le_conv {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    {I : G → ℝ} (hI : AlmostBinary α I) {x : G} (hx : x ∈ erosion (binarize I) S) :
    upperEro W Ω S α ≤ conv I W Ω x := by
  have hx' : x ∉ dilation (binarize fun y => 1 - I y) S := by
    rw [erosion_eq_compl_dilation_compl, Set.mem_compl_iff, ← binarize_one_sub hα hI] at hx
    exact hx
  have h := conv_le_lowerDil hα hSΩ hI.one_sub hx' (W := W)
  rw [conv_one_sub] at h
  rw [upperEro]
  linarith

/-! ## Both operators in one statement -/

/-- `op.apply X S` is `X ⊕ S` or `X ⊖ S`. -/
def Op.apply (op : Op) (X : Set G) (S : Finset G) : Set G :=
  match op with
  | .dil => dilation X S
  | .ero => erosion X S

/-- Outside `X_I ⋄ S`, the convolution is at most `L⋄`. -/
theorem conv_le_lower (op : Op) {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G}
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {I : G → ℝ} (hI : AlmostBinary α I) {x : G}
    (hx : x ∉ op.apply (binarize I) S) : conv I W Ω x ≤ lower op W Ω S hS α := by
  cases op
  · exact conv_le_lowerDil hα hSΩ hI hx
  · exact conv_le_lowerEro hα hSΩ hS hI hx

/-- Inside `X_I ⋄ S`, the convolution is at least `U⋄`. -/
theorem upper_le_conv (op : Op) {α : ℝ} (hα : 0 < α) {W : G → ℝ} {Ω S : Finset G}
    (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {I : G → ℝ} (hI : AlmostBinary α I) {x : G}
    (hx : x ∈ op.apply (binarize I) S) : upper op W Ω S hS α ≤ conv I W Ω x := by
  cases op
  · exact upperDil_le_conv hα hSΩ hS hI hx
  · exact upperEro_le_conv hα hSΩ hI hx

/-- **Theorem 4.1 (almost binary morphological equivalence), strict threshold.**
For `⋄ ∈ {⊕, ⊖}`: `[∀ I ∈ 𝓘(α), X_I ⋄ S = (I ⋆ W > b)] ↔ L⋄ ≤ b < U⋄`. -/
theorem morpho_equiv_strict (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → op.apply (binarize I) S = {x | b < conv I W Ω x}) ↔
      lower op W Ω S hS α ≤ b ∧ b < upper op W Ω S hS α := by
  cases op
  · exact dilation_equiv_strict hα hα' W hSΩ hS b
  · exact erosion_equiv_strict hα hα' W hSΩ hS b

/-- **Theorem 4.1 (almost binary morphological equivalence), large threshold.**
For `⋄ ∈ {⊕, ⊖}`: `[∀ I ∈ 𝓘(α), X_I ⋄ S = (I ⋆ W ≥ b)] ↔ L⋄ < b ≤ U⋄`. -/
theorem morpho_equiv_large (op : Op) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2) (W : G → ℝ)
    {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (b : ℝ) :
    (∀ I : G → ℝ, AlmostBinary α I → op.apply (binarize I) S = {x | b ≤ conv I W Ω x}) ↔
      lower op W Ω S hS α < b ∧ b ≤ upper op W Ω S hS α := by
  cases op
  · exact dilation_equiv_large hα hα' W hSΩ hS b
  · exact erosion_equiv_large hα hα' W hSΩ hS b

/-! ## Proposition 4.3: monotonicity of the activation in `α` -/

/-- **Proposition 4.3, with the direction corrected.** If `α₁ ≤ α₂`, weights and bias that are
activated for `α₁` are activated for `α₂`: there are fewer almost binary images of parameter
`α₂`, so the equality of Theorem 4.1 has fewer images to hold on. The manuscript states the
converse direction, which fails (see `Bimonn.activation_not_antitone`). -/
theorem activated_of_le (op : Op) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (h : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1 / 2)
    (W : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {b : ℝ}
    (hL : lower op W Ω S hS α₁ ≤ b) (hU : b < upper op W Ω S hS α₁) :
    lower op W Ω S hS α₂ ≤ b ∧ b < upper op W Ω S hS α₂ := by
  rw [← morpho_equiv_strict op (hα₁.trans_le h) hα₂ W hSΩ hS b]
  intro I hI
  exact (morpho_equiv_strict op hα₁ (h.trans hα₂) W hSΩ hS b).2 ⟨hL, hU⟩ I (hI.mono h)

end Bimonn
