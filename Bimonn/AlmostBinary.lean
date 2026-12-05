/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Morphology

/-!
# Almost binary images

Definition 4.1 of the manuscript: an image is almost binary of parameter `α` when its values
avoid the dead zone `]1/2 - α, 1/2 + α[`. Its associated binary image is `X_I = (I > 1/2)`.

The range `0 < α ≤ 1/2` of the manuscript is not part of the definition: each statement asks
for the bounds on `α` that it really uses.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

namespace Bimonn

variable {G : Type*}

/-- `AlmostBinary α I`: every value of the image `I` lies in `[0, 1/2 - α] ∪ [1/2 + α, 1]`. -/
def AlmostBinary (α : ℝ) (I : G → ℝ) : Prop :=
  ∀ x, (0 ≤ I x ∧ I x ≤ 1 / 2 - α) ∨ (1 / 2 + α ≤ I x ∧ I x ≤ 1)

/-- The binary image associated to an image: `X_I = (I > 1/2)`. -/
def binarize (I : G → ℝ) : Set G :=
  {x | 1 / 2 < I x}

theorem mem_binarize {I : G → ℝ} {x : G} : x ∈ binarize I ↔ 1 / 2 < I x :=
  Iff.rfl

namespace AlmostBinary

variable {α : ℝ} {I : G → ℝ}

/-- An almost binary image takes its values in `[0, 1]`. -/
theorem mem_Icc (hα : 0 < α) (hI : AlmostBinary α I) (x : G) : 0 ≤ I x ∧ I x ≤ 1 := by
  rcases hI x with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨h0, by linarith⟩
  · exact ⟨by linarith, h1⟩

/-- Outside the associated binary image, the values are at most `1/2 - α`. -/
theorem le_of_notMem (hα : 0 < α) (hI : AlmostBinary α I) {x : G} (hx : x ∉ binarize I) :
    I x ≤ 1 / 2 - α := by
  rw [mem_binarize, not_lt] at hx
  rcases hI x with ⟨_, h1⟩ | ⟨h0, _⟩
  · exact h1
  · linarith

/-- Inside the associated binary image, the values are at least `1/2 + α`. -/
theorem le_of_mem (hI : AlmostBinary α I) {x : G} (hx : x ∈ binarize I) :
    1 / 2 + α ≤ I x := by
  rw [mem_binarize] at hx
  rcases hI x with ⟨h0, h1⟩ | ⟨h0, _⟩
  · by_contra hcon
    rw [not_le] at hcon
    linarith
  · exact h0

/-- Remark 4.2: a larger parameter gives fewer almost binary images. -/
theorem mono {α₁ α₂ : ℝ} (h : α₁ ≤ α₂) (hI : AlmostBinary α₂ I) : AlmostBinary α₁ I := by
  intro x
  rcases hI x with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, by linarith⟩
  · exact Or.inr ⟨by linarith, h1⟩

/-- The complemented image `1 - I` is almost binary with the same parameter. -/
theorem one_sub (hI : AlmostBinary α I) : AlmostBinary α (fun x => 1 - I x) := by
  intro x
  rcases hI x with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

end AlmostBinary

/-- The binary image of the complemented image is the complement of the binary image. -/
theorem binarize_one_sub {α : ℝ} (hα : 0 < α) {I : G → ℝ} (hI : AlmostBinary α I) :
    binarize (fun x => 1 - I x) = (binarize I)ᶜ := by
  ext x
  simp only [mem_binarize, Set.mem_compl_iff, not_lt]
  rcases hI x with ⟨_, h1⟩ | ⟨h0, _⟩
  · constructor <;> intro _ <;> linarith
  · constructor <;> intro _ <;> linarith

/-! ## Binary images seen as almost binary images -/

open Classical in
/-- The indicator image `𝟙_X` of a binary image `X`. -/
noncomputable def indicator (X : Set G) (x : G) : ℝ :=
  if x ∈ X then 1 else 0

theorem indicator_of_mem {X : Set G} {x : G} (h : x ∈ X) : indicator X x = 1 := by
  simp [indicator, h]

theorem indicator_of_notMem {X : Set G} {x : G} (h : x ∉ X) : indicator X x = 0 := by
  simp [indicator, h]

/-- Remark 4.1: a binary image is almost binary of parameter `1/2`. -/
theorem almostBinary_indicator (X : Set G) : AlmostBinary (1 / 2) (indicator X) := by
  intro x
  by_cases h : x ∈ X
  · right
    rw [indicator_of_mem h]
    constructor <;> norm_num
  · left
    rw [indicator_of_notMem h]
    constructor <;> norm_num

/-- The binary image associated to `𝟙_X` is `X`. -/
theorem binarize_indicator (X : Set G) : binarize (indicator X) = X := by
  ext x
  rw [mem_binarize]
  by_cases h : x ∈ X
  · rw [indicator_of_mem h]
    exact iff_of_true (by norm_num) h
  · rw [indicator_of_notMem h]
    exact iff_of_false (by norm_num) h

/-- An almost binary image of parameter `1/2` is the indicator of its binary image. -/
theorem AlmostBinary.eq_indicator {I : G → ℝ} (hI : AlmostBinary (1 / 2) I) :
    I = indicator (binarize I) := by
  funext x
  rcases hI x with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hx : x ∉ binarize I := by
      rw [mem_binarize, not_lt]
      linarith
    rw [indicator_of_notMem hx]
    linarith
  · have hx : x ∈ binarize I := by
      rw [mem_binarize]
      linarith
    rw [indicator_of_mem hx]
    linarith

end Bimonn
