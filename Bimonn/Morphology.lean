/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Convolution, binary dilation and binary erosion

Basic objects of chapter 2 of the manuscript (Definitions 2.3 and 2.11).

## Modelling choices

* The pixel grid is any additive commutative group `G` (for the manuscript, `G = ℤ ^ d`).
* An image is a function `I : G → ℝ` defined on the **whole** grid: the image support is the
  whole space, so there is no border and no padding.
* A binary image is a set `X : Set G`.
* The weights are a function `W : G → ℝ` together with a finite support `Ω : Finset G`
  (`Ω` is `Ω_S` in the manuscript). Only the values of `W` on `Ω` matter.
* A structuring element is a finite set `S : Finset G`.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Bimonn

variable {G : Type*} [AddCommGroup G]

/-- Convolution of the image `I` by the weights `W` of finite support `Ω`:
`(I ⋆ W)(x) = ∑ k ∈ Ω, I (x - k) * W k`. -/
def conv (I : G → ℝ) (W : G → ℝ) (Ω : Finset G) (x : G) : ℝ :=
  ∑ k ∈ Ω, I (x - k) * W k

/-- Binary dilation `X ⊕ S`: the pixels `x` such that `x - s ∈ X` for some `s ∈ S`. -/
def dilation (X : Set G) (S : Finset G) : Set G :=
  {x | ∃ s ∈ S, x - s ∈ X}

/-- Binary erosion `X ⊖ S`: the pixels `x` such that `x - s ∈ X` for all `s ∈ S`. -/
def erosion (X : Set G) (S : Finset G) : Set G :=
  {x | ∀ s ∈ S, x - s ∈ X}

theorem mem_dilation {X : Set G} {S : Finset G} {x : G} :
    x ∈ dilation X S ↔ ∃ s ∈ S, x - s ∈ X :=
  Iff.rfl

theorem mem_erosion {X : Set G} {S : Finset G} {x : G} :
    x ∈ erosion X S ↔ ∀ s ∈ S, x - s ∈ X :=
  Iff.rfl

/-- The dilation is the Minkowski sum of Mathlib: `X ⊕ S = X + S`. -/
theorem dilation_eq_add (X : Set G) (S : Finset G) : dilation X S = X + (S : Set G) := by
  ext x
  simp only [mem_dilation, Set.mem_add, Finset.mem_coe]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨x - s, hx, s, hs, sub_add_cancel x s⟩
  · rintro ⟨y, hy, s, hs, rfl⟩
    exact ⟨s, hs, by rwa [add_sub_cancel_right]⟩

/-- The dilation is the union of the translates of `X` by the elements of `S`
(the definition of the manuscript). -/
theorem dilation_eq_iUnion (X : Set G) (S : Finset G) :
    dilation X S = ⋃ s ∈ S, (fun x => x + s) '' X := by
  ext x
  simp only [mem_dilation, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, x - s, hx, sub_add_cancel x s⟩
  · rintro ⟨s, hs, y, hy, rfl⟩
    exact ⟨s, hs, by rwa [add_sub_cancel_right]⟩

/-- Duality between erosion and dilation: `X ⊖ S = (Xᶜ ⊕ S)ᶜ`. -/
theorem erosion_eq_compl_dilation_compl (X : Set G) (S : Finset G) :
    erosion X S = (dilation Xᶜ S)ᶜ := by
  ext x
  simp only [mem_erosion, mem_dilation, Set.mem_compl_iff, not_exists, not_and, not_not]

/-- Duality between dilation and erosion: `X ⊕ S = (Xᶜ ⊖ S)ᶜ`. -/
theorem dilation_eq_compl_erosion_compl (X : Set G) (S : Finset G) :
    dilation X S = (erosion Xᶜ S)ᶜ := by
  rw [erosion_eq_compl_dilation_compl, compl_compl, compl_compl]

/-- The dilation is increasing in the image. -/
theorem dilation_mono {X Y : Set G} (h : X ⊆ Y) (S : Finset G) : dilation X S ⊆ dilation Y S := by
  rintro x ⟨s, hs, hx⟩
  exact ⟨s, hs, h hx⟩

/-- The erosion is increasing in the image. -/
theorem erosion_mono {X Y : Set G} (h : X ⊆ Y) (S : Finset G) : erosion X S ⊆ erosion Y S := by
  intro x hx s hs
  exact h (hx s hs)

/-- Convolution of the complemented image `1 - I`. -/
theorem conv_one_sub (I W : G → ℝ) (Ω : Finset G) (x : G) :
    conv (fun y => 1 - I y) W Ω x = ∑ k ∈ Ω, W k - conv I W Ω x := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Bimonn
