/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Activation
public import Bimonn.BiSE
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two neurons in sequence can always be activated

Section 5.3.1 of the manuscript (BiSE neuron binarization), and the limit (4.129) of chapter 4
(label `eq:p-infty-binary`).

The manuscript argues that, for any two structuring elements `S₁` and `S₂`, a sequence of two
BiSE neurons can be activated for `S₁` and `S₂`: the first neuron is activated on binary inputs,
its output is almost binary with a parameter `α₂` that tends to `1/2` when the scaling factor
grows, and a parameter close enough to `1/2` leaves room for the second neuron
(Proposition 4.8).

* `tendsto_outputParam_atTop`, `tendsto_outputParam_atBot`: the limit of `α₂` when `|p| → ∞`.
* `exists_outputParam_gt`: `α₂` exceeds any level below `1/2` for a large enough scaling factor.
* `exists_activated_pair`: the existence of the parameters of the two neurons.
* `binarize_bise_bise`: two activated neurons in sequence, thresholded at `1/2`, give the
  composition of the two morphological operators.
* `exists_bise_bise_eq`: for any two operations and structuring elements, some sequence of two
  neurons computes their composition on every binary input.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace Bimonn

private theorem tendsto_outputParam_of_abs (ξ : SmoothThreshold) {L U b : ℝ} (hL : L < b)
    (hU : b < U) {l : Filter ℝ} (h : Tendsto (fun p : ℝ => |p|) l atTop) :
    Tendsto (fun p => outputParam ξ p L U b) l (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun p : ℝ => |p| * (U - b)) l atTop := h.atTop_mul_const (by linarith)
  have h2 : Tendsto (fun p : ℝ => |p| * (b - L)) l atTop := h.atTop_mul_const (by linarith)
  have h3 : Tendsto (fun p : ℝ => ξ (|p| * (U - b))) l (𝓝 1) := ξ.tendsto_atTop.comp h1
  have h4 : Tendsto (fun p : ℝ => ξ (|p| * (b - L))) l (𝓝 1) := ξ.tendsto_atTop.comp h2
  have h5 : Tendsto (fun p : ℝ => ξ (|p| * (L - b))) l (𝓝 0) := by
    have e : ∀ p : ℝ, ξ (|p| * (L - b)) = 1 - ξ (|p| * (b - L)) := fun p => by
      rw [← ξ.binary_odd]; congr 1; ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h4
  have h6 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h5).abs.min
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h3).abs
  unfold outputParam
  convert h6 using 2
  norm_num

/-- The limit (4.129): the almost binary parameter of the output tends to `1/2` when the scaling
factor tends to `+∞`. -/
theorem tendsto_outputParam_atTop (ξ : SmoothThreshold) {L U b : ℝ} (hL : L < b) (hU : b < U) :
    Tendsto (fun p => outputParam ξ p L U b) atTop (𝓝 (1 / 2)) := by
  exact tendsto_outputParam_of_abs ξ hL hU tendsto_abs_atTop_atTop

/-- The limit (4.129), when the scaling factor tends to `-∞`. -/
theorem tendsto_outputParam_atBot (ξ : SmoothThreshold) {L U b : ℝ} (hL : L < b) (hU : b < U) :
    Tendsto (fun p => outputParam ξ p L U b) atBot (𝓝 (1 / 2)) := by
  exact tendsto_outputParam_of_abs ξ hL hU tendsto_abs_atBot_atTop

/-- The output parameter exceeds any level below `1/2` for a large enough scaling factor. -/
theorem exists_outputParam_gt (ξ : SmoothThreshold) {L U b : ℝ} (hL : L < b) (hU : b < U)
    {c : ℝ} (hc : c < 1 / 2) : ∃ p : ℝ, 0 < p ∧ c < outputParam ξ p L U b := by
  exact (((tendsto_outputParam_atTop ξ hL hU).eventually (lt_mem_nhds hc)).and
    (eventually_gt_atTop 0)).exists.imp fun p hp => ⟨hp.2, hp.1⟩

section Existence

variable {G : Type*} [DecidableEq G]

/-- Section 5.3.1: for any two operations and structuring elements, there are parameters such
that the first neuron is activated on binary inputs, with the bias strictly between its bounds,
and the second neuron is activated for the almost binary parameter of the output of the first
one. -/
theorem exists_activated_pair (ξ : SmoothThreshold) (op₁ op₂ : Op) (Ω₁ Ω₂ : Finset G)
    {S₁ S₂ : Finset G} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) :
    ∃ (W₁ : G → ℝ) (b₁ p₁ : ℝ) (W₂ : G → ℝ) (b₂ : ℝ),
      0 < p₁ ∧
      lower op₁ W₁ Ω₁ S₁ hS₁ (1 / 2) < b₁ ∧ b₁ < upper op₁ W₁ Ω₁ S₁ hS₁ (1 / 2) ∧
      lower op₂ W₂ Ω₂ S₂ hS₂
          (outputParam ξ p₁ (lower op₁ W₁ Ω₁ S₁ hS₁ (1 / 2))
            (upper op₁ W₁ Ω₁ S₁ hS₁ (1 / 2)) b₁) ≤ b₂ ∧
      b₂ < upper op₂ W₂ Ω₂ S₂ hS₂
          (outputParam ξ p₁ (lower op₁ W₁ Ω₁ S₁ hS₁ (1 / 2))
            (upper op₁ W₁ Ω₁ S₁ hS₁ (1 / 2)) b₁) := by
  obtain ⟨W₁, b, hb1, hb2⟩ := exists_activated_half op₁ Ω₁ hS₁
  set L₁ := lower op₁ W₁ Ω₁ S₁ hS₁ (1 / 2) with hL₁
  set U₁ := upper op₁ W₁ Ω₁ S₁ hS₁ (1 / 2) with hU₁
  have hLU : L₁ < U₁ := by linarith
  have hL : L₁ < (L₁ + U₁) / 2 := by linarith
  have hU : (L₁ + U₁) / 2 < U₁ := by linarith
  have hcard : (1 : ℝ) ≤ S₂.card := by exact_mod_cast hS₂.card_pos
  have hc : ((S₂.card : ℝ) - 1) / (2 * (S₂.card + 1)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨p₁, hp₁, hcp⟩ := exists_outputParam_gt ξ hL hU hc
  have hpos := outputParam_pos ξ hL hU hp₁.ne'
  obtain ⟨W₂, b₂, hb₂1, hb₂2⟩ :=
    (exists_activated_iff op₂ hpos (outputParam_le_half ξ _ _ _ _) Ω₂ hS₂).2 hcp
  exact ⟨W₁, (L₁ + U₁) / 2, p₁, W₂, b₂, hp₁, hL, hU, hb₂1, hb₂2⟩

end Existence

section Composition

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Two activated neurons in sequence: thresholding the output at `1/2` gives the composition
of the two morphological operators applied to the thresholded input. The second neuron is
activated for the almost binary parameter of the output of the first one. -/
theorem binarize_bise_bise (ξ : SmoothThreshold) (op₁ op₂ : Op) {α₁ : ℝ} (hα₁ : 0 < α₁)
    {Ω₁ S₁ Ω₂ S₂ : Finset G} (hSΩ₁ : S₁ ⊆ Ω₁) (hS₁ : S₁.Nonempty) (hSΩ₂ : S₂ ⊆ Ω₂)
    (hS₂ : S₂.Nonempty) {W₁ W₂ : G → ℝ} {b₁ b₂ p₁ p₂ : ℝ}
    (hL₁ : lower op₁ W₁ Ω₁ S₁ hS₁ α₁ < b₁) (hU₁ : b₁ < upper op₁ W₁ Ω₁ S₁ hS₁ α₁)
    (hp₁ : 0 < p₁)
    (hL₂ : lower op₂ W₂ Ω₂ S₂ hS₂
      (outputParam ξ p₁ (lower op₁ W₁ Ω₁ S₁ hS₁ α₁) (upper op₁ W₁ Ω₁ S₁ hS₁ α₁) b₁) ≤ b₂)
    (hU₂ : b₂ < upper op₂ W₂ Ω₂ S₂ hS₂
      (outputParam ξ p₁ (lower op₁ W₁ Ω₁ S₁ hS₁ α₁) (upper op₁ W₁ Ω₁ S₁ hS₁ α₁) b₁))
    (hp₂ : 0 < p₂) {I : G → ℝ} (hI : AlmostBinary α₁ I) :
    binarize (bise ξ W₂ Ω₂ b₂ p₂ (bise ξ W₁ Ω₁ b₁ p₁ I)) =
      op₂.apply (op₁.apply (binarize I) S₁) S₂ := by
  have hpos := outputParam_pos ξ hL₁ hU₁ hp₁.ne'
  have h1 := almostBinary_bise_of_pos ξ op₁ hα₁ hSΩ₁ hS₁ hL₁ hU₁ hp₁ hI
  rw [binarize_bise ξ op₂ hpos hSΩ₂ hS₂ hL₂ hU₂ hp₂ h1,
    binarize_bise ξ op₁ hα₁ hSΩ₁ hS₁ hL₁.le hU₁ hp₁ hI]

omit [DecidableEq G] in
/-- Section 5.3.1: for any two operations and structuring elements, some sequence of two BiSE
neurons computes, after thresholding, the composition of the two morphological operators on
every binary input. -/
theorem exists_bise_bise_eq (ξ : SmoothThreshold) (op₁ op₂ : Op) {Ω₁ S₁ Ω₂ S₂ : Finset G}
    (hSΩ₁ : S₁ ⊆ Ω₁) (hS₁ : S₁.Nonempty) (hSΩ₂ : S₂ ⊆ Ω₂) (hS₂ : S₂.Nonempty) :
    ∃ (W₁ : G → ℝ) (b₁ p₁ : ℝ) (W₂ : G → ℝ) (b₂ p₂ : ℝ),
      ∀ I : G → ℝ, AlmostBinary (1 / 2) I →
        binarize (bise ξ W₂ Ω₂ b₂ p₂ (bise ξ W₁ Ω₁ b₁ p₁ I)) =
          op₂.apply (op₁.apply (binarize I) S₁) S₂ := by
  classical
  obtain ⟨W₁, b₁, p₁, W₂, b₂, hp₁, hL₁, hU₁, hL₂, hU₂⟩ :=
    exists_activated_pair ξ op₁ op₂ Ω₁ Ω₂ hS₁ hS₂
  exact ⟨W₁, b₁, p₁, W₂, b₂, 1, fun I hI =>
    binarize_bise_bise ξ op₁ op₂ (by norm_num) hSΩ₁ hS₁ hSΩ₂ hS₂ hL₁ hU₁ hp₁ hL₂ hU₂ one_pos hI⟩

end Composition

end Bimonn
