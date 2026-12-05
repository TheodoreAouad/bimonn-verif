/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Reparametrization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Projected reparametrization

Definition 4.10 and Algorithm 1 of section 4.2.4 of the manuscript (projected reparametrization,
PR): after the gradient update, the bias `B = f⁺(β)` is projected on
`C_b = [(w₁ + w₂)/2, ∑ W - w₁/2]` (with `w₁ ≤ w₂` the two smallest weights) and the parameter is
set to `β = (f⁺)⁻¹(B)`.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

/-- Projection of a real number on the interval `[lo, hi]`. -/
def clamp (lo hi B : ℝ) : ℝ := max lo (min B hi)

/-- The projection lies in the interval. -/
theorem clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (B : ℝ) : lo ≤ clamp lo hi B ∧ clamp lo hi B ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- The projection fixes the points of the interval. -/
theorem clamp_eq_self {lo hi B : ℝ} (h₁ : lo ≤ B) (h₂ : B ≤ hi) : clamp lo hi B = B := by
  simp [clamp, h₁, h₂]

/-- The projection is idempotent. -/
theorem clamp_idem {lo hi : ℝ} (h : lo ≤ hi) (B : ℝ) :
    clamp lo hi (clamp lo hi B) = clamp lo hi B :=
  clamp_eq_self (clamp_mem h B).1 (clamp_mem h B).2

/-- `clamp` is the metric projection: it is the closest point of the interval. -/
theorem abs_sub_clamp_le {lo hi : ℝ} (h : lo ≤ hi) (B : ℝ) {c : ℝ} (hc₁ : lo ≤ c)
    (hc₂ : c ≤ hi) : |B - clamp lo hi B| ≤ |B - c| := by
  rcases lt_or_ge B lo with hB | hB
  · have : clamp lo hi B = lo := by simp [clamp, hB.le]
    rw [this, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  rcases le_or_gt B hi with hB' | hB'
  · rw [clamp_eq_self hB hB']
    simp
  · have : clamp lo hi B = hi := by simp [clamp, hB'.le, h]
    rw [this, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith

/-- The bias of the PRR reparametrization is a `clamp`. -/
theorem clampBias_eq_clamp {G : Type*} (W : G → ℝ) (Ω : Finset G) (hΩ : Ω.Nonempty) (β : ℝ) :
    clampBias W Ω hΩ β = clamp (Ω.inf' hΩ W) (∑ k ∈ Ω, W k) (softplus β) :=
  rfl

/-- The inverse of the softplus function on the positive reals. -/
def softplusInv (y : ℝ) : ℝ := Real.log (Real.exp y - 1)

/-- The softplus function is a right inverse of `softplusInv` on the positive reals. -/
theorem softplus_softplusInv {y : ℝ} (hy : 0 < y) : softplus (softplusInv y) = y := by
  have h : 0 < Real.exp y - 1 := by linarith [Real.one_lt_exp_iff.2 hy]
  unfold softplus softplusInv
  rw [Real.exp_log h]
  simp

/-- The softplus function is a left inverse of `softplusInv`. -/
theorem softplusInv_softplus (x : ℝ) : softplusInv (softplus x) = x := by
  have h : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  unfold softplus softplusInv
  rw [Real.exp_log h]
  simp

/-- Lower end of `C_b`. -/
def prLower (w₁ w₂ : ℝ) : ℝ := (w₁ + w₂) / 2

/-- Upper end of `C_b`. -/
def prUpper (w₁ s : ℝ) : ℝ := s - w₁ / 2

/-- The projection step of the PR algorithm on the bias parameter:
`β ↦ (f⁺)⁻¹ (Proj_{C_b} (f⁺ β))`. -/
def prStep (w₁ w₂ s β : ℝ) : ℝ :=
  softplusInv (clamp (prLower w₁ w₂) (prUpper w₁ s) (softplus β))

/-- `C_b` is not empty as soon as there are two distinct nonnegative weights. -/
theorem prLower_le_prUpper {G : Type*} {W : G → ℝ} {Ω : Finset G}
    (hW : ∀ k ∈ Ω, 0 ≤ W k) {j₁ j₂ : G} (h₁ : j₁ ∈ Ω) (h₂ : j₂ ∈ Ω) (hne : j₁ ≠ j₂) :
    prLower (W j₁) (W j₂) ≤ prUpper (W j₁) (∑ k ∈ Ω, W k) := by
  classical
  have hsub : ({j₁, j₂} : Finset G) ⊆ Ω := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h₁
    · rw [Finset.mem_singleton.1 hy]; exact h₂
  have hpair : ∑ y ∈ ({j₁, j₂} : Finset G), W y ≤ ∑ y ∈ Ω, W y :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hW k hk
  rw [Finset.sum_pair hne] at hpair
  have := hW j₂ h₂
  unfold prLower prUpper
  linarith

/-- After the projection step, the bias lies in `C_b`. -/
theorem softplus_prStep_mem {w₁ w₂ s : ℝ} (hlo : 0 < prLower w₁ w₂)
    (h : prLower w₁ w₂ ≤ prUpper w₁ s) (β : ℝ) :
    prLower w₁ w₂ ≤ softplus (prStep w₁ w₂ s β) ∧ softplus (prStep w₁ w₂ s β) ≤ prUpper w₁ s := by
  have hm := clamp_mem h (softplus β)
  have hpos : 0 < clamp (prLower w₁ w₂) (prUpper w₁ s) (softplus β) := lt_of_lt_of_le hlo hm.1
  unfold prStep
  rw [softplus_softplusInv hpos]
  exact hm

/-- The projection step does nothing when the bias is already in `C_b`. -/
theorem prStep_eq_self {w₁ w₂ s β : ℝ} (h₁ : prLower w₁ w₂ ≤ softplus β)
    (h₂ : softplus β ≤ prUpper w₁ s) : prStep w₁ w₂ s β = β := by
  unfold prStep
  rw [clamp_eq_self h₁ h₂, softplusInv_softplus]

/-- The lower end of `C_b` is at least the smallest weight. -/
theorem le_prLower {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) : w₁ ≤ prLower w₁ w₂ := by
  unfold prLower
  linarith

/-- `C_b` is not symmetric under the duality `b ↦ s - b`: the mirror of its upper end is below
its lower end. -/
theorem dual_prUpper_lt_prLower {w₁ w₂ s : ℝ} (h : 0 < w₁) (h' : w₁ ≤ w₂) :
    s - prUpper w₁ s < prLower w₁ w₂ := by
  unfold prLower prUpper
  linarith

/-- After the projection step, the neuron is never activated for the dilation by its whole
support. -/
theorem not_activated_full_dilation_prStep {G : Type*} [DecidableEq G] {α : ℝ} (hα : 0 < α)
    (hα' : α ≤ 1 / 2) {W : G → ℝ} {Ω : Finset G} (hΩ : Ω.Nonempty) {w₂ : ℝ}
    (hw₁ : 0 < Ω.inf' hΩ W) (hw₂ : Ω.inf' hΩ W ≤ w₂)
    (h : prLower (Ω.inf' hΩ W) w₂ ≤ prUpper (Ω.inf' hΩ W) (∑ k ∈ Ω, W k)) (β : ℝ) :
    ¬ (lower Op.dil W Ω Ω hΩ α ≤ softplus (prStep (Ω.inf' hΩ W) w₂ (∑ k ∈ Ω, W k) β) ∧
      softplus (prStep (Ω.inf' hΩ W) w₂ (∑ k ∈ Ω, W k) β) < upper Op.dil W Ω Ω hΩ α) := by
  have hlo : 0 < prLower (Ω.inf' hΩ W) w₂ := by unfold prLower; linarith
  have hmem := (softplus_prStep_mem hlo h β).1
  exact not_activated_full_dilation_of_inf_le hα hα' hΩ
    ((le_prLower hw₂).trans hmem)

end Bimonn
