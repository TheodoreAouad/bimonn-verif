/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.Bounds
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Lattice

/-!
# The set of activated parameters

Section 5.2.1 of the manuscript, Proposition 5.3 (chapter 5, label `prop:activated-set-convex`):
the set of activated parameters `(W, b)` for `(α, S, ⋄)` is a nonempty closed convex set.

The set formalized here is the closed version of the activated set: both activation inequalities
are large, `L⋄(W, S, α) ≤ b ≤ U⋄(W, S, α)`. The manuscript proves convexity for every
`α ∈ ]0, 1/2]`; here convexity is stated for `0 ≤ α ≤ 1/2`.

## Main results

* `lowerDil_convex`, `upperDil_concave`: `L⊕` is convex and `U⊕` is concave in `W`.
* `mem_activatedSet_ero_iff`: the erosion is the dilation at the dual bias `∑ W - b`.
* `convex_activatedSet`, `isClosed_activatedSet`, `activatedSet_nonempty`.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*}

/-- `U⊕` is concave in the weights. -/
theorem upperDil_concave {α : ℝ} (hα : 0 ≤ α) (H K : G → ℝ) (Ω S : Finset G) (hS : S.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * upperDil H Ω S hS α + (1 - t) * upperDil K Ω S hS α ≤
      upperDil (fun k => t * H k + (1 - t) * K k) Ω S hS α := by
  have ht1 : 0 ≤ 1 - t := by linarith
  have hc : 0 ≤ 1 / 2 + α := by linarith
  have hinf : t * S.inf' hS H + (1 - t) * S.inf' hS K ≤
      S.inf' hS (fun k => t * H k + (1 - t) * K k) := by
    apply Finset.le_inf'
    intro s hs
    have h1 := Finset.inf'_le H hs
    have h2 := Finset.inf'_le K hs
    nlinarith [mul_le_mul_of_nonneg_left h1 ht, mul_le_mul_of_nonneg_left h2 ht1]
  have hsum : t * ∑ k ∈ Ω, min (H k) 0 + (1 - t) * ∑ k ∈ Ω, min (K k) 0 ≤
      ∑ k ∈ Ω, min (t * H k + (1 - t) * K k) 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (H k) 0) ht,
        mul_le_mul_of_nonneg_left (min_le_left (K k) 0) ht1]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (H k) 0) ht,
        mul_le_mul_of_nonneg_left (min_le_right (K k) 0) ht1]
  unfold upperDil
  nlinarith [mul_le_mul_of_nonneg_left hinf hc]

variable [DecidableEq G]

/-- The closed set of activated parameters `(W, b)` for `(α, S, ⋄)`: both inequalities
`L⋄ ≤ b ≤ U⋄` are large. -/
def activatedSet (op : Op) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    Set ((G → ℝ) × ℝ) :=
  {p | lower op p.1 Ω S hS α ≤ p.2 ∧ p.2 ≤ upper op p.1 Ω S hS α}

theorem mem_activatedSet {op : Op} {Ω S : Finset G} {hS : S.Nonempty} {α : ℝ}
    {p : (G → ℝ) × ℝ} :
    p ∈ activatedSet op Ω S hS α ↔
      lower op p.1 Ω S hS α ≤ p.2 ∧ p.2 ≤ upper op p.1 Ω S hS α := Iff.rfl

omit [DecidableEq G] in
private theorem sum_max_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (H K : G → ℝ) (A : Finset G) :
    ∑ k ∈ A, max (t * H k + (1 - t) * K k) 0 ≤
      t * ∑ k ∈ A, max (H k) 0 + (1 - t) * ∑ k ∈ A, max (K k) 0 := by
  have ht1 : 0 ≤ 1 - t := by linarith
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (H k) 0) ht,
      mul_le_mul_of_nonneg_left (le_max_left (K k) 0) ht1]
  · nlinarith [mul_nonneg ht (le_max_right (H k) 0), mul_nonneg ht1 (le_max_right (K k) 0)]

/-- `L⊕` is convex in the weights. -/
theorem lowerDil_convex {α : ℝ} (hα' : α ≤ 1 / 2) (H K : G → ℝ) (Ω S : Finset G) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    lowerDil (fun k => t * H k + (1 - t) * K k) Ω S α ≤
      t * lowerDil H Ω S α + (1 - t) * lowerDil K Ω S α := by
  have hc : 0 ≤ 1 / 2 - α := by linarith
  have h1 := sum_max_le ht ht' H K (Ω \ S)
  have h2 := sum_max_le ht ht' H K S
  unfold lowerDil
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- Duality: `(W, b)` is in the erosion set exactly when `(W, ∑ W - b)` is in the dilation
set. -/
theorem mem_activatedSet_ero_iff (W : G → ℝ) (b : ℝ) (Ω S : Finset G) (hS : S.Nonempty)
    (α : ℝ) :
    (W, b) ∈ activatedSet Op.ero Ω S hS α ↔
      (W, ∑ k ∈ Ω, W k - b) ∈ activatedSet Op.dil Ω S hS α := by
  simp only [mem_activatedSet, lower, upper, lowerEro, upperEro]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

private theorem convex_dil {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) (Ω S : Finset G)
    (hS : S.Nonempty) : Convex ℝ (activatedSet Op.dil Ω S hS α) := by
  intro p hp q hq a c ha hc hac
  have hc' : c = 1 - a := by linarith
  subst hc'
  have ha' : a ≤ 1 := by linarith
  have hfun : (a • p + (1 - a) • q).1 = fun k => a * p.1 k + (1 - a) * q.1 k := by
    funext k
    simp
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  simp only [lower, upper] at hp1 hp2 hq1 hq2
  change lowerDil (a • p + (1 - a) • q).1 Ω S α ≤ (a • p + (1 - a) • q).2 ∧
    (a • p + (1 - a) • q).2 ≤ upperDil (a • p + (1 - a) • q).1 Ω S hS α
  rw [hfun]
  have h2 : (a • p + (1 - a) • q).2 = a * p.2 + (1 - a) * q.2 := by simp
  rw [h2]
  have e1 := lowerDil_convex hα' p.1 q.1 Ω S ha ha'
  have e2 := upperDil_concave hα p.1 q.1 Ω S hS ha ha'
  have ha1 : 0 ≤ 1 - a := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hp1 ha, mul_le_mul_of_nonneg_left hq1 ha1]
  · nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 ha1]

/-- Proposition 5.3, convexity. -/
theorem convex_activatedSet (op : Op) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) (Ω S : Finset G)
    (hS : S.Nonempty) : Convex ℝ (activatedSet op Ω S hS α) := by
  cases op with
  | dil => exact convex_dil hα hα' Ω S hS
  | ero =>
    intro p hp q hq a c ha hc hac
    have hD := convex_dil hα hα' Ω S hS
    have hp' : (p.1, ∑ k ∈ Ω, p.1 k - p.2) ∈ activatedSet Op.dil Ω S hS α :=
      (mem_activatedSet_ero_iff p.1 p.2 Ω S hS α).1 hp
    have hq' : (q.1, ∑ k ∈ Ω, q.1 k - q.2) ∈ activatedSet Op.dil Ω S hS α :=
      (mem_activatedSet_ero_iff q.1 q.2 Ω S hS α).1 hq
    have key := hD hp' hq' ha hc hac
    have hpt : (a • p + c • q) = ((a • p + c • q).1, (a • p + c • q).2) := rfl
    rw [hpt, mem_activatedSet_ero_iff]
    convert key using 1
    refine Prod.ext rfl ?_
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private theorem continuous_lowerDil (Ω S : Finset G) (α : ℝ) :
    Continuous fun W : G → ℝ => lowerDil W Ω S α := by
  unfold lowerDil
  fun_prop

omit [DecidableEq G] in
private theorem continuous_upperDil (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    Continuous fun W : G → ℝ => upperDil W Ω S hS α := by
  unfold upperDil
  have : Continuous fun W : G → ℝ => S.inf' hS W :=
    Continuous.finset_inf'_apply hS fun i _ => continuous_apply i
  fun_prop

/-- Proposition 5.3, closedness (this is why both inequalities are large). -/
theorem isClosed_activatedSet (op : Op) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    IsClosed (activatedSet op Ω S hS α) := by
  have hL : Continuous fun p : (G → ℝ) × ℝ => lower op p.1 Ω S hS α := by
    cases op with
    | dil => exact (continuous_lowerDil Ω S α).comp continuous_fst
    | ero =>
      simp only [lower, lowerEro]
      exact Continuous.sub (by fun_prop : Continuous fun p : (G → ℝ) × ℝ => ∑ k ∈ Ω, p.1 k)
        ((continuous_upperDil Ω S hS α).comp continuous_fst)
  have hU : Continuous fun p : (G → ℝ) × ℝ => upper op p.1 Ω S hS α := by
    cases op with
    | dil => exact (continuous_upperDil Ω S hS α).comp continuous_fst
    | ero =>
      simp only [upper, upperEro]
      exact Continuous.sub (by fun_prop : Continuous fun p : (G → ℝ) × ℝ => ∑ k ∈ Ω, p.1 k)
        ((continuous_lowerDil Ω S α).comp continuous_fst)
  exact (isClosed_le hL continuous_snd).inter (isClosed_le continuous_snd hU)

/-- Proposition 5.3, nonemptiness: the zero weights with the zero bias always belong to the
closed set. For a point activated with strict inequalities at `α = 1/2`, see
`Bimonn.exists_activated_half`. -/
theorem activatedSet_nonempty (op : Op) (Ω S : Finset G) (hS : S.Nonempty) (α : ℝ) :
    (activatedSet op Ω S hS α).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  cases op <;>
    simp [mem_activatedSet, lower, upper, lowerDil, upperDil, lowerEro, upperEro]

end Bimonn
