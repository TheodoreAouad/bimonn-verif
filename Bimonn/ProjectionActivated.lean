/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.ActivatedSet

/-!
# Projection on the activated set with nonnegative weights

Section 5.2.1 of the manuscript, Proposition 5.4 (chapter 5, label
`prop:non-negative-weights-bias-proj`).

Two problems are compared, both in the binary case `α = 1/2`, with the squared Euclidean distance
`sqDist` on the parameters `(W, b)` (weights read on `Ω`) to a point `q` with nonnegative weights:

* the projection on the closed activated set `activatedSet op Ω S hS (1 / 2)`;
* the same objective on `posActivatedSet op Ω S`, the set with linear constraints.

The first claim is that a closest activated point has nonnegative weights
(`nonneg_of_isMin_activatedSet`); the second one is that both problems have the same solutions
(`isMin_activatedSet_iff`).

Existence and uniqueness of the projection are not formalized here.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open Finset

namespace Bimonn

variable {G : Type*} [DecidableEq G]

/-- Squared Euclidean distance on the parameters `(W, b)`, the weights being read on `Ω`. -/
def sqDist (Ω : Finset G) (p q : (G → ℝ) × ℝ) : ℝ :=
  ∑ i ∈ Ω, (p.1 i - q.1 i) ^ 2 + (p.2 - q.2) ^ 2

/-- Replace the weights by their positive part. -/
def posPart (p : (G → ℝ) × ℝ) : (G → ℝ) × ℝ := (fun k => max (p.1 k) 0, p.2)

/-- The constraint sets with linear constraints of the two reparametrized problems. -/
def posActivatedSet (op : Op) (Ω S : Finset G) : Set ((G → ℝ) × ℝ) :=
  match op with
  | .dil => {p | ∑ k ∈ Ω \ S, p.1 k ≤ p.2 ∧ (∀ s ∈ S, p.2 ≤ p.1 s) ∧ ∀ k ∈ Ω \ S, 0 ≤ p.1 k}
  | .ero => {p | p.2 ≤ ∑ s ∈ S, p.1 s ∧ (∀ s ∈ S, ∑ i ∈ Ω, p.1 i - p.1 s ≤ p.2) ∧
      ∀ k ∈ Ω \ S, 0 ≤ p.1 k}

private theorem sum_sdiff_add (f : G → ℝ) {Ω S : Finset G} (hSΩ : S ⊆ Ω) :
    ∑ k ∈ Ω \ S, f k + ∑ s ∈ S, f s = ∑ k ∈ Ω, f k :=
  Finset.sum_sdiff hSΩ

private theorem pos_ero_iff {Ω S : Finset G} (hSΩ : S ⊆ Ω) (W : G → ℝ) (b : ℝ) :
    (W, b) ∈ posActivatedSet Op.ero Ω S ↔
      (W, ∑ k ∈ Ω, W k - b) ∈ posActivatedSet Op.dil Ω S := by
  have h := sum_sdiff_add W hSΩ
  simp only [posActivatedSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, fun s hs => ?_, h3⟩
    have := h2 s hs
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, fun s hs => ?_, h3⟩
    have := h2 s hs
    linarith

private theorem nonneg_dil {Ω S : Finset G} {p : (G → ℝ) × ℝ}
    (h : p ∈ posActivatedSet Op.dil Ω S) : ∀ k ∈ Ω, 0 ≤ p.1 k := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : 0 ≤ p.2 := le_trans (Finset.sum_nonneg h3) h1
  intro k hk
  by_cases hkS : k ∈ S
  · exact le_trans hb (h2 k hkS)
  · exact h3 k (Finset.mem_sdiff.2 ⟨hk, hkS⟩)

theorem nonneg_of_mem_posActivatedSet (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    {p : (G → ℝ) × ℝ} (h : p ∈ posActivatedSet op Ω S) : ∀ k ∈ Ω, 0 ≤ p.1 k := by
  cases op with
  | dil => exact nonneg_dil h
  | ero =>
    obtain ⟨W, b⟩ := p
    exact nonneg_dil (p := (W, ∑ k ∈ Ω, W k - b)) ((pos_ero_iff hSΩ W b).1 h)

private theorem subset_dil {Ω S : Finset G} (hS : S.Nonempty)
    {p : (G → ℝ) × ℝ} (h : p ∈ posActivatedSet Op.dil Ω S) :
    p ∈ activatedSet Op.dil Ω S hS (1 / 2) := by
  have hn := nonneg_dil h
  obtain ⟨h1, h2, h3⟩ := h
  have hW : ∀ k ∈ Ω \ S, max (p.1 k) 0 = p.1 k := fun k hk => max_eq_left (h3 k hk)
  have hm : ∑ k ∈ Ω, min (p.1 k) 0 = 0 :=
    Finset.sum_eq_zero fun k hk => min_eq_right (hn k hk)
  refine ⟨?_, ?_⟩
  · change lowerDil p.1 Ω S (1 / 2) ≤ p.2
    unfold lowerDil
    rw [Finset.sum_congr rfl hW]
    linarith
  · change p.2 ≤ upperDil p.1 Ω S hS (1 / 2)
    unfold upperDil
    rw [hm]
    have : p.2 ≤ S.inf' hS p.1 := (Finset.le_inf'_iff hS p.1).2 h2
    linarith

private theorem ofnonneg_dil {Ω S : Finset G} (hS : S.Nonempty) {p : (G → ℝ) × ℝ}
    (h : p ∈ activatedSet Op.dil Ω S hS (1 / 2)) (hW : ∀ k ∈ Ω, 0 ≤ p.1 k) :
    p ∈ posActivatedSet Op.dil Ω S := by
  obtain ⟨h1, h2⟩ := h
  have h1' : lowerDil p.1 Ω S (1 / 2) ≤ p.2 := h1
  have h2' : p.2 ≤ upperDil p.1 Ω S hS (1 / 2) := h2
  have hmax : ∀ k ∈ Ω \ S, max (p.1 k) 0 = p.1 k := fun k hk =>
    max_eq_left (hW k (Finset.mem_sdiff.1 hk).1)
  have hm : ∑ k ∈ Ω, min (p.1 k) 0 = 0 :=
    Finset.sum_eq_zero fun k hk => min_eq_right (hW k hk)
  unfold lowerDil at h1'
  unfold upperDil at h2'
  rw [Finset.sum_congr rfl hmax] at h1'
  rw [hm] at h2'
  refine ⟨by linarith, fun s hs => ?_, fun k hk => hW k (Finset.mem_sdiff.1 hk).1⟩
  have := Finset.inf'_le p.1 hs
  linarith

theorem posActivatedSet_subset (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) :
    posActivatedSet op Ω S ⊆ activatedSet op Ω S hS (1 / 2) := by
  intro p hp
  cases op with
  | dil => exact subset_dil hS hp
  | ero =>
    obtain ⟨W, b⟩ := p
    exact (mem_activatedSet_ero_iff W b Ω S hS (1 / 2)).2
      (subset_dil hS ((pos_ero_iff hSΩ W b).1 hp))

theorem mem_posActivatedSet_of_nonneg (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {p : (G → ℝ) × ℝ} (h : p ∈ activatedSet op Ω S hS (1 / 2))
    (hW : ∀ k ∈ Ω, 0 ≤ p.1 k) : p ∈ posActivatedSet op Ω S := by
  cases op with
  | dil => exact ofnonneg_dil hS h hW
  | ero =>
    obtain ⟨W, b⟩ := p
    exact (pos_ero_iff hSΩ W b).2
      (ofnonneg_dil hS ((mem_activatedSet_ero_iff W b Ω S hS (1 / 2)).1 h) hW)

private theorem posPart_dil {Ω S : Finset G} (hS : S.Nonempty) {p : (G → ℝ) × ℝ}
    (h : p ∈ activatedSet Op.dil Ω S hS (1 / 2)) : posPart p ∈ posActivatedSet Op.dil Ω S := by
  obtain ⟨h1, h2⟩ := h
  have h1' : lowerDil p.1 Ω S (1 / 2) ≤ p.2 := h1
  have h2' : p.2 ≤ upperDil p.1 Ω S hS (1 / 2) := h2
  unfold lowerDil at h1'
  unfold upperDil at h2'
  have hm : ∑ k ∈ Ω, min (p.1 k) 0 ≤ 0 :=
    Finset.sum_nonpos fun k _ => min_le_right _ _
  refine ⟨by simp only [posPart]; linarith, fun s hs => ?_, fun k _ => ?_⟩
  · have h3 := Finset.inf'_le p.1 hs
    have h4 : p.1 s ≤ max (p.1 s) 0 := le_max_left _ _
    change p.2 ≤ max (p.1 s) 0
    linarith
  · exact le_max_right _ _

theorem posPart_mem_posActivatedSet (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {p : (G → ℝ) × ℝ} (h : p ∈ activatedSet op Ω S hS (1 / 2)) :
    posPart p ∈ posActivatedSet op Ω S := by
  cases op with
  | dil => exact posPart_dil hS h
  | ero =>
    obtain ⟨h1, h2⟩ := h
    have h1' : ∑ k ∈ Ω, p.1 k - upperDil p.1 Ω S hS (1 / 2) ≤ p.2 := h1
    have h2' : p.2 ≤ ∑ k ∈ Ω, p.1 k - lowerDil p.1 Ω S (1 / 2) := h2
    unfold upperDil at h1'
    unfold lowerDil at h2'
    have hdec := sum_eq_sum_max_add_sum_min p.1 Ω
    have hsd := sum_sdiff_add p.1 hSΩ
    have hle : ∑ k ∈ Ω \ S, p.1 k ≤ ∑ k ∈ Ω \ S, max (p.1 k) 0 :=
      Finset.sum_le_sum fun k _ => le_max_left _ _
    have hle2 : ∑ s ∈ S, p.1 s ≤ ∑ s ∈ S, max (p.1 s) 0 :=
      Finset.sum_le_sum fun k _ => le_max_left _ _
    refine ⟨?_, fun s hs => ?_, fun k _ => le_max_right _ _⟩
    · change p.2 ≤ ∑ s ∈ S, max (p.1 s) 0
      linarith
    · have h3 := Finset.inf'_le p.1 hs
      have h4 : p.1 s ≤ max (p.1 s) 0 := le_max_left _ _
      change ∑ i ∈ Ω, max (p.1 i) 0 - max (p.1 s) 0 ≤ p.2
      linarith

omit [DecidableEq G] in
private theorem sq_term_le {w v : ℝ} (hv : 0 ≤ v) : (max w 0 - v) ^ 2 ≤ (w - v) ^ 2 := by
  rcases le_total 0 w with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]
    nlinarith

omit [DecidableEq G] in
theorem sqDist_posPart_le {Ω : Finset G} {q : (G → ℝ) × ℝ} (hq : ∀ k ∈ Ω, 0 ≤ q.1 k)
    (p : (G → ℝ) × ℝ) : sqDist Ω (posPart p) q ≤ sqDist Ω p q := by
  unfold sqDist
  have : ∑ i ∈ Ω, ((posPart p).1 i - q.1 i) ^ 2 ≤ ∑ i ∈ Ω, (p.1 i - q.1 i) ^ 2 :=
    Finset.sum_le_sum fun k hk => sq_term_le (hq k hk)
  have h2 : (posPart p).2 = p.2 := rfl
  rw [h2]
  linarith

omit [DecidableEq G] in
theorem sqDist_posPart_lt {Ω : Finset G} {q : (G → ℝ) × ℝ} (hq : ∀ k ∈ Ω, 0 ≤ q.1 k)
    {p : (G → ℝ) × ℝ} {k : G} (hk : k ∈ Ω) (hneg : p.1 k < 0) :
    sqDist Ω (posPart p) q < sqDist Ω p q := by
  unfold sqDist
  have : ∑ i ∈ Ω, ((posPart p).1 i - q.1 i) ^ 2 < ∑ i ∈ Ω, (p.1 i - q.1 i) ^ 2 := by
    refine Finset.sum_lt_sum (fun i hi => sq_term_le (hq i hi)) ⟨k, hk, ?_⟩
    have hv := hq k hk
    change (max (p.1 k) 0 - q.1 k) ^ 2 < (p.1 k - q.1 k) ^ 2
    rw [max_eq_right hneg.le]
    nlinarith
  have h2 : (posPart p).2 = p.2 := rfl
  rw [h2]
  linarith

/-- Proposition 5.4, first claim: a closest activated point to nonnegative weights has
nonnegative weights. -/
theorem nonneg_of_isMin_activatedSet (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {q : (G → ℝ) × ℝ} (hq : ∀ k ∈ Ω, 0 ≤ q.1 k) {p : (G → ℝ) × ℝ}
    (hp : p ∈ activatedSet op Ω S hS (1 / 2))
    (hmin : ∀ p' ∈ activatedSet op Ω S hS (1 / 2), sqDist Ω p q ≤ sqDist Ω p' q) :
    ∀ k ∈ Ω, 0 ≤ p.1 k := by
  intro k hk
  by_contra hneg
  rw [not_le] at hneg
  have hmem := posActivatedSet_subset op hSΩ hS (posPart_mem_posActivatedSet op hSΩ hS hp)
  have h1 := hmin _ hmem
  have h2 := sqDist_posPart_lt hq hk hneg
  linarith

/-- Proposition 5.4, second claim: the projection problem on the activated set and the problem
with linear constraints have the same solutions. -/
theorem isMin_activatedSet_iff (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {q : (G → ℝ) × ℝ} (hq : ∀ k ∈ Ω, 0 ≤ q.1 k) (p : (G → ℝ) × ℝ) :
    (p ∈ activatedSet op Ω S hS (1 / 2) ∧
        ∀ p' ∈ activatedSet op Ω S hS (1 / 2), sqDist Ω p q ≤ sqDist Ω p' q) ↔
      (p ∈ posActivatedSet op Ω S ∧
        ∀ p' ∈ posActivatedSet op Ω S, sqDist Ω p q ≤ sqDist Ω p' q) := by
  constructor
  · rintro ⟨hp, hmin⟩
    exact ⟨mem_posActivatedSet_of_nonneg op hSΩ hS hp
      (nonneg_of_isMin_activatedSet op hSΩ hS hq hp hmin),
      fun p' hp' => hmin p' (posActivatedSet_subset op hSΩ hS hp')⟩
  · rintro ⟨hp, hmin⟩
    refine ⟨posActivatedSet_subset op hSΩ hS hp, fun p' hp' => ?_⟩
    have h1 := hmin _ (posPart_mem_posActivatedSet op hSΩ hS hp')
    have h2 := sqDist_posPart_le hq p'
    linarith

end Bimonn
