/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.ProjectionActivated

/-!
# The closest activated set is found among the thresholded sets

Section 5.2.1 of the manuscript, Proposition 5.5 (chapter 5, label
`prop:projection-activated-thresholded`) and its Lemma 5.1 (label `lemma:ineq`).

The question: given a target `q = (Ŵ, b̂)`, which structuring element `S` and which operation
give the closest activated set? The proposition reduces the search from all the subsets of the
support to the sets obtained by thresholding the target weights.

The main result here is an exchange statement (`exists_topSet_sqDist_le`): any activated point for
`S` can be rearranged, without increasing its distance to the target, into an activated point for
a set `T` of the same size made of the largest keys, where the key `κ` is any function that never
orders two positions against the target weights.

* With `κ` injective on the support, `T` is a thresholded set of `κ`
  (`exists_thresholdSet_sqDist_le`). This is the statement with ties broken by an arbitrary rule.
* When the target weights are pairwise different, `κ = Ŵ` gives the printed statement
  (`exists_thresholdSet_sqDist_le_of_injOn`, `exists_thresholdSet_isMin`).
* When two target weights are equal, the printed statement fails
  (`threshold_fails_with_ties`): with three weights equal to `1` and a bias `3 / 2`, the only
  thresholded set is the whole support, and the erosion by two of the three positions is strictly
  closer than both operations by the whole support.

The squared distance `sqDist` and the closed activated set `activatedSet` are those of
`Bimonn.ProjectionActivated` and `Bimonn.ActivatedSet`. The almost binary parameter is any
`0 ≤ α ≤ 1 / 2`; the manuscript states the proposition for `α = 1 / 2`.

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

/-- Lemma 5.1, large version: pairing two sorted pairs in the same order is at least as close
as pairing them in opposite orders. -/
theorem sq_add_sq_le_swap {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ < y₁) (h₂ : x₂ ≤ y₂) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ (x₂ - y₁) ^ 2 + (x₁ - y₂) ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h₁.le) (sub_nonneg.2 h₂)]

/-- Lemma 5.1, strict version. -/
theorem sq_add_sq_lt_swap {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 < (x₂ - y₁) ^ 2 + (x₁ - y₂) ^ 2 := by
  nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)]

/-- Exchange the weights at positions `i` and `j`, the bias being kept. -/
def swapWeights (i j : G) (p : (G → ℝ) × ℝ) : (G → ℝ) × ℝ := (p.1 ∘ Equiv.swap i j, p.2)

private theorem swap_mem_iff {Ω : Finset G} {i j : G} (hi : i ∈ Ω) (hj : j ∈ Ω) (k : G) :
    k ∈ Ω ↔ Equiv.swap i j k ∈ Ω := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun _ => hj, fun _ => hi⟩
  · subst h2
    exact ⟨fun _ => hi, fun _ => hj⟩
  · exact Iff.rfl

private theorem mem_image_swap (S : Finset G) (i j k : G) :
    k ∈ S.image (Equiv.swap i j) ↔ Equiv.swap i j k ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨Equiv.swap i j k, h, by simp⟩

private theorem sum_swap {Ω : Finset G} {i j : G} (hi : i ∈ Ω) (hj : j ∈ Ω) (f : G → ℝ) :
    ∑ k ∈ Ω, f (Equiv.swap i j k) = ∑ k ∈ Ω, f k :=
  Finset.sum_equiv (Equiv.swap i j) (swap_mem_iff hi hj) (fun _ _ => rfl)

private theorem inf'_swap (W : G → ℝ) {S : Finset G} (hS : S.Nonempty) (i j : G) :
    (S.image (Equiv.swap i j)).inf' (hS.image (Equiv.swap i j)) (W ∘ Equiv.swap i j) =
      S.inf' hS W := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro s hs
    have h := Finset.inf'_le (W ∘ Equiv.swap i j) (Finset.mem_image_of_mem (Equiv.swap i j) hs)
    rw [Function.comp_apply, Equiv.swap_apply_self] at h
    exact h
  · apply Finset.le_inf'
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have h := Finset.inf'_le W hs
    rw [Function.comp_apply, Equiv.swap_apply_self]
    exact h

private theorem lowerDil_swap (W : G → ℝ) {Ω S : Finset G} {i j : G} (hi : i ∈ Ω) (hj : j ∈ Ω)
    (α : ℝ) :
    lowerDil (W ∘ Equiv.swap i j) Ω (S.image (Equiv.swap i j)) α = lowerDil W Ω S α := by
  unfold lowerDil
  have h1 : ∑ k ∈ Ω \ S.image (Equiv.swap i j), max ((W ∘ Equiv.swap i j) k) 0 =
      ∑ k ∈ Ω \ S, max (W k) 0 := by
    refine Finset.sum_equiv (Equiv.swap i j) (fun k => ?_) (fun k _ => rfl)
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_image_swap, ← swap_mem_iff hi hj k]
  have h2 : ∑ s ∈ S.image (Equiv.swap i j), max ((W ∘ Equiv.swap i j) s) 0 =
      ∑ s ∈ S, max (W s) 0 := by
    rw [Finset.sum_image (fun x _ y _ h => Equiv.injective _ h)]
    exact Finset.sum_congr rfl (fun s _ => by simp)
  rw [h1, h2]

private theorem upperDil_swap (W : G → ℝ) {Ω S : Finset G} (hS : S.Nonempty) {i j : G}
    (hi : i ∈ Ω) (hj : j ∈ Ω) (α : ℝ) :
    upperDil (W ∘ Equiv.swap i j) Ω (S.image (Equiv.swap i j)) (hS.image (Equiv.swap i j)) α =
      upperDil W Ω S hS α := by
  unfold upperDil
  have h2 : ∑ k ∈ Ω, min ((W ∘ Equiv.swap i j) k) 0 = ∑ k ∈ Ω, min (W k) 0 :=
    sum_swap hi hj (fun k => min (W k) 0)
  rw [inf'_swap W hS i j, h2]

/-- The activated sets are invariant under the exchange of two positions of the support, applied
to the weights and to the structuring element at the same time. -/
theorem swapWeights_mem_activatedSet (op : Op) {Ω S : Finset G} (hS : S.Nonempty) {α : ℝ}
    {i j : G} (hi : i ∈ Ω) (hj : j ∈ Ω) {p : (G → ℝ) × ℝ}
    (hp : p ∈ activatedSet op Ω S hS α) :
    swapWeights i j p ∈
      activatedSet op Ω (S.image (Equiv.swap i j)) (hS.image (Equiv.swap i j)) α := by
  have e1 := lowerDil_swap p.1 (S := S) hi hj α
  have e2 := upperDil_swap p.1 hS hi hj α
  have e3 : ∑ k ∈ Ω, (p.1 ∘ Equiv.swap i j) k = ∑ k ∈ Ω, p.1 k := sum_swap hi hj p.1
  cases op with
  | dil =>
    refine ⟨?_, ?_⟩
    · change lowerDil (p.1 ∘ Equiv.swap i j) Ω (S.image (Equiv.swap i j)) α ≤ p.2
      rw [e1]
      exact hp.1
    · change p.2 ≤ upperDil (p.1 ∘ Equiv.swap i j) Ω (S.image (Equiv.swap i j))
        (hS.image (Equiv.swap i j)) α
      rw [e2]
      exact hp.2
  | ero =>
    have h1 : ∑ k ∈ Ω, p.1 k - upperDil p.1 Ω S hS α ≤ p.2 := hp.1
    have h2 : p.2 ≤ ∑ k ∈ Ω, p.1 k - lowerDil p.1 Ω S α := hp.2
    refine ⟨?_, ?_⟩
    · change ∑ k ∈ Ω, (p.1 ∘ Equiv.swap i j) k - upperDil (p.1 ∘ Equiv.swap i j) Ω
        (S.image (Equiv.swap i j)) (hS.image (Equiv.swap i j)) α ≤ p.2
      rw [e3, e2]
      exact h1
    · change p.2 ≤ ∑ k ∈ Ω, (p.1 ∘ Equiv.swap i j) k -
        lowerDil (p.1 ∘ Equiv.swap i j) Ω (S.image (Equiv.swap i j)) α
      rw [e3, e1]
      exact h2

/-- The effect on the squared distance of the exchange of two weights. -/
theorem sqDist_swapWeights {Ω : Finset G} {i j : G} (hi : i ∈ Ω) (hj : j ∈ Ω)
    (p q : (G → ℝ) × ℝ) :
    sqDist Ω (swapWeights i j p) q =
      sqDist Ω p q - 2 * (q.1 j - q.1 i) * (p.1 i - p.1 j) := by
  by_cases h : i = j
  · subst h
    simp [sqDist, swapWeights]
  · have hj' : j ∈ Ω.erase i := Finset.mem_erase.2 ⟨Ne.symm h, hj⟩
    have decomp : ∀ f : G → ℝ,
        ∑ k ∈ Ω, f k = f i + (f j + ∑ k ∈ (Ω.erase i).erase j, f k) := by
      intro f
      have a1 := Finset.add_sum_erase Ω f hi
      have a2 := Finset.add_sum_erase (Ω.erase i) f hj'
      linarith
    have rest : ∑ k ∈ (Ω.erase i).erase j, (p.1 (Equiv.swap i j k) - q.1 k) ^ 2 =
        ∑ k ∈ (Ω.erase i).erase j, (p.1 k - q.1 k) ^ 2 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkj := (Finset.mem_erase.1 hk).1
      have hki := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have d1 := decomp (fun k => (p.1 (Equiv.swap i j k) - q.1 k) ^ 2)
    have d2 := decomp (fun k => (p.1 k - q.1 k) ^ 2)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at d1
    unfold sqDist swapWeights
    simp only [Function.comp_apply]
    rw [d1, d2, rest]
    ring

private theorem weight_le_dil {Ω S : Finset G} (hS : S.Nonempty) {α : ℝ} (hα : 0 ≤ α)
    (hα' : α ≤ 1 / 2) {p : (G → ℝ) × ℝ} (hp : p ∈ activatedSet Op.dil Ω S hS α) {i j : G}
    (hi : i ∈ S) (hj : j ∈ Ω \ S) : p.1 j ≤ p.1 i := by
  have h1 : lowerDil p.1 Ω S α ≤ p.2 := hp.1
  have h2 : p.2 ≤ upperDil p.1 Ω S hS α := hp.2
  unfold lowerDil at h1
  unfold upperDil at h2
  have hsingle : max (p.1 j) 0 ≤ ∑ k ∈ Ω \ S, max (p.1 k) 0 :=
    Finset.single_le_sum (f := fun k => max (p.1 k) 0) (fun _ _ => le_max_right _ _) hj
  have h3 : 0 ≤ (1 / 2 - α) * ∑ s ∈ S, max (p.1 s) 0 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  have hm := sum_min_zero_nonpos p.1 Ω
  have hj0 := le_max_right (p.1 j) 0
  have hjl := le_max_left (p.1 j) 0
  have hpos : 0 ≤ (1 / 2 + α) * S.inf' hS p.1 := by linarith
  have hm0 : 0 ≤ S.inf' hS p.1 := by
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg (by linarith : 0 < 1 / 2 + α) hneg
    linarith
  have hmul := mul_nonneg (sub_nonneg.2 hα') hm0
  have hmin : S.inf' hS p.1 ≤ p.1 i := Finset.inf'_le _ hi
  nlinarith

/-- In an activated point, a weight inside the structuring element is at least as large as a
weight of the support outside of it. -/
theorem weight_le_of_mem_activatedSet (op : Op) {Ω S : Finset G} (hS : S.Nonempty) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {p : (G → ℝ) × ℝ} (hp : p ∈ activatedSet op Ω S hS α)
    {i j : G} (hi : i ∈ S) (hj : j ∈ Ω \ S) : p.1 j ≤ p.1 i := by
  cases op with
  | dil => exact weight_le_dil hS hα hα' hp hi hj
  | ero =>
    obtain ⟨W, b⟩ := p
    exact weight_le_dil hS hα hα' ((mem_activatedSet_ero_iff W b Ω S hS α).1 hp) hi hj

/-- What the swap argument of the written proof gives: in a closest activated point over all the
structuring elements, a position inside `S` and a position outside `S` that are out of order for
the target carry the same weight. -/
theorem weight_eq_of_isMin (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {α : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {q p : (G → ℝ) × ℝ} (hp : p ∈ activatedSet op Ω S hS α)
    (hmin : ∀ (S' : Finset G) (hS' : S'.Nonempty), S' ⊆ Ω →
      ∀ p' ∈ activatedSet op Ω S' hS' α, sqDist Ω p q ≤ sqDist Ω p' q)
    {i j : G} (hi : i ∈ S) (hj : j ∈ Ω \ S) (hlt : q.1 i < q.1 j) : p.1 i = p.1 j := by
  have h1 := weight_le_of_mem_activatedSet op hS hα hα' hp hi hj
  have hiΩ : i ∈ Ω := hSΩ hi
  have hjΩ : j ∈ Ω := (Finset.mem_sdiff.1 hj).1
  have hsub : S.image (Equiv.swap i j) ⊆ Ω := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (swap_mem_iff hiΩ hjΩ a).1 (hSΩ ha)
  have h2 := hmin _ (hS.image (Equiv.swap i j)) hsub (swapWeights i j p)
    (swapWeights_mem_activatedSet op hS hiΩ hjΩ hp)
  rw [sqDist_swapWeights hiΩ hjΩ] at h2
  refine le_antisymm ?_ h1
  by_contra hc
  rw [not_le] at hc
  have := mul_pos (sub_pos.2 hlt) (sub_pos.2 hc)
  linarith

/-- `T` is made of the largest keys of `Ω`: no position outside `T` has a key strictly larger
than a position inside `T`. -/
def IsTopSet (κ : G → ℝ) (Ω T : Finset G) : Prop := ∀ i ∈ T, ∀ j ∈ Ω \ T, κ j ≤ κ i

/-- The exchange statement. The key `κ` never orders two positions against the target weights.
Any activated point for `S` can be turned into an activated point, for the same operation and a
set `T` of the same size made of the largest keys, that is at least as close to the target. -/
theorem exists_topSet_sqDist_le (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {q : (G → ℝ) × ℝ} {κ : G → ℝ}
    (hκ : ∀ i ∈ Ω, ∀ j ∈ Ω, κ i < κ j → q.1 i ≤ q.1 j)
    {p : (G → ℝ) × ℝ} (hp : p ∈ activatedSet op Ω S hS α) :
    ∃ (T : Finset G) (hT : T.Nonempty), T ⊆ Ω ∧ T.card = S.card ∧ IsTopSet κ Ω T ∧
      ∃ p' ∈ activatedSet op Ω T hT α, sqDist Ω p' q ≤ sqDist Ω p q := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset G), F = Ω.powerset.filter (fun T => T.card = S.card ∧
      ∃ hT : T.Nonempty, ∃ p' ∈ activatedSet op Ω T hT α, sqDist Ω p' q ≤ sqDist Ω p q) :=
    ⟨_, rfl⟩
  have memF : ∀ T : Finset G, T ∈ F ↔ T ⊆ Ω ∧ T.card = S.card ∧
      ∃ hT : T.Nonempty, ∃ p' ∈ activatedSet op Ω T hT α, sqDist Ω p' q ≤ sqDist Ω p q := by
    intro T
    rw [hF, Finset.mem_filter, Finset.mem_powerset]
  have hSF : S ∈ F := (memF S).2 ⟨hSΩ, rfl, hS, p, hp, le_refl _⟩
  obtain ⟨T, hTF, hTmax⟩ := Finset.exists_max_image F (fun T => ∑ s ∈ T, κ s) ⟨S, hSF⟩
  obtain ⟨hTΩ, hcard, hT, p', hp', hle⟩ := (memF T).1 hTF
  refine ⟨T, hT, hTΩ, hcard, ?_, p', hp', hle⟩
  intro i hi j hj
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hjΩ, hjT⟩ := Finset.mem_sdiff.1 hj
  have hiΩ : i ∈ Ω := hTΩ hi
  have hq : q.1 i ≤ q.1 j := hκ i hiΩ j hjΩ hlt
  have hp'' := swapWeights_mem_activatedSet op hT hiΩ hjΩ hp'
  have hpij : p'.1 j ≤ p'.1 i := weight_le_of_mem_activatedSet op hT hα hα' hp' hi hj
  have hdist : sqDist Ω (swapWeights i j p') q ≤ sqDist Ω p' q := by
    rw [sqDist_swapWeights hiΩ hjΩ]
    have := mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hpij)
    linarith
  have hsub : T.image (Equiv.swap i j) ⊆ Ω := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (swap_mem_iff hiΩ hjΩ a).1 (hTΩ ha)
  have hcard' : (T.image (Equiv.swap i j)).card = S.card :=
    (Finset.card_image_of_injective T (Equiv.injective _)).trans hcard
  have hT'F : T.image (Equiv.swap i j) ∈ F :=
    (memF _).2 ⟨hsub, hcard', hT.image (Equiv.swap i j), swapWeights i j p', hp'',
      le_trans hdist hle⟩
  have hmax := hTmax _ hT'F
  have hsum : ∑ s ∈ T.image (Equiv.swap i j), κ s = ∑ s ∈ T, κ (Equiv.swap i j s) :=
    Finset.sum_image (fun x _ y _ h => Equiv.injective _ h)
  have e1 : κ (Equiv.swap i j i) + ∑ x ∈ T.erase i, κ (Equiv.swap i j x) =
      ∑ x ∈ T, κ (Equiv.swap i j x) :=
    Finset.add_sum_erase T (fun s => κ (Equiv.swap i j s)) hi
  have e2 : κ i + ∑ x ∈ T.erase i, κ x = ∑ x ∈ T, κ x :=
    Finset.add_sum_erase T (fun s => κ s) hi
  have e3 : ∑ x ∈ T.erase i, κ (Equiv.swap i j x) = ∑ x ∈ T.erase i, κ x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxi := (Finset.mem_erase.1 hx).1
    have hxT := (Finset.mem_erase.1 hx).2
    have hxj : x ≠ j := fun h => hjT (h ▸ hxT)
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  rw [Equiv.swap_apply_left] at e1
  linarith

/-- The thresholded set `S_k`: the positions of the support whose key is at least the key
of `k`. -/
def thresholdSet (κ : G → ℝ) (Ω : Finset G) (k : G) : Finset G := Ω.filter (fun s => κ k ≤ κ s)

omit [DecidableEq G] in
theorem thresholdSet_nonempty {κ : G → ℝ} {Ω : Finset G} {k : G} (hk : k ∈ Ω) :
    (thresholdSet κ Ω k).Nonempty := by
  exact ⟨k, Finset.mem_filter.2 ⟨hk, le_refl _⟩⟩

omit [DecidableEq G] in
theorem thresholdSet_subset (κ : G → ℝ) (Ω : Finset G) (k : G) : thresholdSet κ Ω k ⊆ Ω := by
  exact Finset.filter_subset _ _

/-- With pairwise different keys, a set made of the largest keys is a thresholded set. -/
theorem IsTopSet.eq_thresholdSet {κ : G → ℝ} {Ω T : Finset G} (h : IsTopSet κ Ω T)
    (hTΩ : T ⊆ Ω) (hT : T.Nonempty) (hinj : Set.InjOn κ (Ω : Set G)) :
    ∃ k ∈ T, T = thresholdSet κ Ω k := by
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image T κ hT
  refine ⟨k, hk, ?_⟩
  ext s
  constructor
  · intro hs
    exact Finset.mem_filter.2 ⟨hTΩ hs, hkmin s hs⟩
  · intro hs
    obtain ⟨hsΩ, hks⟩ := Finset.mem_filter.1 hs
    by_contra hsT
    have h1 := h k hk s (Finset.mem_sdiff.2 ⟨hsΩ, hsT⟩)
    have hss : s = k := hinj (Finset.mem_coe.2 hsΩ) (Finset.mem_coe.2 (hTΩ hk))
      (le_antisymm h1 hks)
    exact hsT (by rw [hss]; exact hk)

/-- Proposition 5.5 with ties broken by an arbitrary rule: for a key that is injective on the
support and never orders two positions against the target weights, some thresholded set of the
key does at least as well as `S`, for the same operation. -/
theorem exists_thresholdSet_sqDist_le (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {q : (G → ℝ) × ℝ} {κ : G → ℝ}
    (hκ : ∀ i ∈ Ω, ∀ j ∈ Ω, κ i < κ j → q.1 i ≤ q.1 j) (hinj : Set.InjOn κ (Ω : Set G))
    {p : (G → ℝ) × ℝ} (hp : p ∈ activatedSet op Ω S hS α) :
    ∃ k, ∃ hk : k ∈ Ω, (thresholdSet κ Ω k).card = S.card ∧
      ∃ p' ∈ activatedSet op Ω (thresholdSet κ Ω k) (thresholdSet_nonempty hk) α,
        sqDist Ω p' q ≤ sqDist Ω p q := by
  obtain ⟨T, hT, hTΩ, hcard, htop, p', hp', hle⟩ := exists_topSet_sqDist_le op hSΩ hS hα hα' hκ hp
  obtain ⟨k, hk, hTeq⟩ := htop.eq_thresholdSet hTΩ hT hinj
  have hkΩ := hTΩ hk
  subst hTeq
  exact ⟨k, hkΩ, hcard, p', hp', hle⟩

/-- Proposition 5.5 when the target weights are pairwise different: some set obtained by
thresholding the target weights does at least as well as `S`, for the same operation. -/
theorem exists_thresholdSet_sqDist_le_of_injOn (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {q : (G → ℝ) × ℝ}
    (hinj : Set.InjOn q.1 (Ω : Set G)) {p : (G → ℝ) × ℝ}
    (hp : p ∈ activatedSet op Ω S hS α) :
    ∃ k, ∃ hk : k ∈ Ω,
      ∃ p' ∈ activatedSet op Ω (thresholdSet q.1 Ω k) (thresholdSet_nonempty hk) α,
        sqDist Ω p' q ≤ sqDist Ω p q := by
  obtain ⟨k, hk, _, p', hp', hle⟩ := exists_thresholdSet_sqDist_le op hSΩ hS hα hα'
    (κ := q.1) (fun _ _ _ _ h => h.le) hinj hp
  exact ⟨k, hk, p', hp', hle⟩

/-- Proposition 5.5 in the form of the manuscript, when the target weights are pairwise
different: if the minimum over all the operations and structuring elements is reached, it is
reached on a thresholded set, with the same operation. -/
theorem exists_thresholdSet_isMin (op : Op) {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) {q : (G → ℝ) × ℝ}
    (hinj : Set.InjOn q.1 (Ω : Set G)) {p : (G → ℝ) × ℝ}
    (hp : p ∈ activatedSet op Ω S hS α)
    (hmin : ∀ (op' : Op) (S' : Finset G) (hS' : S'.Nonempty), S' ⊆ Ω →
      ∀ p' ∈ activatedSet op' Ω S' hS' α, sqDist Ω p q ≤ sqDist Ω p' q) :
    ∃ k, ∃ hk : k ∈ Ω,
      ∃ p' ∈ activatedSet op Ω (thresholdSet q.1 Ω k) (thresholdSet_nonempty hk) α,
        ∀ (op' : Op) (S' : Finset G) (hS' : S'.Nonempty), S' ⊆ Ω →
          ∀ p'' ∈ activatedSet op' Ω S' hS' α, sqDist Ω p' q ≤ sqDist Ω p'' q := by
  obtain ⟨k, hk, p', hp', hle⟩ := exists_thresholdSet_sqDist_le_of_injOn op hSΩ hS hα hα' hinj hp
  exact ⟨k, hk, p', hp', fun op' S' hS' hS'Ω p'' hp'' =>
    le_trans hle (hmin op' S' hS' hS'Ω p'' hp'')⟩

/-- The printed statement fails when two target weights are equal. Three weights equal to `1`,
bias `3 / 2`, `α = 1 / 2`: the only thresholded set is the whole support, and a point activated
for the erosion by two positions is strictly closer to the target than every point activated,
for either operation, by the whole support. -/
theorem threshold_fails_with_ties :
    ∃ (q : (Fin 3 → ℝ) × ℝ) (S : Finset (Fin 3)) (hS : S.Nonempty) (p : (Fin 3 → ℝ) × ℝ),
      (∀ k, thresholdSet q.1 Finset.univ k = Finset.univ) ∧
      p ∈ activatedSet Op.ero Finset.univ S hS (1 / 2) ∧
      ∀ (op : Op),
        ∀ p' ∈ activatedSet op Finset.univ Finset.univ Finset.univ_nonempty (1 / 2),
          sqDist Finset.univ p q < sqDist Finset.univ p' q := by
  have hS : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
  refine ⟨((fun _ => (1 : ℝ)), (3 / 2 : ℝ)), {0, 1}, hS,
    ((![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ), (17 / 10 : ℝ)), ?_, ?_, ?_⟩
  · intro k
    ext s
    simp [thresholdSet]
  · rw [mem_activatedSet_ero_iff]
    have hsum : ∑ k : Fin 3, (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) k = 13 / 5 := by
      norm_num [Fin.sum_univ_three]
    have hcompl : (Finset.univ \ {0, 1} : Finset (Fin 3)) = {2} := by decide
    have hinf : ({0, 1} : Finset (Fin 3)).inf' hS (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) =
        9 / 10 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))).trans
          (by simp)
      · rw [Finset.le_inf'_iff]
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> norm_num
    have hmin : ∑ k : Fin 3, min ((![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) k) 0 = 0 := by
      norm_num [Fin.sum_univ_three]
    refine ⟨?_, ?_⟩
    · change lowerDil (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) Finset.univ {0, 1} (1 / 2) ≤
        ∑ k : Fin 3, (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) k - 17 / 10
      unfold lowerDil
      rw [hcompl, hsum]
      norm_num
    · change ∑ k : Fin 3, (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) k - 17 / 10 ≤
        upperDil (![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ) Finset.univ {0, 1} hS (1 / 2)
      unfold upperDil
      rw [hinf, hmin, hsum]
      norm_num
  · intro op p' hp'
    obtain ⟨W, b⟩ := p'
    have hsd : sqDist Finset.univ ((![9 / 10, 9 / 10, 4 / 5] : Fin 3 → ℝ), (17 / 10 : ℝ))
        ((fun _ => (1 : ℝ)), (3 / 2 : ℝ)) = 1 / 10 := by
      norm_num [sqDist, Fin.sum_univ_three]
    rw [hsd]
    cases op with
    | dil =>
      have h2 : b ≤ upperDil W Finset.univ Finset.univ Finset.univ_nonempty (1 / 2) := hp'.2
      unfold upperDil at h2
      have hm := sum_min_zero_nonpos W Finset.univ
      have hk : ∀ k, b ≤ W k := fun k => by
        have := Finset.inf'_le W (Finset.mem_univ k)
        linarith
      have h0 := hk 0
      have h1 := hk 1
      have h2' := hk 2
      simp only [sqDist, Fin.sum_univ_three]
      nlinarith [sq_nonneg (W 0 - 9 / 8), sq_nonneg (W 1 - 9 / 8), sq_nonneg (W 2 - 9 / 8),
        sq_nonneg (b - 9 / 8)]
    | ero =>
      have h1 : ∑ k, W k - upperDil W Finset.univ Finset.univ Finset.univ_nonempty (1 / 2) ≤ b :=
        hp'.1
      unfold upperDil at h1
      have hm := sum_min_zero_nonpos W Finset.univ
      have hk : ∀ k, ∑ i, W i - b ≤ W k := fun k => by
        have := Finset.inf'_le W (Finset.mem_univ k)
        linarith
      have hs := Fin.sum_univ_three W
      have h0 := hk 0
      have h1' := hk 1
      have h2' := hk 2
      simp only [sqDist, Fin.sum_univ_three]
      nlinarith [sq_nonneg (W 0 - 6 / 7), sq_nonneg (W 1 - 6 / 7), sq_nonneg (W 2 - 6 / 7),
        sq_nonneg (b - 12 / 7)]

end Bimonn
