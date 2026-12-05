/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Bimonn.ProjectionThreshold
public import Mathlib.Analysis.Real.Sqrt

/-!
# Projection on the set of constant weights

Section 5.2.2 of the manuscript: Proposition 5.6 (label `prop:dist_constant_set`),
Proposition 5.7 (label `prop:closest-constant-thresholded`) and its Lemmas 5.2, 5.3 and 5.4
(labels `lemma:closest-thresh-1`, `lemma:closest-thresh-2`, `lemma:closest-thresh-3`).

The target weights `W` are compared with the weights `θ · 1_S`, constant on `S` and zero
elsewhere on the support `Ω`, for `θ ≥ 0`.

* `sqDistConst Ω S W θ` is the squared Euclidean distance between `W` and `θ · 1_S` on `Ω`.
* `constObj W S` is the objective `L(S) = (∑ s ∈ S, W s) ^ 2 / |S|`.

Proposition 5.6: the best `θ` is the mean of `W` on `S`, and the squared distance to the set of
constant weights on `S` is `∑ i ∈ Ω, W i ^ 2 - L(S)` (`isLeast_sqDistConst`). The proof only uses
that the sum of `W` on `S` is nonnegative. When that sum is nonpositive, the best `θ` is `0` and
the squared distance is `∑ i ∈ Ω, W i ^ 2` (`isLeast_sqDistConst_of_nonpos`).

Proposition 5.7: for nonnegative weights that are not all zero, a set `S` that maximizes `L` has
all its weights strictly larger than the weights outside (`lt_of_isMax_constObj`), so it is a
thresholded set (`exists_eq_thresholdSet_of_isMax_constObj`). When all the weights are zero every
set maximizes `L`, and the conclusion fails (`isMax_constObj_not_thresholdSet`).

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

/-- Squared Euclidean distance on `Ω` between the weights `W` and the weights `θ · 1_S`. -/
def sqDistConst (Ω S : Finset G) (W : G → ℝ) (θ : ℝ) : ℝ :=
  ∑ i ∈ Ω, (W i - if i ∈ S then θ else 0) ^ 2

omit [DecidableEq G] in
/-- The objective `L(S) = (∑ s ∈ S, W s) ^ 2 / |S|`. -/
def constObj (W : G → ℝ) (S : Finset G) : ℝ := (∑ s ∈ S, W s) ^ 2 / (S.card : ℝ)

private theorem sqDistConst_split {Ω S : Finset G} (hSΩ : S ⊆ Ω) (W : G → ℝ) (θ : ℝ) :
    sqDistConst Ω S W θ = ∑ i ∈ Ω \ S, W i ^ 2 + ∑ s ∈ S, (W s - θ) ^ 2 := by
  unfold sqDistConst
  rw [← Finset.sum_sdiff hSΩ]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have : i ∉ S := (Finset.mem_sdiff.1 hi).2
    simp [this]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [hi]

/-- Completing the square in `θ`. -/
theorem sqDistConst_eq {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (W : G → ℝ) (θ : ℝ) :
    sqDistConst Ω S W θ =
      ∑ i ∈ Ω, W i ^ 2 - constObj W S
        + (S.card : ℝ) * (θ - (∑ s ∈ S, W s) / (S.card : ℝ)) ^ 2 := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  rw [sqDistConst_split hSΩ, ← Finset.sum_sdiff hSΩ (f := fun i => W i ^ 2)]
  have e : ∑ s ∈ S, (W s - θ) ^ 2 =
      ∑ s ∈ S, W s ^ 2 - 2 * θ * ∑ s ∈ S, W s + (S.card : ℝ) * θ ^ 2 := by
    have h : ∀ s ∈ S, (W s - θ) ^ 2 = W s ^ 2 - 2 * θ * W s + θ ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  rw [e]
  unfold constObj
  field_simp
  ring

/-- The value at the mean of `W` on `S`. -/
theorem sqDistConst_mean {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (W : G → ℝ) :
    sqDistConst Ω S W ((∑ s ∈ S, W s) / (S.card : ℝ)) = ∑ i ∈ Ω, W i ^ 2 - constObj W S := by
  rw [sqDistConst_eq hSΩ hS]
  simp

/-- The mean of `W` on `S` is the best constant, among all real `θ`. -/
theorem sqDistConst_mean_le {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (W : G → ℝ)
    (θ : ℝ) : ∑ i ∈ Ω, W i ^ 2 - constObj W S ≤ sqDistConst Ω S W θ := by
  rw [sqDistConst_eq hSΩ hS]
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have := mul_nonneg hn.le (sq_nonneg (θ - (∑ s ∈ S, W s) / (S.card : ℝ)))
  linarith

/-- The mean of `W` on `S` is the only best constant. -/
theorem sqDistConst_eq_iff {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) (W : G → ℝ)
    (θ : ℝ) :
    sqDistConst Ω S W θ = ∑ i ∈ Ω, W i ^ 2 - constObj W S ↔
      θ = (∑ s ∈ S, W s) / (S.card : ℝ) := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  constructor
  · intro h
    rw [sqDistConst_eq hSΩ hS] at h
    have h0 : (S.card : ℝ) * (θ - (∑ s ∈ S, W s) / (S.card : ℝ)) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hn.ne'
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)  |>.1 h1)
  · rintro rfl
    exact sqDistConst_mean hSΩ hS W

/-- Proposition 5.6: when the sum of `W` on `S` is nonnegative, the smallest squared distance
between `W` and the weights `θ · 1_S` with `θ ≥ 0` is `∑ i ∈ Ω, W i ^ 2 - L(S)`. -/
theorem isLeast_sqDistConst {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty) {W : G → ℝ}
    (hW : 0 ≤ ∑ s ∈ S, W s) :
    IsLeast (sqDistConst Ω S W '' Set.Ici 0) (∑ i ∈ Ω, W i ^ 2 - constObj W S) := by
  refine ⟨⟨(∑ s ∈ S, W s) / (S.card : ℝ), Set.mem_Ici.2 (div_nonneg hW (Nat.cast_nonneg _)),
    sqDistConst_mean hSΩ hS W⟩, ?_⟩
  rintro _ ⟨θ, -, rfl⟩
  exact sqDistConst_mean_le hSΩ hS W θ

/-- The case left open in the manuscript: when the sum of `W` on `S` is nonpositive, the best
`θ ≥ 0` is `0` and the smallest squared distance is `∑ i ∈ Ω, W i ^ 2`. -/
theorem isLeast_sqDistConst_of_nonpos {Ω S : Finset G} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    {W : G → ℝ} (hW : ∑ s ∈ S, W s ≤ 0) :
    IsLeast (sqDistConst Ω S W '' Set.Ici 0) (∑ i ∈ Ω, W i ^ 2) := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  refine ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_⟩, ?_⟩
  · unfold sqDistConst
    simp
  · rintro _ ⟨θ, hθ, rfl⟩
    have hθ' : 0 ≤ θ := hθ
    rw [sqDistConst_eq hSΩ hS]
    have e : (S.card : ℝ) * (θ - (∑ s ∈ S, W s) / (S.card : ℝ)) ^ 2 - constObj W S =
        (S.card : ℝ) * θ ^ 2 - 2 * θ * ∑ s ∈ S, W s := by
      unfold constObj
      field_simp
      ring
    have h1 := mul_nonneg hn.le (sq_nonneg θ)
    have h2 : 0 ≤ θ * -(∑ s ∈ S, W s) := mul_nonneg hθ' (by linarith)
    linarith

private theorem constObj_insert {W : G → ℝ} {S : Finset G} {q : G} (hq : q ∉ S) :
    constObj W (insert q S) = (W q + ∑ s ∈ S, W s) ^ 2 / ((S.card : ℝ) + 1) := by
  unfold constObj
  rw [Finset.sum_insert hq, Finset.card_insert_of_notMem hq]
  push_cast
  rfl

/-- Lemma 5.2, strict version: adding `q` to `S` increases the objective exactly when the weight
of `q` is above a fraction of the sum on `S`. -/
theorem constObj_lt_insert_iff {W : G → ℝ} {S : Finset G} (hS : S.Nonempty) {q : G}
    (hq : q ∉ S) (hσ : 0 ≤ ∑ s ∈ S, W s) (hWq : 0 ≤ W q) :
    constObj W S < constObj W (insert q S) ↔
      (Real.sqrt (1 / (S.card : ℝ) + 1) - 1) * ∑ s ∈ S, W s < W q := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  rw [constObj_insert hq]
  unfold constObj
  set σ := ∑ s ∈ S, W s with hσdef
  set n : ℝ := (S.card : ℝ) with hndef
  set r := Real.sqrt (1 / n + 1) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / n + 1 := Real.sq_sqrt (by positivity)
  rw [div_lt_div_iff₀ hn (by positivity)]
  have h1 : (σ * r) ^ 2 = σ ^ 2 * (n + 1) / n := by
    rw [mul_pow, hr2]
    field_simp
    ring
  have key : σ ^ 2 * (n + 1) < (W q + σ) ^ 2 * n ↔ (σ * r) ^ 2 < (W q + σ) ^ 2 := by
    rw [h1, div_lt_iff₀ hn]
  rw [key, sq_lt_sq₀ (mul_nonneg hσ hr0) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Lemma 5.2, case of equality. -/
theorem constObj_insert_eq_iff {W : G → ℝ} {S : Finset G} (hS : S.Nonempty) {q : G}
    (hq : q ∉ S) (hσ : 0 ≤ ∑ s ∈ S, W s) (hWq : 0 ≤ W q) :
    constObj W (insert q S) = constObj W S ↔
      W q = (Real.sqrt (1 / (S.card : ℝ) + 1) - 1) * ∑ s ∈ S, W s := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  rw [constObj_insert hq]
  unfold constObj
  set σ := ∑ s ∈ S, W s with hσdef
  set n : ℝ := (S.card : ℝ) with hndef
  set r := Real.sqrt (1 / n + 1) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / n + 1 := Real.sq_sqrt (by positivity)
  rw [eq_comm, div_eq_div_iff hn.ne' (by positivity)]
  have h1 : (σ * r) ^ 2 = σ ^ 2 * (n + 1) / n := by
    rw [mul_pow, hr2]
    field_simp
    ring
  have key : σ ^ 2 * (n + 1) = (W q + σ) ^ 2 * n ↔ (σ * r) ^ 2 = (W q + σ) ^ 2 := by
    rw [h1, div_eq_iff hn.ne']
  rw [key, sq_eq_sq₀ (mul_nonneg hσ hr0) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Lemma 5.3: removing `q` from `S` does not increase the objective exactly when the weight
of `q` is at least a fraction of the sum on `S`. -/
theorem constObj_erase_le_iff {W : G → ℝ} {S : Finset G} {q : G} (hq : q ∈ S)
    (hcard : 2 ≤ S.card) (hWq : 0 ≤ W q) (hσ : W q ≤ ∑ s ∈ S, W s) :
    constObj W (S.erase q) ≤ constObj W S ↔
      (1 - Real.sqrt (1 - 1 / (S.card : ℝ))) * ∑ s ∈ S, W s ≤ W q := by
  have hcard1 : (S.erase q).card = S.card - 1 := Finset.card_erase_of_mem hq
  have hn2 : (2 : ℝ) ≤ S.card := by exact_mod_cast hcard
  have hcastm : ((S.erase q).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [hcard1, Nat.cast_sub (by omega)]
    simp
  have hsum : ∑ s ∈ S.erase q, W s = ∑ s ∈ S, W s - W q := Finset.sum_erase_eq_sub hq
  unfold constObj
  rw [hsum, hcastm]
  set σ := ∑ s ∈ S, W s with hσdef
  set n : ℝ := (S.card : ℝ) with hndef
  have hn : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hσ0 : 0 ≤ σ := le_trans hWq hσ
  set s := Real.sqrt (1 - 1 / n) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hle1 : 1 / n ≤ 1 := by
    rw [div_le_one hn]
    linarith
  have hs2 : s ^ 2 = 1 - 1 / n := Real.sq_sqrt (by linarith)
  rw [div_le_div_iff₀ hn1 hn]
  have h1 : (σ * s) ^ 2 = σ ^ 2 * (n - 1) / n := by
    rw [mul_pow, hs2]
    field_simp
  have key : (σ - W q) ^ 2 * n ≤ σ ^ 2 * (n - 1) ↔ (σ - W q) ^ 2 ≤ (σ * s) ^ 2 := by
    rw [h1, le_div_iff₀ hn]
  rw [key, sq_le_sq₀ (by linarith) (mul_nonneg hσ0 hs0)]
  constructor <;> intro h <;> nlinarith

private theorem sqrt_add_sub_one_lt_aux (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (1 / (n : ℝ) + 1) - 1 < 1 - Real.sqrt (1 - 1 / (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn'
  set x := 1 / (n : ℝ) with hx
  set a := Real.sqrt (x + 1) with ha
  set b := Real.sqrt (1 - x) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hab : a - b ≠ 0 := by
    intro h
    have : a = b := by linarith
    rw [this] at ha2
    linarith
  have hpos : 0 < (a - b) ^ 2 := by positivity
  have : a + b < 2 := by nlinarith
  linarith

/-- Lemma 5.4. -/
theorem sqrt_add_sub_one_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (1 / (n : ℝ) + 1) - 1 ≤ 1 - Real.sqrt (1 - 1 / (n : ℝ)) := by
  exact (sqrt_add_sub_one_lt_aux n hn).le

/-- Lemma 5.4 is strict. -/
theorem sqrt_add_sub_one_lt (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (1 / (n : ℝ) + 1) - 1 < 1 - Real.sqrt (1 - 1 / (n : ℝ)) := by
  exact sqrt_add_sub_one_lt_aux n hn

/-- Proposition 5.7: for nonnegative weights that are not all zero, in a set that maximizes the
objective every weight is strictly larger than every weight of the support outside the set. -/
theorem lt_of_isMax_constObj {Ω S : Finset G} {W : G → ℝ} (hSΩ : S ⊆ Ω) (hS : S.Nonempty)
    (hW : ∀ k ∈ Ω, 0 ≤ W k) (hpos : ∃ k ∈ Ω, 0 < W k)
    (hmax : ∀ T : Finset G, T ⊆ Ω → T.Nonempty → constObj W T ≤ constObj W S)
    {j q : G} (hj : j ∈ S) (hq : q ∈ Ω \ S) : W q < W j := by
  obtain ⟨hqΩ, hqS⟩ := Finset.mem_sdiff.1 hq
  have hn1 : 1 ≤ S.card := hS.card_pos
  have hσ0 : 0 ≤ ∑ s ∈ S, W s := Finset.sum_nonneg fun s hs => hW s (hSΩ hs)
  have hσpos : 0 < ∑ s ∈ S, W s := by
    obtain ⟨k, hk, hkpos⟩ := hpos
    have h1 := hmax {k} (Finset.singleton_subset_iff.2 hk) (Finset.singleton_nonempty k)
    have h2 : constObj W {k} = W k ^ 2 := by simp [constObj]
    rw [h2] at h1
    have h3 : 0 < constObj W S := lt_of_lt_of_le (by positivity) h1
    refine lt_of_le_of_ne hσ0 (fun h => ?_)
    unfold constObj at h3
    rw [← h] at h3
    simp at h3
  have hWq : W q ≤ (Real.sqrt (1 / (S.card : ℝ) + 1) - 1) * ∑ s ∈ S, W s := by
    have h1 := hmax (insert q S) (Finset.insert_subset hqΩ hSΩ) (Finset.insert_nonempty q S)
    by_contra hc
    rw [not_le] at hc
    exact absurd h1 (not_le.2 ((constObj_lt_insert_iff hS hqS hσ0 (hW q hqΩ)).2 hc))
  have hN := sqrt_add_sub_one_lt S.card hn1
  rcases Nat.lt_or_ge S.card 2 with h2 | h2
  · have h1 : S.card = 1 := by omega
    have hσj : ∑ s ∈ S, W s = W j := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      rw [ha] at hj ⊢
      rw [Finset.mem_singleton] at hj
      subst hj
      simp
    have hsq := Real.sqrt_nonneg (1 - 1 / (S.card : ℝ))
    have hlt : (Real.sqrt (1 / (S.card : ℝ) + 1) - 1) * ∑ s ∈ S, W s < ∑ s ∈ S, W s :=
      calc _ < 1 * ∑ s ∈ S, W s := mul_lt_mul_of_pos_right (by linarith) hσpos
        _ = _ := one_mul _
    linarith
  · have hne : (S.erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
      omega
    have h1 := hmax (S.erase j) ((Finset.erase_subset _ _).trans hSΩ) hne
    have hWj := hW j (hSΩ hj)
    have hle : W j ≤ ∑ s ∈ S, W s :=
      Finset.single_le_sum (f := W) (fun s hs => hW s (hSΩ hs)) hj
    have h3 := (constObj_erase_le_iff hj h2 hWj hle).1 h1
    have h4 := mul_lt_mul_of_pos_right hN hσpos
    linarith

omit [DecidableEq G] in
/-- Proposition 5.7: for nonnegative weights that are not all zero, a set that maximizes the
objective is a thresholded set. -/
theorem exists_eq_thresholdSet_of_isMax_constObj {Ω S : Finset G} {W : G → ℝ} (hSΩ : S ⊆ Ω)
    (hS : S.Nonempty) (hW : ∀ k ∈ Ω, 0 ≤ W k) (hpos : ∃ k ∈ Ω, 0 < W k)
    (hmax : ∀ T : Finset G, T ⊆ Ω → T.Nonempty → constObj W T ≤ constObj W S) :
    ∃ k ∈ S, S = thresholdSet W Ω k := by
  classical
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image S W hS
  refine ⟨k, hk, ?_⟩
  ext s
  constructor
  · intro hs
    exact Finset.mem_filter.2 ⟨hSΩ hs, hkmin s hs⟩
  · intro hs
    obtain ⟨hsΩ, hks⟩ := Finset.mem_filter.1 hs
    by_contra hsS
    have := lt_of_isMax_constObj hSΩ hS hW hpos hmax hk (Finset.mem_sdiff.2 ⟨hsΩ, hsS⟩)
    linarith

/-- When all the weights are zero, every set maximizes the objective, and Proposition 5.7 fails:
on two positions, the set `{0}` is a maximizer and is not a thresholded set. -/
theorem isMax_constObj_not_thresholdSet :
    ∃ S : Finset (Fin 2), S.Nonempty ∧
      (∀ T : Finset (Fin 2), T.Nonempty →
        constObj (fun _ => (0 : ℝ)) T ≤ constObj (fun _ => (0 : ℝ)) S) ∧
      ∀ k, S ≠ thresholdSet (fun _ => (0 : ℝ)) Finset.univ k := by
  refine ⟨{0}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro T _
    simp [constObj]
  · intro k h
    have e : thresholdSet (fun _ => (0 : ℝ)) Finset.univ k = Finset.univ := by
      simp [thresholdSet]
    rw [e] at h
    exact absurd h (by decide)

end Bimonn
