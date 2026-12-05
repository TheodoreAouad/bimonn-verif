/-
Copyright (c) 2026 Théodore Aouad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Théodore Aouad
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Euler beta integral and the volume of the corner simplex

Two measure-theory lemmas that serve Proposition 5.2 of the manuscript (measure of the
activated sets of parameters).

`betaInt m n = ∫₀¹ t^m (1 - t)^n dt` is the Euler beta function `B(m + 1, n + 1)` of the
manuscript, and the corner simplex `{v ≥ 0, ∑ v ≤ x}` of `κ → ℝ` has Lebesgue measure
`x^card κ / (card κ)!`.

## Main results

* `betaInt_eq`: `betaInt m n = m! n! / (m + n + 1)!`.
* `betaInt_comm`: symmetry of `betaInt`.
* `betaInt_eq_betaIntegral`: comparison with Mathlib's `Complex.betaIntegral`.
* `measurableSet_cornerSimplex`, `volume_cornerSimplex`.

## Numbering

Statement numbers are those of the defended manuscript (final PDF, July 2024). The corrected
source of the manuscript (December 2026) inserts one proposition and four remarks in chapter 4:
see the section "Numbering" of the README for the correspondence.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Bimonn

/-- The integral `∫₀¹ t^m (1 - t)^n dt`, that is the Euler beta function `B(m + 1, n + 1)`. -/
def betaInt (m n : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t ^ m * (1 - t) ^ n

/-- `betaInt m n` is Mathlib's Euler beta integral at `(m + 1, n + 1)`. -/
theorem betaInt_eq_betaIntegral (m n : ℕ) :
    ((betaInt m n : ℝ) : ℂ) = Complex.betaIntegral (m + 1) (n + 1) := by
  rw [betaInt, Complex.betaIntegral, intervalIntegral.integral_ofReal.symm]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [add_sub_cancel_right]
  push_cast
  rw [Complex.cpow_natCast, Complex.cpow_natCast]

/-- `B(m + 1, n + 1) = m! n! / (m + n + 1)!`. -/
theorem betaInt_eq (m n : ℕ) :
    betaInt m n = (m.factorial : ℝ) * n.factorial / (m + n + 1).factorial := by
  have h := betaInt_eq_betaIntegral m n
  have hm : (0 : ℝ) < ((m : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hn : (0 : ℝ) < ((n : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hm hn] at h
  have e1 : (m : ℂ) + 1 + (n + 1) = ((m + n + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [e1, show (m : ℂ) + 1 = ((m : ℕ) : ℂ) + 1 from rfl, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at h
  have h' : (betaInt m n : ℂ) =
      (((m.factorial : ℝ) * n.factorial / (m + n + 1).factorial : ℝ) : ℂ) := by
    rw [h]; push_cast; rfl
  exact_mod_cast h'

/-- The beta integral is symmetric. -/
theorem betaInt_comm (m n : ℕ) : betaInt m n = betaInt n m := by
  rw [betaInt_eq, betaInt_eq, show n + m + 1 = m + n + 1 by ring]
  ring

/-- The corner simplex `{v ≥ 0, ∑ v ≤ x}`. -/
def cornerSimplex (κ : Type*) [Fintype κ] (x : ℝ) : Set (κ → ℝ) :=
  {v | (∀ k, 0 ≤ v k) ∧ ∑ k, v k ≤ x}

/-- The corner simplex is measurable. -/
theorem measurableSet_cornerSimplex (κ : Type*) [Fintype κ] (x : ℝ) :
    MeasurableSet (cornerSimplex κ x) := by
  have h1 : MeasurableSet {v : κ → ℝ | ∀ k, 0 ≤ v k} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_pi_apply k)
  have h2 : MeasurableSet {v : κ → ℝ | ∑ k, v k ≤ x} :=
    measurableSet_le (Finset.measurable_sum _ fun k _ => measurable_pi_apply k) measurable_const
  exact h1.inter h2

private lemma volume_cornerSimplex_fin (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x → volume (cornerSimplex (Fin n) x) = ENNReal.ofReal (x ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro x hx
    have : cornerSimplex (Fin 0) x = Set.univ := by
      ext v; simp [cornerSimplex, hx]
    rw [this, volume_pi]
    simp
  | succ n ih =>
    intro x hx
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let A : Set (ℝ × (Fin n → ℝ)) :=
      {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i, p.2 i ≤ x}
    have hA : MeasurableSet A := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} :=
        measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le measurable_const ((measurable_pi_apply k).comp measurable_snd)
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 + ∑ i, p.2 i ≤ x} :=
        measurableSet_le (measurable_fst.add (Finset.measurable_sum _ fun k _ =>
          (measurable_pi_apply k).comp measurable_snd)) measurable_const
      exact h1.inter (h2.inter h3)
    have hpre : cornerSimplex (Fin (n + 1)) x = e ⁻¹' A := by
      ext v
      simp [cornerSimplex, A, e, MeasurableEquiv.piFinSuccAbove, Fin.forall_fin_succ,
        Fin.sum_univ_succ, Fin.tail, and_assoc]
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod,
      Measure.prod_apply hA]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' A) =
        Set.indicator (Set.Icc 0 x) (fun t => ENNReal.ofReal ((x - t) ^ n / n.factorial)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 x
      · rw [Set.indicator_of_mem ht, ← ih (x - t) (by linarith [ht.2])]
        congr 1
        ext v
        simp only [A, cornerSimplex, Set.mem_preimage, Set.mem_ofPred_eq, ht.1, true_and]
        refine and_congr_right fun _ => ?_
        constructor <;> intro h <;> linarith
      · rw [Set.indicator_of_notMem ht]
        have : Prod.mk t ⁻¹' A = ∅ := by
          ext v
          simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3⟩
          have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => h2 i
          exact ht ⟨h1, by linarith⟩
        rw [this]; simp
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← intervalIntegral.integral_of_le hx]
      have := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => u ^ n / (n.factorial : ℝ)) (a := 0) (b := x) x
      simp only [sub_self, sub_zero] at this
      rw [this, intervalIntegral.integral_div, integral_pow]
      simp only [Nat.factorial_succ, Nat.cast_mul, zero_pow (Nat.succ_ne_zero n), sub_zero]
      push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · exact (Continuous.integrableOn_Ioc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have : 0 ≤ x - t := by linarith [ht.2]
      positivity

/-- The corner simplex `{v ≥ 0, ∑ v ≤ x}` of `κ → ℝ` has volume `x^|κ| / |κ|!`. -/
theorem volume_cornerSimplex (κ : Type*) [Fintype κ] {x : ℝ} (hx : 0 ≤ x) :
    volume (cornerSimplex κ x) =
      ENNReal.ofReal (x ^ Fintype.card κ / (Fintype.card κ).factorial) := by
  let f : (Fin (Fintype.card κ)) ≃ κ := (Fintype.equivFin κ).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) f
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) f
  have hpre : cornerSimplex (Fin (Fintype.card κ)) x = e ⁻¹' cornerSimplex κ x := by
    ext v
    have h1 : ∀ a, e v (f a) = v a := fun a =>
      Equiv.piCongrLeft_apply_apply (fun _ : κ => ℝ) f v a
    have h2 : ∑ k, e v k = ∑ a, v a := by
      rw [← Equiv.sum_comp f]
      exact Finset.sum_congr rfl fun a _ => h1 a
    simp only [cornerSimplex, Set.mem_preimage, Set.mem_ofPred_eq, h2]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h k
      obtain ⟨a, rfl⟩ := f.surjective k
      rw [h1 a]
      exact h a
    · intro h a
      rw [← h1 a]
      exact h (f a)
  rw [← hmp.measure_preimage_equiv, ← hpre]
  exact volume_cornerSimplex_fin _ x hx

end Bimonn
