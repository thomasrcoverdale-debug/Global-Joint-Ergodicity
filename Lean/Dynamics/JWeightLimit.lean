import Dynamics.JEvents
import Dynamics.JWeighted
import Dynamics.JSpectrum
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
open scoped Classical

theorem small_average {ρ : ℕ → Times ι → ℝ} (h : ∀ n, Law (ρ n))
    (hc : Cancels ρ) {u : PairTimes ι → ℝ} (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ δ : ℝ, 0 < δ → SmallEvent {x | δ ≤ u x}) :
    Tendsto (fun n => mean (twice (ρ n)) u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := by unfold d; positivity
  let S := {x | d ≤ u x}
  let v := S.indicator fun _ => (1:ℝ)
  have hv x : v x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ S <;> simp [v,hx]
  filter_upwards [small_event_limit h hc (hs d hd) d hd] with n hn
  let q := twice (ρ n)
  have hq : prob q := double_prob (q := ρ n) (h n)
  obtain ⟨sm,lo,_⟩ := weighted hq hu
  have sv := (weighted hq hv).1
  have sd := hq.2.mul_right d
  have le : mean q u ≤ d + JointRotation.mass q S := by
    have hh : mean q u ≤ ∑' x, (q x * d + q x * v x) := by
      apply sm.tsum_le_tsum _ (sd.summable.add sv)
      intro x
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hq.1 x)
      by_cases hx : x ∈ S
      · rw [show v x = 1 from Set.indicator_of_mem hx _]
        exact (hu x).2.trans (le_add_of_nonneg_left hd.le)
      · exact (lt_of_not_ge (show ¬ d ≤ u x from hx)).le.trans (le_add_of_nonneg_right (hv x).1)
    rw [sd.summable.tsum_add sv,sd.tsum_eq,one_mul] at hh
    exact hh
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg lo]
  exact le.trans_lt ((add_lt_add_left hn d).trans_eq (add_halves ε))

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {ρ : ℕ → Times ι → ℝ}

/-- Unrestricted scalar weights of modulus at most one. Geometric covers
for the large-correlation sets suffice, with no spectral type restriction. -/
theorem weighted_of_small_sets (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    {F : Times ι → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (hs : ∀ δ : ℝ, 0 < δ → SmallEvent {p | δ ≤ ‖covariance μ F 0 p‖ ^ 2})
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) → wError μ (ρ n) F w < ε := by
  apply uniform_weights (ρ := ρ) (fun n => h n) hf hb _ ε hε
  exact small_average h hc (u := fun p => ‖covariance μ F 0 p‖ ^ 2)
    (fun p => ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (corr_norm hb p).2⟩) hs

theorem weighted_of_spectrum (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    {F : Times ι → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (hs : Spectral (fun p => ((‖covariance μ F 0 p‖ ^ 2 : ℝ) : ℂ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) → wError μ (ρ n) F w < ε := by
  apply uniform_weights (ρ := ρ) (fun n => h n) hf hb _ ε hε
  have hm : Tendsto (fun n => (energy μ (ρ n) F : ℂ)) atTop (𝓝 0) := by
    simpa only [energy,mean,Complex.ofReal_tsum,Complex.ofReal_mul,expect] using (hs.limit h hc).2
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hm
end Dynamics.JointRotation


