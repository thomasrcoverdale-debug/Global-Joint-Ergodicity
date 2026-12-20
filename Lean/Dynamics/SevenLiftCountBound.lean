import Dynamics.SevenLiftCount

/-! # Domination on the whole label space from the first marginal alone -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted

variable {U N : Type} [MeasurableSpace U] [MeasurableSpace N]
  [Countable N] [MeasurableSingletonClass N] {D : N → Set U}
  {ν : Measure U} {c : ℝ≥0∞}

theorem domination (md : ∀ n, MeasurableSet (D n)) {ζ : Measure (U × N)}
    (supp : ∀ᵐ y ∂ζ, y.1 ∈ D y.2) (first : ζ.map Prod.fst ≤ c • ν) :
    ζ ≤ c • law ν D := by
  apply Measure.le_iff.mpr
  intro s hs
  let V := {x | 1 ≤ kernel md x s}
  have mv : MeasurableSet V := measurableSet_le measurable_const ((kernel md).measurable_coe hs)
  have h : ζ s ≤ ζ.map Prod.fst V := by
    rw [Measure.map_apply measurable_fst mv]
    apply measure_mono_ae
    filter_upwards [supp] with y hy ys
    change 1 ≤ kernel md y.1 s
    rw [row]
    let n : Fibre D y.1 := ⟨y.2,hy⟩
    refine le_trans ?_ (Measure.le_sum (fun i => Measure.dirac (lab D y.1 i)) n s)
    change 1 ≤ Measure.dirac y s
    rw [Measure.dirac_apply' _ hs,Set.indicator_of_mem ys]
    exact le_rfl
  refine (h.trans (first V)).trans ?_
  rw [Measure.smul_apply,Measure.smul_apply]
  apply mul_le_mul_left'
  rw [← mixture ν md,Measure.bind_apply hs (kernel md).aemeasurable,← lintegral_indicator_one mv]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ V
  · rw [Set.indicator_of_mem h]
    exact h
  · rw [Set.indicator_of_not_mem h]
    exact zero_le _

theorem rows_dominated (md : ∀ n, MeasurableSet (D n)) {R : Kernel (U × N) (U × N)}
    (hyp : ∀ᵐ z ∂law ν D, (∀ᵐ y ∂R z, y.1 ∈ D y.2) ∧ (R z).map Prod.fst ≤ c • ν) :
    ∀ᵐ z ∂law ν D, R z ≤ c • law ν D :=
  hyp.mono fun _ h => domination md h.1 h.2

end Dynamics.Joint.Strip.Labels.Counted
