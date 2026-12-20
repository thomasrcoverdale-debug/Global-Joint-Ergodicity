import Dynamics.SixthLatticeEnd
import Dynamics.FourthCondition

/-! # Saturated return events suffice to condition the source action
We use only a countable family of return events, so the measure produced
below need not be an ergodic component. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {U : Type} [MeasurableSpace U] [StandardBorelSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ]

theorem return_cell (Γ : Type) [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddAction Γ U] [MeasurableVAdd Γ U] [VAddInvariantMeasure Γ U μ]
    {I : Type} [Countable I] (H : I → Set U) (mH : ∀ i, MeasurableSet (H i))
    {E : Set U} (mE : MeasurableSet E) (pE : 0 < μ E)
    {P : U → Prop} (good : ∀ᵐ u ∂μ, P u) :
    ∃ ν : Measure U, IsProbabilityMeasure ν ∧ VAddInvariantMeasure Γ U ν ∧
      0 < ν E ∧ (∀ᵐ u ∂ν, P u) ∧
      ∀ i, 0 < ν (H i) → ∀ᵐ u ∂ν, ∃ g : Γ, g +ᵥ u ∈ H i := by
  haveI : Nonempty U := ⟨good.exists.choose⟩
  let W i := ⋃ g : Γ, (g +ᵥ ·) ⁻¹' H i
  have mw i : MeasurableSet (W i) := MeasurableSet.iUnion fun g =>
    (measurePreserving_vadd g μ).measurable (mH i)
  have inv (g : Γ) i u : g +ᵥ u ∈ W i ↔ u ∈ W i := by
    constructor
    · intro hu
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨h+g,show (h+g) +ᵥ u ∈ H i by rw [add_vadd]; exact hh⟩
    · intro hu
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨h-g,show (h-g) +ᵥ (g +ᵥ u) ∈ H i by
        rw [← add_vadd,sub_add_cancel]; exact hh⟩
  let d := fun u i => (W i).indicator (fun _ => (1 : ℕ)) u
  have md : Measurable d := measurable_pi_lambda _ fun i =>
    measurable_const.indicator (mw i)
  have eq g (u : U) : d ((g : Γ) +ᵥ u) = d u := by
    ext i
    simp [d,Set.indicator,inv]
  have ae (g : Γ) : ∀ᵐ z ∂μ.map d, MeasurePreserving (g +ᵥ ·) (cells μ d z) (cells μ d z) :=
    cells.of_link md (measurePreserving_vadd g μ) measurable_id md (ae_of_all _ (eq g))
      ⟨id,measurable_id,ae_of_all _ fun u => (eq g u).symm⟩
  have all := Measure.ae_ae_of_ae_comp
    (show ∀ᵐ u ∂cells μ d ∘ₘ μ.map d, P u by rw [← cells.mixture md]; exact good)
  by_contra hn
  apply pE.ne'
  have zero : ∀ᵐ z ∂μ.map d, cells μ d z E = 0 := by
    filter_upwards [all,cells.read (η := μ) md,ae_all_iff.mpr ae] with z hz read mp
    by_contra nz
    refine hn ⟨_,inferInstance,⟨fun g _ hs => (mp g).measure_preimage hs.nullMeasurableSet⟩,
      pos_iff_ne_zero.mpr nz,hz,fun i hi => ?_⟩
    have t : z i = (1 : ℕ) := by
      by_contra nt
      apply hi.ne'
      suffices hall : ∀ᵐ u ∂cells μ d z, u ∉ H i by simpa [ae_iff] using hall
      filter_upwards [read] with u hu hh
      apply nt
      have hw : u ∈ W i := Set.mem_iUnion.mpr ⟨0,show (0:Γ) +ᵥ u ∈ H i by rwa [zero_vadd]⟩
      rw [← hu]
      exact Set.indicator_of_mem hw _
    filter_upwards [read] with u hu
    have hw : u ∈ W i := by
      by_contra hw
      rw [← hu] at t
      simp [d,hw] at t
    exact Set.mem_iUnion.mp hw
  calc
    μ E = (cells μ d ∘ₘ μ.map d) E := congrArg (fun m : Measure U => m E) (cells.mixture md)
    _ = 0 := by
      rw [Measure.bind_apply mE (cells μ d).aemeasurable,lintegral_congr_ae zero,lintegral_zero]

end Dynamics.JointRotation.Join
