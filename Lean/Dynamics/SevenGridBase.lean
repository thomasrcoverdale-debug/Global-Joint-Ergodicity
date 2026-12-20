import Dynamics.SevenGridTarget
import Dynamics.SevenOpColumns

/-! # Conditional square law before any choice of profiles or labels -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1700

variable {U Q Y I N Ω R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ] [IsMarkovKernel κ]
  [StandardBorelSpace Q] [Nonempty Q]
  {C : Q → R}

def GridLaw (ξ : Kernel Q (I → Y)) {e : I → Q → U} (me : ∀ i, Measurable (e i))
    (mC : Measurable C) (p q : I → Ω → Q) (α β : Measure Q) : Prop :=
  ∃ (_ : IsProbabilityMeasure β) (η : Measure Ω),
    (∀ i, MeasurePreserving (p i) η α) ∧
    (∀ i, MeasurePreserving (q i) η β) ∧
    (∀ᵐ w ∂η, (∀ i j, e j (p i w) = e i (q j w)) ∧
      ExactGrid (fun i => ξ (p i w)) (fun i => ξ (q i w))) ∧
    ∀ a i j : I, i ≠ j →
      η.map (fun w => (p a w,C (q i w),C (q j w))) =
        α ⊗ₘ Counted.columns β (e a) (me i) (me j) mC

theorem FixedBase.reindex_at [Countable N] [StandardBorelSpace U]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E)
    (part : ProfilePartition ν ρ D E S P) (A : Set Q)
    (mC : Measurable C) (p q : I → Ω → Q) :
    ∀ᵐ t ∂ρ, t ∈ A → ∀ᵐ b ∂ρ, b ∈ A → GridLaw ξ h.meas mC p q (π t) (π b) →
      ∃ η : Measure Ω, (∀ i, MeasurePreserving (p i) η (π t)) ∧
        (∀ i, MeasurePreserving (q i) η (π b)) ∧
        (∀ᵐ ω ∂η, ReindexGrid ρ ξ e L D E A (fun i => p i ω) (fun i => q i ω)) ∧
        ∀ a i j : I, i ≠ j →
          η.map (fun w => (p a w,C (q i w),C (q j w))) =
            π t ⊗ₘ Counted.columns (π b) (e a) (h.meas i) (h.meas j) mC := by
  filter_upwards [h.matching_rows part A] with t ht ta
  filter_upwards [h.matching_rows part A] with b hb ba law
  obtain ⟨_,η,hp,hq,good,triple⟩ := law
  refine ⟨η,hp,hq,?_,triple⟩
  filter_upwards [good,ae_all_iff.mpr fun i => (hp i).quasiMeasurePreserving.ae (ht ta),
    ae_all_iff.mpr fun j => (hq j).quasiMeasurePreserving.ae (hb ba)] with ω hg r c
  exact reindex_grid (p := fun i => p i ω) (q := fun j => q j ω) hg.1 r c hg.2

end Dynamics.JointRotation.Join.Profiles
