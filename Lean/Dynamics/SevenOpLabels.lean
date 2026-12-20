import Dynamics.SevenOpNames
import Dynamics.SevenLiftCountFamily
import Dynamics.SevenLiftCountBound

/-! # Reading operator transports on every active label
A conull identity for the counted pair law yields one simultaneous
identity at every label, even for infinite lists. -/
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.Joint.Support
open scoped Dynamics.JointRotation.Plane.Strong
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000

variable {X N Q B H : Type} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Q]
    [MeasurableSpace B] [Countable N] [MeasurableSingletonClass N]
    {D : N → Set X} {ν : Measure X}

theorem all_labels [MeasurableSingletonClass X] (md : ∀ n, MeasurableSet (D n)) {p : X × N → Prop}
    (h : ∀ᵐ z ∂law ν D, p z) :
    ∀ᵐ x ∂ν, ∀ n, x ∈ D n → p (x,n) := by
  rw [← mixture ν md] at h
  filter_upwards [Measure.ae_ae_of_ae_comp h] with x hx n hn
  rw [row md x] at hx
  let i : Fibre D x := ⟨n,hn⟩
  have hz := (ae_mono (Measure.le_sum (fun j => Measure.dirac (lab D x j)) i)) hx
  rw [ae_dirac_eq] at hz
  exact hz

variable [StandardBorelSpace X] [StandardBorelSpace Q] [Nonempty Q]
  {π : Kernel B Q} [IsMarkovKernel π] {x : Q → X} {Y : Q × N → X × N}
  {μ : Measure B}

theorem input_labels (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x)
    (mY : Measurable Y) (hx : ∀ᵐ b ∂μ, MeasurePreserving x (π b) ν)
    {p : B → (X × N) × X × N → Prop}
    (h : ∀ᵐ b ∂μ, ∀ᵐ z ∂law ν D ⊗ₘ atGlobal (globalMove π mx mY) b, p b z) :
    ∀ᵐ b ∂μ, ∀ᵐ q ∂π b, ∀ n, x q ∈ D n → p b ((x q,n),Y (q,n)) := by
  filter_upwards [hx,h] with b hb h'
  rw [Measure.compProd_congr (globalMove_eq π D mx mY b hb),move_pair md hb mY] at h'
  have hp := ae_of_ae_map ((source_meas mx).prodMk mY).aemeasurable h'
  exact all_labels (D := pull D x) (fun n => mx (md n)) hp

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]

theorem transport_labels (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x)
    (mY : Measurable Y) (hx : ∀ᵐ b ∂μ, MeasurePreserving x (π b) ν)
    {w : X × N → H} (mw : Measurable w)
    {L : B → H ≃ₗᵢ[ℂ] H} (mL : Measurable L)
    (h : ∀ᵐ b ∂μ, ∀ᵐ z ∂law ν D ⊗ₘ atGlobal (globalMove π mx mY) b,
      w z.2 = L b (w z.1)) :
    ∀ᵐ z ∂μ ⊗ₘ π, ∀ n, x z.2 ∈ D n → w (Y (z.2,n)) = L z.1 (w (x z.2,n)) := by
  have ev := input_labels md mx mY hx h
  refine Measure.ae_compProd_of_ae_ae ?_ ev
  simp only [Set.setOf_forall, imp_iff_not_or, Set.setOf_or]
  apply MeasurableSet.iInter
  intro n
  refine ((mx.comp measurable_snd) (md n)).compl.union (measurableSet_eq_fun ?_ ?_)
  · exact mw.comp (mY.comp (measurable_snd.prodMk measurable_const))
  · exact JointRotation.Plane.Strong.apply_continuous.measurable.comp
      ((mL.comp measurable_fst).prodMk
        (mw.comp ((mx.comp measurable_snd).prodMk measurable_const)))

end Dynamics.Joint.Strip.Labels.Counted
