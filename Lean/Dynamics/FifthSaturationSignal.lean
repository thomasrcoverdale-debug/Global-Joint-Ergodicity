import Dynamics.FifthSaturationEnd
import Dynamics.FourthSquare
import Dynamics.FifthKernelState

/-! The original tuple signal survives every admissible extension.
Equality of integrated laws is first tested on continuous observables.
Consequently arbitrary measurable products are preserved, including the
centered replacement used at the marked coordinate. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered
open Saturation.Inverse.Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

def tuple (x : State ι K 1) : Slots ι → K := fun j => x.2 (fun _ => j)

omit [CompactSpace K] [MetrizableSpace K] in
theorem tuple_meas : Measurable (tuple (ι := ι) (K := K)) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd

theorem Dist.tuple_law {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {τ : Measure (Label ι K 1)} (hτ : Dist hu hc ρ u τ)
    {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]
    (hn : NestedLimit (fun n => twice (ρ n)) u (pointLaw hu hc) ν) :
    MeasurePreserving tuple (initial τ) ν := by
  letI : MeasurableSpace (ProbabilityMeasure (Slots ι → K)) := borel _
  letI : BorelSpace (ProbabilityMeasure (Slots ι → K)) := ⟨rfl⟩
  haveI := hτ.1
  obtain ⟨δ,hδ,lim,bar,_⟩ := hn
  haveI := hδ
  have hf : MeasurePreserving (flatten (ι := ι) (K := K)) τ δ := by
    refine ⟨flatten_cont.measurable,measure_ext fun G hG => ?_⟩
    erw [integral_map flatten_cont.measurable.aemeasurable hG.aestronglyMeasurable,
      hτ.2 _ (hG.comp flatten_cont),avg,avg]
    simp only [Function.comp_apply,flatten_atom]
    exact (lim _ hG).limUnder_eq
  refine ⟨tuple_meas,measure_ext fun F hF => ?_⟩
  let L := fun t : ProbabilityMeasure (Slots ι → K) => ∫ y, F y ∂t.toMeasure
  have hL : Continuous L := continuous_law_test hF
  have ht : Continuous (tuple (ι := ι) (K := K)) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  have hi : Integrable (F ∘ tuple) (τ ⊗ₘ draw) :=
    (hF.comp ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  erw [integral_map tuple_meas.aemeasurable hF.aestronglyMeasurable,
    Measure.integral_compProd hi,← bar F hF,← hf.map_eq,
    integral_map hf.measurable.aemeasurable hL.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with θ
  unfold L flatten
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_pi_lambda _ fun _ => measurable_pi_apply _).aemeasurable
      hF.aestronglyMeasurable]
  rfl

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Obstruction
open Ordered Saturation.Inverse.Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  (o : Obstruction μ U ρ) [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)

def signalView (x : (B.val.base.L 1).X) : Slots ι → Model U o.R :=
  tuple (B.val.base.observe 1 x)

theorem signalView_local (x : (B.val.base.L 1).X) (j : Slots ι) :
    o.signalView A B x j = A.originalZero B (B.val.base.face (A.layout.last 0 j) x) := by
  have h := B.property.original (A.layout.last 0 j) x
  unfold Data.originalZero
  rw [← h]
  change o.signalView A B x j =
    Data.root (A.face (.fix (.identity 0) j) 1 (B.val.base.observe 1 x))
  rw [A.last_face]
  have e : (fun _ : Fin 1 => j) = Fin.snoc Fin.elim0 j := by
    funext i
    rw [Subsingleton.elim i (Fin.last 0)]
    exact (Fin.snoc_last (α := fun _ => Slots ι) j Fin.elim0).symm
  change (B.val.base.observe 1 x : State ι (Model U o.R) 1).2 (fun _ => j) = _
  rw [e]
  rfl

theorem signal_projection :
    MeasurePreserving (o.signalView A B) (B.val.base.L 1).μ o.ν := by
  haveI := o.probability
  exact ((A.dist 1).tuple_law o.nested).comp (B.val.base.original 1)

theorem signal_integral (F : (Slots ι → Model U o.R) → ℂ) (hF : Measurable F) :
    (∫ x, F (o.signalView A B x) ∂(B.val.base.L 1).μ) = ∫ y, F y ∂o.ν := by
  have h := o.signal_projection A B
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

theorem signal_product (f : Slots ι → Model U o.R → ℂ) (hf : ∀ j, Measurable (f j)) :
    (∫ x, ∏ j ∈ o.s, f j (o.signalView A B x j) ∂(B.val.base.L 1).μ) =
      ∫ y, ∏ j ∈ o.s, f j (y j) ∂o.ν :=
  o.signal_integral A B (fun y => ∏ j ∈ o.s, f j (y j))
    (o.s.measurable_prod fun j _ => (hf j).comp (measurable_pi_apply _))
end Dynamics.JointRotation.Join.Obstruction
