import Dynamics.FifthDisjoint
import Dynamics.FifthPureCode
import Dynamics.FifthMeanInitial
import Dynamics.ThirdCore

/-! # The distal projection of an actual minimal joining
The observation map only needs to factor one generator for this result.
The original transformations still obey the joint hypotheses. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace Dynamics.JointRotation.Join
open Diagonal Saturation.Inverse.Relative Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)}
  [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
  [TopologicalSpace.MetrizableSpace K] [mK : MeasurableSpace K] [BorelSpace K]
  {code : X → K} {ν : Measure (Slots ι → K)} [IsProbabilityMeasure ν]

theorem GraphLimit.distal_product (hg : GraphLimit μ U ρ u code ν)
    (hs : Minimal μ U ρ u s) (hl : ∀ n, Law (ρ n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pure : PureTests μ U ρ) (hc : Measurable code)
    (i : ι) (S : Equiv.Perm K) (ct : ∀ z : ℤ, Continuous ⇑(S ^ z))
    (eq : ∀ (n : ℤ) x, code ((U i ^ n) x) = (S ^ n) (code x))
    {j : Slots ι} (hj : j ∈ s)
    (f : (Slots ι → K) → ℝ)
    (hf : StronglyMeasurable[MeasurableSpace.pi.comap
      (fun y : Slots ι → K => fun l : ↥(s.erase j) => y l.val)] f) :
    ν[f|(distalField (μ.map code) S).comap (fun y => y j)] =ᵐ[ν]
      fun _ => ∫ y, f y ∂ν := by
  let q := fun y : Slots ι → K => y j
  let p := fun y : Slots ι → K => fun l : ↥(s.erase j) => y l.val
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map hc.aemeasurable
  have hu l := Pres.of_ergodic (he l) (hi l)
  have mS : Measurable S := by simpa using (ct 1).measurable
  have iS : Measurable ⇑S⁻¹ := by simpa using (ct (-1)).measurable
  have sem : Function.Semiconj code (U i) S := fun x => by simpa using eq 1 x
  have hcode : MeasurePreserving code μ (μ.map code) := ⟨hc,rfl⟩
  have eS : Ergodic S (μ.map code) := by
    refine ⟨⟨mS,?_⟩,hcode.preErgodic_of_preErgodic_conjugate (he i).toPreErgodic sem⟩
    rw [Measure.map_map mS hc,← sem.comp_eq,← Measure.map_map hc
      (he i).toMeasurePreserving.measurable,(he i).toMeasurePreserving.map_eq]
  have hq : MeasurePreserving q ν (μ.map code) :=
    ⟨measurable_pi_apply _,hg.marginal hc hl hu hs.1 j⟩
  have hp : MeasurePreserving p ν (Measure.pi (fun _ => μ.map code)) :=
    ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),
      hg.proper_law hc hs.1 (hs.2.2.1 _ (erase_ssubset hj))⟩
  have a : PureRectangles ν (μ.map code) S q p :=
    hg.pure_real hs hl he hi co pure hc i S eS iS (fun n x => (eq n x).symm) hj
  let T := fun (n : ℕ) (y : Slots ι → K) l => S^[n] (y l)
  have ht (n) : MeasurePreserving (T n) ν ν := by
    simpa only [T,zpow_natCast,Equiv.Perm.coe_pow] using
      hg.invariant hu co i n ⇑(S ^ (n:ℤ)) (ct n) (eq n)
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  haveI : StandardBorelSpace K := inferInstance
  exact a.disjoint hp hq (Pres.of_ergodic eS iS) ht
    (fun _ _ _ => rfl) (fun _ _ => rfl) f hf

namespace Obstruction
variable (o : Obstruction μ U ρ)

/-- The same time action will be used on the lifted array system. -/
theorem marked_product (hl : ∀ n, Law (ρ n)) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (pure : PureTests μ U ρ) (i : ι) (f : (Slots ι → Model U o.R) → ℝ)
    (hf : StronglyMeasurable[MeasurableSpace.pi.comap
      (fun y : Slots ι → Model U o.R => fun l : ↥(o.s.erase o.i) => y l.val)] f) :
    o.ν[f|(distalField (μ.map (encode U o.hb)) (modelTime U o.R i)).comap (fun y => y o.i)]
      =ᵐ[o.ν] fun _ => ∫ y, f y ∂o.ν := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI := o.probability
  exact o.graph.distal_product o.minimal hl he hi co pure o.hc i _
    (modelTime_cont U o.R i) (modelTime_eq o.hb U i) o.active f hf

end Obstruction
end Dynamics.JointRotation.Join

