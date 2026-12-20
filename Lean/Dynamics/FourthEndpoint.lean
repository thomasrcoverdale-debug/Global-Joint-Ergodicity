import Dynamics.FourthPath
import Dynamics.FourthCases
import Dynamics.FourthFinite
import Dynamics.FourthTransport

/-! Necessary features of a failure of A or of the uniform estimate in B.
For A the sampling laws do not change. For B the conditioning argument
can change the laws, and only countable absolute continuity is asserted. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

namespace Join.Obstruction
open Ordered Ordered.Regression
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

/-- One supporting law, one countable path and one measurable list.
The possible failures are stated for these same objects. -/
def Remaining (o : Obstruction μ U ρ) : Prop :=
  ∃ (θ : ProbabilityMeasure (Slots ι → Model U o.R))
      (ω : Tower.Path (Model U o.R) o.i)
      (η : ProbabilityMeasure (Tower.StatePath (Model U o.R) o.i))
      (γ : ProbabilityMeasure (o.s → Tower.StatePath (Model U o.R) o.i))
      (d : Model U o.R → ℕ → Bool) (κ : Kernel (ℕ → Bool) (Model U o.R))
      (ξ : Kernel (o.s → ℕ → Bool) (o.s → Model U o.R))
      (L : Kernel (ℕ → Bool) (Tower.StatePath (Model U o.R) o.i))
      (J : Kernel (o.s → ℕ → Bool) (o.s → Tower.StatePath (Model U o.R) o.i))
      (χ : o.s → Option (o.s → ℕ) → Model U o.R → ℂ)
      (_ : IsMarkovKernel κ) (_ : IsMarkovKernel ξ) (_ : IsMarkovKernel L) (_ : IsMarkovKernel J),
    Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
    tensorValue (fun j : o.s => sensor j.val) (keep o.s θ) ≠ 0 ∧
    Tower.LimitLift o.hu o.hc (shiftAction o.hb U) o.s θ ω η γ ∧
    RotationData (keep o.s θ) (μ.map (encode U o.hb)) d (fun j : o.s => sensor j.val) κ ξ ∧
    RotationLift (keep o.s θ) (μ.map (encode U o.hb)) d (fun j : o.s => sensor j.val)
      κ ξ γ η.toMeasure Tower.read L J ∧
    ExactList (keep o.s θ) (μ.map (encode U o.hb)) d κ ξ χ ∧
    ¬ o.FinitelyLocated ∧
    (ResidualFibres (keep o.s θ) d (fun j : o.s => sensor j.val) κ ξ ∨
      UncoveredLine ρ (fun a => keep o.s (o.graphs a)) (keep o.s θ)
        (μ.map (encode U o.hb)) d κ χ)

theorem Reduced.remaining {o : Obstruction μ U ρ} (h : o.Reduced) (hl : ∀ n, Law (ρ n))
    (ac : CountableAC ρ) (he : ∀ j, Ergodic (U j) μ) (co : ∀ i j, Commute (U i) (U j)) :
    o.Remaining := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨θ,ω,η,γ,d,κ,ξ,L,J,hκ,hξ,hL,hJ,occ,nz,H,R,T⟩ := h.path hl he co
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  obtain ⟨χ,hχ⟩ := R.dictionary card
  have hf (i : o.s) : BM (sensor (U := U) (R := o.R) i.val) := by
    refine ⟨(sensor_cont _).measurable,1,zero_le_one,fun y => ?_⟩
    apply le_trans _ h.unit.le
    simpa only [sensor,dist_zero_right] using Metric.mem_closedBall.mp (y i.val 1).property
  have side : Sides (μ.map (encode U o.hb)) θ :=
    Occurs.marginal (hu := o.hu) (hc := o.hc) occ
  exact ⟨θ,ω,η,γ,d,κ,ξ,L,J,χ,hκ,hξ,hL,hJ,occ,nz,H,R,T,hχ,
    fun f => f.contradiction hl ac,R.alternative hχ hf hl ac o.minimal.1 (occ.keep o.s)
      (side.keep o.s) (fun a => Sides.keep (pointLaw.sides (hu := o.hu) (hc := o.hc) a) o.s)⟩

end Join.Obstruction

/-- A failure of sufficiency forces one of the two remaining cases for
the actual sampling laws, without any auxiliary construction hypothesis. -/
theorem failure_A (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) (bad : ¬ Global ρ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
        (V : ι → Equiv.Perm Y) (o : Obstruction ν V ρ),
      (∀ i, Ergodic (V i) ν) ∧ (∀ i, Measurable ⇑(V i)⁻¹) ∧
      (∀ i j, Commute (V i) (V j)) ∧ o.Reduced ∧ o.Remaining := by
  by_contra none
  apply bad
  refine (criterion_from_retained hl ?_).mpr hc
  intro Y _ ν _ V he hi co _ o h
  exact (none ⟨Y,_,ν,_,V,o,he,hi,co,h,h.remaining hl (countableAC_of_cancel hl hc) he co⟩).elim

/-- A failure of the uniform estimate forces one of the two cases on
a compact coded system for some admissible laws. -/
theorem failure_B (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (bad : ¬ UniformReduction μ U ρ) :
    ∃ (Y : Type) (V : ι → Equiv.Perm Y) (ν : Measure (Model V 1)) (_ : IsProbabilityMeasure ν)
        (r : ℕ → Times ι → ℝ) (o : Obstruction ν (coded V) r),
      (∀ i j, Commute (V i) (V j)) ∧ (∀ j, Ergodic (coded V j) ν) ∧
      (∀ n, Law (r n)) ∧ CountableAC r ∧ PairTests ν (coded V) r ∧ PureTests ν (coded V) r ∧
      o.Reduced ∧ o.Remaining := by
  by_contra none
  apply bad
  refine RetainedConstruction.uniform hl ac ?_ he hi co
  intro Y V cv ν _ ev r hr ar pair pure o h
  exact (none ⟨Y,V,ν,_,r,o,cv,ev,hr,ar,pair,pure,h,h.remaining hr ar ev (coded_commute cv)⟩).elim

end Dynamics.JointRotation
