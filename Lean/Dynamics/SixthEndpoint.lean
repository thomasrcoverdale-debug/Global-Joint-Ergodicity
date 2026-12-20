import Dynamics.SixthUngroupDetect
import Dynamics.SixthTransportReadable
import Dynamics.FifthCoded
import Dynamics.FifthSquareCanonical
import Dynamics.FifthSaturationCell
import Dynamics.FifthMeanSuffix
import Dynamics.FifthSaturationPrefix
import Dynamics.FourthEndpoint

/-! Consequences of an actual failure of A or B on a common enlarged system. -/
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 2000000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

namespace Join.Obstruction
open Ordered Saturation.Inverse.Ordered
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

/-- All the conditional laws and all the square statements below use
the same extension and the same marked generator. -/
def DetectedStage (o : Obstruction μ U ρ) : Prop :=
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  ∃ (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
    (f : Slots ι → Model U o.R → ℂ),
    A.ref = o.i ∧ A.chosen = o.index ∧ A.gen = modelTime U o.R o.index ∧
    Nonempty (Map A.raw B.val) ∧ Rich A.layout B ∧
    (∀ R c, Axis.Legal A.layout R c → Admissible A.layout (A.axis.rolled B R c)) ∧
    (∀ n P L M R J N, Axis.Groups o.s P L M → Axis.Groups o.s R J N →
      ∀ᵐ w ∂(B.val.base.L (n+2)).μ, A.axis.CanonicalSquare B n P L M R J N
        (condExpKernel (B.val.base.L (n+2)).μ (B.val.base.L (n+2)).H w)) ∧
    o.Marked o.index f ∧
    (∫ y, o.test y ∂o.ν) = 2 * ∫ x, response A B f x ∂(B.val.base.L 1).μ ∧
    DetectedFamily A B f ∧
    (∀ i j : o.s, ∀ᵐ w ∂(B.val.base.L 2).μ, A.axis.FullCommon B i j w) ∧
    (∀ (Good : (B.val.base.L 1).X → Prop), (∀ᵐ w ∂(B.val.base.L 1).μ, Good w) →
      ∀ {J : Type} [Countable J] (P : J → Set (B.val.base.L 1).X), (∀ j, MeasurableSet (P j)) →
      ∃ w, Good w ∧ GoodGlobal A B w ∧
        tensorValue (fun j : o.s => f j.val) (keep o.s (globalPoint A B w)) ≠ 0 ∧
        RobustProfiles (baseFibre A B w) P w ∧
        Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n))
          (fun p => ‖∫ y, ∏ i : o.s, f i.val (A.originalZero B (A.translateZero B p i y))
            ∂A.bottom B w‖))) ∧
    (∀ᵐ y ∂(B.val.base.L 0).μ,
      let κ := condExpKernel (B.val.base.L 0).μ (B.val.base.L 0).H y
      ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n w => f o.i (A.originalZero B (A.timeZero B n w))) N z) atTop (𝓝 0)) ∧
    ∃ θ : ProbabilityMeasure (Slots ι → Model U o.R),
      Occurs (fun n => twice (ρ n)) o.u o.graphs θ ∧
      tensorValue (fun j : o.s => f j.val) (keep o.s θ) ≠ 0

theorem Reduced.detected_stage {o : Obstruction μ U ρ} (h : o.Reduced)
    (hl : ∀ n, Law (ρ n)) (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pure : PureTests μ U ρ) : o.DetectedStage := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,_,ref,chosen,gen,_⟩ := o.saturated_rolls hl co
  obtain ⟨B,extn,sat,roll,_⟩ := A.rich_saturation
  obtain ⟨f,mark⟩ := h.marked hl he hi co pure o.index
  refine ⟨A,B,f,ref,chosen,gen,extn,sat,roll,?_,mark,mark.response_integral A B,
    mark.detected_family A B gen sat,?_,?_,mark.extension_square A B gen,mark.support⟩
  · intro n P L M R J N rows cols
    exact A.axis.canonical_square B n P L M R J N sat.sat A.closed rows cols
  · intro i j
    have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
    exact A.axis.full_common B i j sat.sat A.closed (A.legal_empty i.property)
      (A.legal_empty j.property) card
  · intro _ hg J inst P hP
    exact mark.conditional_return A B extn hg P hP
end Join.Obstruction

theorem detected_failure_A (hl : ∀ n, Law (ρ n)) (hc : Cancels ρ) (bad : ¬ Global ρ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
        (V : ι → Equiv.Perm Y) (o : Obstruction ν V ρ),
      (∀ i, Ergodic (V i) ν) ∧ (∀ i, Measurable ⇑(V i)⁻¹) ∧
      (∀ i j, Commute (V i) (V j)) ∧ o.Reduced ∧ o.Remaining ∧ o.DetectedStage := by
  obtain ⟨Y,mY,ν,hν,V,o,he,hi,co,h,r⟩ := failure_A hl hc bad
  have pure := pure_of_control hl (μ := ν) (U := V) (fun z _ => hc z) he hi
  exact ⟨Y,mY,ν,hν,V,o,he,hi,co,h,r,h.detected_stage hl he hi co pure⟩

theorem detected_failure_B (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ j, Ergodic (U j) μ) (hi : ∀ j, Measurable ⇑(U j)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (bad : ¬ UniformReduction μ U ρ) :
    ∃ (Y : Type) (V : ι → Equiv.Perm Y) (ν : Measure (Model V 1)) (_ : IsProbabilityMeasure ν)
        (r : ℕ → Times ι → ℝ) (o : Obstruction ν (coded V) r),
      (∀ i j, Commute (V i) (V j)) ∧ (∀ j, Ergodic (coded V j) ν) ∧
      (∀ n, Law (r n)) ∧ CountableAC r ∧ PairTests ν (coded V) r ∧ PureTests ν (coded V) r ∧
      o.Reduced ∧ o.Remaining ∧ o.DetectedStage := by
  obtain ⟨Y,V,ν,hν,r,o,cv,ev,hr,ar,pair,pure,h,rem⟩ := failure_B hl ac he hi co bad
  exact ⟨Y,V,ν,hν,r,o,cv,ev,hr,ar,pair,pure,h,rem,h.detected_stage hr ev
    (fun j => (coded_inv_cont j).measurable) (coded_commute cv) pure⟩

end Dynamics.JointRotation

