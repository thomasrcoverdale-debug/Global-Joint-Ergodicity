import Dynamics.SixthFinal
import Dynamics.PlusWitness

/-! # A stronger input to the remaining transport proof
ProfileTransport is an open proposition. Failure of a graph test now
produces both the profile matching theorem and the return, with the same
labels, for every conull restriction of the two selected states. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
    {moving : Set ι}

def ProfileTransport (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι),
    (∀ n, Law (r n)) → Moving r M → (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Pairs ν V r → Projected ν V r M →
    ∀ o : Failure ν V r M,
      letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∀ (A : Data ν V r (encode V o.hb) o.u o.s) (B : Obj A.layout)
        [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X] (d : (B.val.base.L 0).X → ℕ → Bool),
        A.ref = Sum.inl o.i → A.chosen = o.i → A.gen = modelTime V o.R o.i →
        Nonempty (Map A.raw B.val) → Rich A.layout B →
        FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
        Failure.ProfiledReturn A B d → Relation r M

theorem ProfileTransport.graph (transport : ProfileTransport ι) : GraphCriterion ι := by
  intro Y _ ν _ V r M law moving erg inv co pairs pure f hf bad
  have pp : Projected ν V r M := by
    rcases moving with h|⟨a,h,ha⟩
    · rw [h]; exact pure
    · rw [h]; exact free_anchor erg inv co pure a ha
  obtain ⟨o,h⟩ := direct_profiled law erg inv co pairs pp hf bad
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,B,_,_,d,ref,chosen,gen,extn,sat,hd,ret⟩ := h
  exact transport ν V r M law moving erg inv co pairs pp o A B d ref chosen gen extn sat hd ret

end Dynamics.JointRotation.Join.Single

namespace Dynamics.JointRotation
open Join Diagonal Convergence Offset
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem D_of_profiles (h : Single.ProfileTransport ι) : TheoremD ι :=
  theoremD_iff_graph.mpr h.graph

theorem A_of_profiles (h : Single.ProfileTransport (Slots ι)) (hl : ∀ n, Law (ρ n)) :
    GlobalNorm ρ ↔ Cancels ρ := A_of_D (D_of_profiles h) hl

theorem B_of_profiles (h : Single.ProfileTransport (Slots ι)) (hl : ∀ n, Law (ρ n))
    (ac : SubsequenceAC ρ) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : EssentialWeightedConclusion μ U ρ :=
  B_of_D (D_of_profiles h) hl ac he hi co
end Dynamics.JointRotation
