import Dynamics.SixthLatticePinned
import Dynamics.SixthExclude

/-! # The remaining implication for the graph laws

The moving set is either all coordinates or all except one pinned at
zero. An auxiliary commuting ergodic generator may be used at that
position since it is evaluated only at time zero. The transported
relation can only involve moving positions. -/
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

def Moving (ρ : ℕ → Times ι → ℝ) (moving : Set ι) : Prop :=
  moving = Set.univ ∨ ∃ a, moving = {i | i ≠ a} ∧ ∀ n t, ρ n t ≠ 0 → t a = 0

def Relation (ρ : ℕ → Times ι → ℝ) (moving : Set ι) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J ↪ ι), (∀ j, e j ∈ moving) ∧
    Joint.Strip.FixedRelation (fun t j => t (e j)) ρ

def GraphCriterion (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι),
    (∀ n, Law (r n)) → Moving r M → (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Pairs ν V r → Projected ν V r Set.univ →
    ∀ f, (∀ i, BM (f i)) → ¬ Test ν V r f → Relation r M

def TransportGoal (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι),
    (∀ n, Law (r n)) → Moving r M → (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Pairs ν V r → Projected ν V r M →
    ∀ o : Failure ν V r M,
      letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∀ (A : Data ν V r (encode V o.hb) o.u o.s) (B : Obj A.layout)
        [Nonempty (B.val.base.L 0).X] (d : (B.val.base.L 0).X → ℕ → Bool),
        A.ref = Sum.inl o.i → A.chosen = o.i → A.gen = modelTime V o.R o.i →
        Nonempty (Map A.raw B.val) → Rich A.layout B →
        FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d →
        Failure.SelectedReturn A B d → Relation r M

theorem TransportGoal.graph (transport : TransportGoal ι) : GraphCriterion ι := by
  intro Y _ ν _ V r M law moving erg inv co pairs pure f hf bad
  have pp : Projected ν V r M := by
    rcases moving with h|⟨a,h,ha⟩
    · rw [h]; exact pure
    · rw [h]; exact free_anchor erg inv co pure a ha
  obtain ⟨o,h⟩ := direct_projected law erg inv co pairs pp hf bad
  letI : CompactSpace (Metric.closedBall (0:ℂ) o.R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨A,B,_,d,ref,chosen,gen,extn,sat,hd,ret⟩ := h
  exact transport ν V r M law moving erg inv co pairs pp o A B d ref chosen gen extn sat hd ret

end Dynamics.JointRotation.Join.Single
