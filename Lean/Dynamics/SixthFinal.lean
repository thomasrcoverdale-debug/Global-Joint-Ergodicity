import Dynamics.SixthCommon

/-! # Manuscript endpoints and the exact residual implication
Theorem D is a proposition here. Its proof below requires TransportGoal.
The implications from D to A and B have no transport premise. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Join Diagonal Convergence Offset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 1700
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

/-- The graph test uses the common eigenfunction field. A pinned slot is
represented by an auxiliary ergodic generator sampled only at zero. -/
def TheoremD (ι : Type) [Fintype ι] : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y) (r : ℕ → Times ι → ℝ) (M : Set ι),
    (∀ n, Law (r n)) → Single.Moving r M → (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    Single.Pairs ν V r → Single.CommonTests ν V r →
    ∀ f, (∀ i, BM (f i)) → ¬ Single.Test ν V r f → Single.Relation r M

theorem theoremD_iff_graph : TheoremD ι ↔ Single.GraphCriterion ι := by
  constructor
  · intro h Y _ ν _ V r M law moving erg inv co pair pure
    exact h ν V r M law moving erg inv co pair ((Single.common_tests_iff erg inv co).mpr pure)
  · intro h Y _ ν _ V r M law moving erg inv co pair pure
    exact h ν V r M law moving erg inv co pair ((Single.common_tests_iff erg inv co).mp pure)

theorem D_of_transport (h : Single.TransportGoal ι) : TheoremD ι :=
  theoremD_iff_graph.mpr (Single.TransportGoal.graph h)

theorem A_of_D (h : TheoremD (Slots ι)) (hl : ∀ n, Law (ρ n)) :
    GlobalNorm ρ ↔ Cancels ρ :=
  RetainedConstruction.norm_criterion hl
    (Single.GraphCriterion.retained (theoremD_iff_graph.mp h))

theorem B_of_D (h : TheoremD (Slots ι)) (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) : EssentialWeightedConclusion μ U ρ :=
  RetainedConstruction.essential_weighted ac hl
    (Single.GraphCriterion.retained (theoremD_iff_graph.mp h)) he hi co

end Dynamics.JointRotation
