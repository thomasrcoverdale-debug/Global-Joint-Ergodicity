import Dynamics.SixthCriterion
import Dynamics.SixthPackedRelation

/-! # One remaining implication for the three open manuscript conclusions
The graph obstruction on a single layout applies to the disjoint sum of
the moving slots. Use the exact reindexing of the doubled law and the
translated finite tests for the complete rounding event. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Join Offset Convergence
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1900
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem no_packed_relation (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ) :
    ¬ Single.Relation (fun n => packed (ρ n)) Set.univ := by
  rintro ⟨J,jt,e,_,rel⟩
  exact excludes_fixed hl ac e (packed_relation e rel)

namespace Join.Single
theorem GraphCriterion.independent (h : GraphCriterion (Slots ι))
    (hl : ∀ n, Law (ρ n)) (ac : CountableAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (pair : PairTests μ U ρ) (pure : PureTests μ U ρ) :
    Independent μ U ρ atTop univ := by
  have erg : ∀ i, Ergodic (useMap U i) μ := by intro i; cases i <;> exact he _
  have inv : ∀ i, Measurable ⇑(useMap U i)⁻¹ := by intro i; cases i <;> exact hi _
  have comm : ∀ i j, Commute (useMap U i) (useMap U j) := by
    intro i j
    cases i <;> cases j <;> exact co _ _
  intro f hf
  apply (packed_test_iff f).mp
  by_contra bad
  exact no_packed_relation hl ac (h μ (useMap U) (fun n => packed (ρ n)) Set.univ
    (fun n => packed_law (hl n)) (.inl rfl) erg inv comm
    (packed_pairs hl pair) (packed_projected hl he hi pure) f hf bad)

theorem GraphCriterion.retained (h : GraphCriterion (Slots ι)) : RetainedConstruction ι := by
  intro Y V cv ν _ ev r law ac pair pure o _
  have ind := h.independent law ac ev (fun j => (coded_inv_cont j).measurable)
    (coded_commute cv) pair pure
  obtain ⟨f,hf,ne⟩ := o.minimal.2.2.2
  have bm (j) : BM (padded o.s f j) := by
    change BM (fun x => padded o.s f j x)
    by_cases hj : j ∈ o.s
    · simpa only [padded,hj,if_true] using hf j
    · simp only [padded,hj,if_false]
      exact ⟨measurable_const,1,zero_le_one,fun _ => norm_one.le⟩
  have sample_eq : sample ν (coded V) r univ (padded o.s f) = sample ν (coded V) r o.s f := by
    funext n
    apply congrArg (expect (twice (r n)))
    funext p
    simp only [values,pad_row]
  have ht := ind _ bm
  rw [sample_eq,pad_product] at ht
  exact (ne (ht.mono_left o.minimal.1).limUnder_eq).elim

theorem TransportGoal.global_criterion (h : TransportGoal (Slots ι)) (hl : ∀ n, Law (ρ n)) :
    GlobalNorm ρ ↔ Cancels ρ := 
  RetainedConstruction.norm_criterion hl (GraphCriterion.retained (TransportGoal.graph h))

theorem TransportGoal.weighted (h : TransportGoal (Slots ι)) (hl : ∀ n, Law (ρ n))
    (ac : SubsequenceAC ρ) (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    EssentialWeightedConclusion μ U ρ :=
  RetainedConstruction.essential_weighted ac hl (GraphCriterion.retained (TransportGoal.graph h)) he hi co

end Join.Single
end Dynamics.JointRotation
