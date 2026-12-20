import Dynamics.SixthDiagonalBad

/-! # The marked alternative with an explicit square failure -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered
namespace Obstruction
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1536
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
  {f : Slots ι → Model U o.R → ℂ}

/-- Exact marginal and joint laws, over a single code chosen before
the extraction of any exact product. -/
def RefinedFamily (f : Slots ι → Model U o.R → ℂ) : Prop :=
  ∃ (d : (B.val.base.L 1).X → ℕ → Bool)
    (ξ : Kernel (ℕ → Bool) (o.s → (B.val.base.L 0).X))
    (η : o.s → Kernel (ℕ → Bool) (B.val.base.L 0).X)
    (_ : IsMarkovKernel ξ) (_ : ∀ j, IsMarkovKernel (η j)),
    FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d ∧ Comparison A B d ∧
    (∀ᵐ x ∂(B.val.base.L 1).μ, ξ (d x) = joint B 0 x ∧ ∀ j, η j (d x) = localCell B 0 j x) ∧
    (∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q ∧
      (∫ y, liftedTest A B f o.markedSlot y ∂η o.markedSlot q) = 0) ∧
    (∃ᶠ q in ae ((B.val.base.L 1).μ.map d),
      (∫ y, ∏ j, liftedTest A B f j (y j) ∂ξ q) ≠ 0) ∧
    (Detected ((B.val.base.L 1).μ.map d) ξ η (liftedTest A B f) o.markedSlot ∨
      (Invisible ((B.val.base.L 1).μ.map d) ξ η (liftedTest A B f) o.markedSlot ∧
      A.axis.BadSplit B o.markedSlot (liftedTest A B f)))


theorem CodedFamily.refine_diagonal (h : CodedFamily A B f) (sat : Rich A.layout B)
    (mark : o.Marked o.index f) : RefinedFamily A B f := by
  obtain ⟨d,ξ,η,hξ,hη,hd,comp,eq,good,sig,alt⟩ := h
  refine ⟨d,ξ,η,hξ,hη,hd,comp,eq,good,sig,alt.imp_right fun inv => ⟨inv,?_⟩⟩
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  exact A.axis.invisible_fails_split B o.markedSlot sat A.closed
    (A.legal_empty o.active) card hd eq (good.mono fun _ hq => hq.1)
    (mark.lifted_bm A B) sig inv

end Obstruction
end Dynamics.JointRotation.Join
