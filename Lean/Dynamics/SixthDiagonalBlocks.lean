import Dynamics.SixthUngroupBlocks
import Dynamics.SixthDiagonalEnd

/-! # Branches for the actual singleton blocks
Both split coordinates are fixed before choosing a square sample. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse.Ordered

namespace Saturation.Inverse.Ordered.Axis
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {f : D.support → (B.val.base.L 0).X → ℂ}

def BadBlock (f : D.support → (B.val.base.L 0).X → ℂ) : Prop :=
  ∃ l t : Others i, ∃ᶠ x in ae (B.val.base.L 2).μ,
    Signal f (a.atRow B i x) ∧ Signal f (atCol B i x) ∧ ¬ a.BlockPair B i i l t x

theorem BadSplit.to_block (bad : a.BadSplit B i f) : a.BadBlock B i f := by
  obtain ⟨l,t,h⟩ := bad
  exact ⟨l,t,h.mono fun x hx =>
    ⟨hx.1,hx.2.1,fun hb => hx.2.2 (a.blockPair_to_split B i i l t x hb)⟩⟩

theorem no_bad_of_blocks
    (pairs : ∀ l t : Others i, ∀ᵐ x ∂(B.val.base.L 2).μ,
      Signal f (a.atRow B i x) → Signal f (atCol B i x) → a.BlockPair B i i l t x) :
    ¬ a.BadBlock B i f := by
  rintro ⟨l,t,h⟩
  exact h ((pairs l t).mono fun _ hx hbad => hbad.2.2 (hx hbad.1 hbad.2.1))

end Saturation.Inverse.Ordered.Axis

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
def DetectedFamily (f : Slots ι → Model U o.R → ℂ) : Prop :=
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
    Detected ((B.val.base.L 1).μ.map d) ξ η (liftedTest A B f) o.markedSlot

theorem RefinedFamily.detect_or_bad_block (h : RefinedFamily A B f) :
    DetectedFamily A B f ∨ A.axis.BadBlock B o.markedSlot (liftedTest A B f) := by
  obtain ⟨d,ξ,η,hξ,hη,hd,comp,eq,good,sig,alt⟩ := h
  rcases alt with hit | ⟨_,bad⟩
  · exact .inl ⟨d,ξ,η,hξ,hη,hd,comp,eq,good,sig,hit⟩
  · exact .inr (bad.to_block A.axis B o.markedSlot)

theorem RefinedFamily.detect_of_no_block (h : RefinedFamily A B f)
    (good : ¬ A.axis.BadBlock B o.markedSlot (liftedTest A B f)) :
    DetectedFamily A B f :=
  (h.detect_or_bad_block A B).resolve_right good

theorem CodedFamily.detect_of_block_pairs (h : CodedFamily A B f)
    (sat : Rich A.layout B) (mark : o.Marked o.index f)
    (pairs : ∀ l t : Others o.markedSlot, ∀ᵐ x ∂(B.val.base.L 2).μ,
      Signal (liftedTest A B f) (A.axis.atRow B o.markedSlot x) →
      Signal (liftedTest A B f) (Axis.atCol B o.markedSlot x) →
      A.axis.BlockPair B o.markedSlot o.markedSlot l t x) :
    DetectedFamily A B f :=
  (h.refine_diagonal A B sat mark).detect_of_no_block A B
    (A.axis.no_bad_of_blocks B o.markedSlot pairs)

end Obstruction
end Dynamics.JointRotation.Join
