import Dynamics.SixthDiagonalTransfer
import Dynamics.SixthDiagonalSpan

/-! # Applying the draw argument to the same code as the signal -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  {d : (B.val.base.L 1).X → ℕ → Bool}
  {ξ : Kernel (ℕ → Bool) (D.support → (B.val.base.L 0).X)} [IsMarkovKernel ξ]
  {η : D.support → Kernel (ℕ → Bool) (B.val.base.L 0).X} [∀ j, IsMarkovKernel (η j)]
  {f : D.support → (B.val.base.L 0).X → ℂ}

/-- Only pairs of signal laws need to be compared. No convergence of
a chosen diagonal sequence or joint measurable names for the spans
are among the hypotheses. -/
theorem exclusion
    (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (hd : FactorCode (B.val.base.L 1).μ (B.val.base.L 1).H d)
    (hξ : ∀ᵐ w ∂(B.val.base.L 1).μ, ξ (d w) = joint B 0 w ∧
      ∀ j, η j (d w) = localCell B 0 j w)
    (reg : ∀ᵐ q ∂(B.val.base.L 1).μ.map d, AllProper ξ η q)
    (hf : ∀ j, BM (f j)) (sig : ∃ᶠ q in ae ((B.val.base.L 1).μ.map d), Signal f (ξ q))
    (span : ∀ᵐ x ∂(B.val.base.L 2).μ, RelevantCross i f (joint B 0 (a.row B 1 i x))
      (joint B 0 (diagColumn B i x)) ((B.val.base.L 0).posterior (a.meet B 0 i i x))) :
    ¬ Invisible ((B.val.base.L 1).μ.map d) ξ η f i := by
  obtain ⟨ν,k,κ,_,_,_,mix,localEq,pair⟩ :=
    a.on_diagonal_draws B i sat closed ok hd hξ (RelevantCross i f) span
  refine not_invisible_of_draws hf mix ?_ pair sig
  filter_upwards [localEq,fibre_transfer mix reg] with t ht rt
  filter_upwards [ht,rt] with q hq rq
  exact ⟨hq,by rw [← hq]; exact rq.1 i⟩

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
