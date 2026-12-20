import Dynamics.SevenOrbitFibre
import Dynamics.FifthTransportProfile

/-! # Exact products and appearance commute with every common time -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1700
variable {I Γ : Type} [Group Γ] [Countable Γ] {A : Ground I Γ} {T : A.Tests}
    (B : Obj (A.layout T))

theorem timeArrow_exact :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ g a, ExactProduct (joint B 0 (timeArrow B 1 g p)) a →
      ExactProduct (joint B 0 p) (fun j x => a j (timeArrow B 0 g x)) := by
  filter_upwards [timeArrow_joint B] with p hp g a ha
  obtain ⟨ma,ua,z,hz,ea⟩ := ha
  exact ⟨fun i => (ma i).comp (timeArrow_pres B 0 g).measurable, fun i _ => ua i _,
    z,hz,(hp g).quasiMeasurePreserving.ae ea⟩

theorem timeArrow_pull :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ g i f,
      Appears (joint B 0 (timeArrow B 1 g p)) i (localCell B 0 i (timeArrow B 1 g p)) f →
      Appears (joint B 0 p) i (localCell B 0 i p) (fun x => f (timeArrow B 0 g x)) := by
  filter_upwards [timeArrow_exact B,timeArrow_local B] with p he hl g i f hf
  obtain ⟨a,ha,e⟩ := hf
  exact ⟨_,he g a ha,e.pull (hl i g)⟩

theorem timeArrow_appearance :
    ∀ᵐ p ∂(B.val.base.L 1).μ, ∀ g i f,
      Appears (joint B 0 p) i (localCell B 0 i p) (fun x => f (timeArrow B 0 g x)) ↔
      Appears (joint B 0 (timeArrow B 1 g p)) i (localCell B 0 i (timeArrow B 1 g p)) f := by
  have back (g : Γ) := (timeArrow_pres B 1 g).quasiMeasurePreserving.ae (timeArrow_pull B)
  filter_upwards [timeArrow_pull B, ae_all_iff.mpr back] with p hp hb g i f
  refine ⟨fun h => ?_,hp g i f⟩
  have h' := hb g g⁻¹ i (fun x => f (timeArrow B 0 g x))
  simp only [← timeArrow_mul,mul_inv_cancel,inv_mul_cancel,timeArrow_one] at h'
  exact h' h

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
