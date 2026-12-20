import Dynamics.SixthUngroup
import Dynamics.FifthJointCells
import Dynamics.FifthKernelFactor
import Dynamics.FifthSaturationCell

/-! # Actual row and column projections on a saturated square
The column comparison is an instance of the proper-family law. The
row comparison follows by applying saturation to the empty roll. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Plane Plane.Shared Relative
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1400000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (n : ℕ)

theorem Axis.row_kernel (c : I) (sat : Saturated D B)
    (closed : a.ClosedTests) (ok : Axis.Legal D ∅ c) :
    ∀ᵐ w ∂(B.val.base.L (n+1)).μ, MeasurePreserving (a.row B n c)
      ((B.val.base.L (n+1)).posterior w) ((B.val.base.L n).posterior (a.row B n c w)) := by
  apply kernel_of_regression (B.val.base.L (n+1)).sub (B.val.base.L n).sub
    (B.val.base.preserve (a.first n c))
  intro f mf bf
  obtain ⟨b,hb⟩ := bf
  have hf : MemLp f 2 (B.val.base.L n).μ :=
    MemLp.of_bound mf.aestronglyMeasurable b (ae_of_all _ hb)
  let Y : Obj D := ⟨_,a.admissible B ∅ c sat closed ok⟩
  have h := Family.Saturated.real
    (D := family D (fun _ => ⟨n,Field.param⟩)) (b := B) (c := Y)
    (sat.named _ (parameter_mem D n)) (a.retain B ∅ c) 0 hf
  change (B.val.base.L (n+1)).μ[f ∘ a.row B n c | a.enlarged B ∅ n] =ᵐ[(B.val.base.L (n+1)).μ]
      ((B.val.base.L n).μ[f | (B.val.base.L n).H]) ∘ a.row B n c at h
  rw [a.empty] at h
  exact h

theorem Axis.col_kernel (c : I) (ok : Axis.Legal D ∅ c) :
    ∀ᵐ w ∂(B.val.base.L (n+1)).μ, MeasurePreserving (B.val.base.face (D.last n c))
      ((B.val.base.L (n+1)).posterior w)
      ((B.val.base.L n).posterior (B.val.base.face (D.last n c) w)) := by
  have hp := B.val.base.preserve (D.last n c)
  have sub : ({c} : Finset I) ⊂ D.support := by simpa using ok.2
  have law := B.property.upper n {c} sub
  apply kernel_of_regression (B.val.base.L (n+1)).sub (B.val.base.L n).sub hp
  intro f mf bf
  have one := one_test law (fun j =>
    (MeasurableSpace.comap_mono (B.val.base.L n).sub).trans
      (B.val.base.preserve (D.last n j)).measurable.comap_le)
    ⟨c,mem_singleton_self _⟩ (f ∘ B.val.base.face (D.last n c))
    (mf.comp_measurable (comap_measurable _)) (bf.imp fun _ h _ => h _)
  obtain ⟨b,hb⟩ := bf
  exact one.trans (transfer_ce (B := B.val.base.L n) hp (B.val.base.L n).sub
    ((integrable_const b).mono' mf.aestronglyMeasurable (ae_of_all _ hb)))

theorem Axis.slots_kernel (w : (B.val.base.L (n+1)).X) :
    MeasurePreserving (slots B n) ((B.val.base.L (n+1)).posterior w) (joint B n w) :=
  ⟨slots_meas B n,(joint_map B n w).symm⟩

namespace Axis

abbrev alongRow (c : I) := slots B n ∘ a.row B (n+1) c
abbrev alongCol (j : I) := slots B n ∘ B.val.base.face (D.last (n+1) j)

theorem row_joint (c : I) (sat : Saturated D B)
    (closed : a.ClosedTests) (ok : Legal D ∅ c) :
    ∀ᵐ w ∂(B.val.base.L (n+2)).μ, MeasurePreserving (a.alongRow B n c)
      ((B.val.base.L (n+2)).posterior w) (joint B n (a.row B (n+1) c w)) := by
  filter_upwards [a.row_kernel B (n+1) c sat closed ok] with w h
  exact (slots_kernel B n _).comp h

theorem col_joint (j : I) (ok : Legal D ∅ j) :
    ∀ᵐ w ∂(B.val.base.L (n+2)).μ, MeasurePreserving (alongCol B n j)
      ((B.val.base.L (n+2)).posterior w) (joint B n (B.val.base.face (D.last (n+1) j) w)) := by
  filter_upwards [col_kernel B (n+1) j ok] with w h
  exact (slots_kernel B n _).comp h

end Axis
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
