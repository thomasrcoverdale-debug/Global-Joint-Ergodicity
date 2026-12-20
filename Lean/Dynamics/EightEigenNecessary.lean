import Dynamics.EightEigenDef
import Dynamics.EightSeqStandard

/-! # Necessity in Kuca's Lemma 2.4(i)

It suffices to test Definition 2.3 on coordinate characters of closed
subgroups of a finite torus. The translation is the same in all slots.
-/
open MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {ι : Type} [Fintype ι]

theorem good_necessary {a : ι → ℕ → ℤ} (h : GoodForEquidistribution a) : Fourier a := by
  apply coordinate_necessary
  intro K _ _ _ ν _ _ b he hi
  let P := MulAction.toPermHom K K b
  apply (ergodic_invariant (U := fun _ => P) (fun _ => he)).mp
  refine h ν _ (fun _ => Pres.of_ergodic he hi) (fun _ _ => Commute.refl _) _ (fun i => ?_)
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  refine ⟨BM.essential ⟨(hc.comp ((continuous_apply i).comp continuous_subtype_val)).measurable,
      1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩,
    fun _ => (b.val i : ℂ), BM.essential ⟨measurable_const,1,zero_le_one,
      fun _ => (Circle.norm_coe _).le⟩,?_⟩
  exact ae_of_all _ fun x => ⟨rfl,rfl,Or.inr (Circle.norm_coe _),
    fun e => False.elim (Circle.coe_ne_zero (x.val i) e)⟩

end Dynamics.JointRotation.Sequences
