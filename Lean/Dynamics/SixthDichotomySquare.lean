import Dynamics.SixthDichotomyAppear
import Dynamics.SixthUngroupDetect

/-! # The projection dichotomy at a real cell of the saturated square -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

variable {I : Type} {S : Scheme} {D : Layout S I}
    (a : Axis D) (B : Obj D) (i j : D.support)
    (sat : Saturated D B) (closed : a.ClosedTests)
    (ok : Legal D ∅ i) (ok' : Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)

include sat closed ok ok' card in
theorem projection_dichotomy :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let m := a.atCorner B i j w
      let ρ := a.atRow B i w
      let σ := atCol B j w
      ∀ v ∈ slotExact ρ m j,
        (Appears σ i m ⇑v ∧ slotActive σ m i v = v) ∨
        (¬ Appears σ i m ⇑v ∧ slotActive σ m i v = 0) := by
  have good := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  have rowgood := (B.val.base.preserve (a.first 1 i)).quasiMeasurePreserving.ae good
  have colgood := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae good
  filter_upwards [a.full_common B i j sat closed ok ok' card,rowgood,colgood] with w shared gr gc
  have mr : MeasurePreserving (fun y => y j) (a.atRow B i w) (a.atCorner B i j w) := by
    unfold atCorner
    rw [a.meet_row B i j w]
    exact gr.1 j
  have mc : MeasurePreserving (fun y => y i) (atCol B j w) (a.atCorner B i j w) := by
    unfold atCorner
    rw [a.meet_col B i j w]
    exact gc.1 i
  exact slotExact_dichotomy (η := fun k => localCell B 0 k (a.row B 1 i w))
    card gr.1 gr.2 mr mc shared

include sat closed ok ok' card in
theorem appears_dichotomy :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let m := a.atCorner B i j w
      let ρ := a.atRow B i w
      let σ := atCol B j w
      ∀ f, Appears ρ j m f →
        ∃ u : Lp ℂ 2 m, ⇑u =ᵐ[m] f ∧
          ((Appears σ i m f ∧ slotActive σ m i u = u) ∨
           (¬ Appears σ i m f ∧ slotActive σ m i u = 0)) := by
  filter_upwards [a.projection_dichotomy B i j sat closed ok ok' card] with w hw
  dsimp only
  intro f hf
  obtain ⟨u,eu⟩ := hf.vector
  exact ⟨u,eu,slotExact_dichotomy_of_appears eu
    (hw u (slotExact_of_appears (hf.congr (LineEq.of_ae eu.symm))))⟩

include sat closed ok ok' card in
theorem cross_dichotomy :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      let m := a.atCorner B i j w
      let ρ := a.atRow B i w
      let σ := atCol B j w
      ∀ f g, Appears ρ j m f → Appears σ i m g →
        (∫ x, ⟪f x,g x⟫_ℂ ∂m) = 0 ∨ LineEq m g f := by
  have good := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  have colgood := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae good
  filter_upwards [a.appears_dichotomy B i j sat closed ok ok' card,colgood] with w hw gc
  have mc : MeasurePreserving (fun y => y i) (atCol B j w) (a.atCorner B i j w) := by
    unfold atCorner
    rw [a.meet_col B i j w]
    exact gc.1 i
  dsimp only
  intro f g hf hg
  exact Appears.cross (θ := fun k => localCell B 0 k (B.val.base.face (D.last 1 j) w))
    card gc.1 gc.2 mc (hw f hf) hg

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
