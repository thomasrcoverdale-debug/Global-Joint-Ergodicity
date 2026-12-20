import Dynamics.SixthPresence
import Dynamics.SixthSignalDraw
import Dynamics.SixthLocalEvent
import Dynamics.SixthTransportBaseTransfer

/-! # Measurable support of the local dictionary on actual global laws

The presence profile records positive conditional mass of a genuine
occurrence in the indicated position. It need not describe every
local parameter on the same global. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart Profiles
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2100
set_option synthInstance.maxHeartbeats 180000
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

def labels (u : (B.val.base.L 0).X → ℕ → Bool)
    (L : Index D.support → (B.val.base.L 0).X → ℂ)
    (F : Index D.support → Set (ℕ → Bool))
    (E : Index D.support → Set (B.val.base.L 1).X)
    (W : D.support → Index D.support → Set (B.val.base.L 1).X) : Prop :=
  Dictionary (B.val.base.L 1).μ ((B.val.base.L 0).μ.map u)
    (fun i => cells (B.val.base.L 1).μ (lower B i u)) (cells (B.val.base.L 0).μ u)
    (joint B 0) (fun i => lower B i u) L F E ∧
  (∀ i n, MeasurableSet (W i n)) ∧
  ∀ᵐ q ∂(B.val.base.L 1).μ, ∀ i n, q ∈ W i n ↔
    lower B i u q ∈ F n ∧ Appears (joint B 0 q) i
      (cells (B.val.base.L 0).μ u (lower B i u q)) (L n)

theorem local_names (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    let Z := fun w => condExpKernel (B.val.base.L 1).μ (B.val.label 1) w
    ∃ L F E W, labels B u L F E W ∧
      (∀ j, MeasurableSet (presence Z W j)) ∧
      (∀ᵐ w ∂(B.val.base.L 1).μ, NamedAt (cells (B.val.base.L 0).μ u) (joint B 0)
        (fun i => lower B i u) Z (presence Z W) (sections u L F) w) := by
  intro Z
  have sys := a.draw_system B sat closed ok card hu
  have reg : ∀ᵐ p ∂(B.val.base.L 1).μ, AllProper (joint B 0) (localCell B 0) p :=
    joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  obtain ⟨L,F,E,r⟩ := sys.dictionary card reg
  obtain ⟨V,mv,ev⟩ := exists_local_events card reg r.meas r.unit
  let W := fun i n => (lower B i u ⁻¹' F n) ∩ V i n
  have mw (i n) : MeasurableSet (W i n) :=
    ((sys.maps i).measurable (r.domain n)).inter (mv i n)
  have ee : ∀ᵐ q ∂(B.val.base.L 1).μ, ∀ i n, q ∈ W i n ↔
      lower B i u q ∈ F n ∧ Appears (joint B 0 q) i
        (cells (B.val.base.L 0).μ u (lower B i u q)) (L n) := by
    filter_upwards [ev,ae_all_iff.mpr sys.marg] with q hq eq
    intro i n
    exact and_congr_right fun _ => by rw [← eq i]; exact hq i n
  refine ⟨L,F,E,W,⟨r,mw,ee⟩,?_,?_⟩
  · rintro (_|j)
    · exact MeasurableSet.univ
    · have hm := (condExpKernel (B.val.base.L 1).μ (B.val.label 1)).measurable_coe
        (mw j.1 j.2)
      exact measurableSet_lt measurable_const (hm.mono (B.val.sub 1) le_rfl)
  have hr := ae_all_iff.mpr (fun i => (sys.maps i).quasiMeasurePreserving.ae sys.read)
  exact Dictionary.names Z (ae_inside (B.val.sub 1) r.cover) (ae_inside (B.val.sub 1) hr)
    (ae_inside (B.val.sub 1) (ee.mono fun _ eq i n d v => (eq i n).mpr ⟨d,v⟩))

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
