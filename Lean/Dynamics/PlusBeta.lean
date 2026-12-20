import Dynamics.FifthBeta
import Dynamics.SixthSignalSquare

/-! # Redrawing the column global label with the full row fixed -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support)
  {c : (B.val.base.L 0).X → ℕ → Bool}
  {b : (B.val.base.L 1).X → ℕ → Bool}

/-- The column reads the base global at i and the row at j.
The entire row can be prescribed before choosing the column label. -/
theorem beta_redraw (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    {good : (B.val.base.L 2).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 2).μ, good w) :
    ∀ᵐ p ∂(B.val.base.L 1).μ,
      ∀ᵐ β ∂((B.val.base.L 1).μ.map (fun z => (c (slots B 0 z i), b z))).condKernel
        (c (slots B 0 p j)),
        ∃ w, a.row B 1 i w = p ∧ b (diagColumn B j w) = β ∧ good w := by
  have hp : MeasurePreserving (a.row B 1 i) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hq : MeasurePreserving (diagColumn B j) (B.val.base.L 2).μ (B.val.base.L 1).μ :=
    B.val.base.preserve _
  have hm : MeasurePreserving (a.meet B 0 i j) (B.val.base.L 2).μ (B.val.base.L 0).μ :=
    (B.val.base.preserve (a.first 0 i)).comp hq
  have hr : a.slice B 1 i ≤ (B.val.base.L 2).m := hp.measurable.comap_le
  have hm' : (B.val.label 0).comap (a.meet B 0 i j) ≤ a.slice B 1 i := by
    rw [a.meet_eq,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((MeasurableSpace.comap_mono (B.val.sub 0)).trans
      (B.val.base.preserve (D.last 0 j)).measurable.comap_le)
  have mb := hb.measurable.mono hb.le le_rfl
  have mc := hc.measurable.mono hc.le le_rfl
  have mi : Measurable (fun z => c (slots B 0 z i)) :=
    mc.comp (B.val.base.preserve (D.last 0 i)).measurable
  have mj : Measurable (fun z => c (slots B 0 z j)) :=
    mc.comp (B.val.base.preserve (D.last 0 j)).measurable
  have stable := a.beta_given_row B 0 i j sat closed ok
  rw [beta_eq B 0 j] at stable
  have law := (hc.pull_code hm).given_of_stable hr hm' (mb.comp hq.measurable)
    (fun s hs => stable s ((hb.pull_code hq).measurable.comap_le s hs))
  have mp : Measurable[a.slice B 1 i] (a.row B 1 i) := comap_measurable _
  have draw := law.witnesses hr mp (mb.comp hq.measurable) mj
    (ae_of_all _ (fun w => congrArg c (a.meet_row B i j w))) hg
  have joint : (B.val.base.L 2).μ.map
      (fun w => ((c ∘ a.meet B 0 i j) w,(b ∘ diagColumn B j) w)) =
      (B.val.base.L 1).μ.map (fun z => (c (slots B 0 z i), b z)) := by
    refine Eq.trans ?_ ((Measure.map_map (mi.prodMk mb) hq.measurable).symm.trans
      (by rw [hq.map_eq]))
    apply congrArg (fun f => (B.val.base.L 2).μ.map f)
    funext w
    exact Prod.ext (congrArg c (a.meet_col B i j w)) rfl
  simp only [joint,hp.map_eq] at draw
  exact draw

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
