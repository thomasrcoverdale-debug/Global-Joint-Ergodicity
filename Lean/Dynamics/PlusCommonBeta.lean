import Dynamics.PlusUniform
import Dynamics.PlusBeta

/-! # One common conditional distribution of the global code

The level-zero labels agree almost everywhere across the retained slots.
Consequently the joint law with the level-one label, and its canonical
conditional kernel, can be fixed independently of the two positions. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  {c : (B.val.base.L 0).X → ℕ → Bool}
  {b : (B.val.base.L 1).X → ℕ → Bool}

theorem beta_law
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (i j : D.support)
    (same0 : ∀ j k : D.support, D.sameLabel (D.last 0 j) (D.last 0 k)) :
    (B.val.base.L 1).μ.map (fun z => (c (slots B 0 z i), b z)) =
      (B.val.base.L 1).μ.map (fun z => (c (slots B 0 z j), b z)) := by
  have _ := hb.measurable
  apply Measure.map_congr
  filter_upwards [base_uniform B hc same0] with z hz
  exact Prod.ext (hz i j) rfl

private theorem common_kernel {m n : Measure ((ℕ → Bool) × (ℕ → Bool))}
    [IsFiniteMeasure m] [IsFiniteMeasure n] (e : m = n) :
    m.condKernel = n.condKernel := by
  cases e
  rfl

/-- A single conditional draw works simultaneously for all pairs of
positions. The witnesses at level two may depend on the positions. -/
theorem beta_redraw_common (r : D.support)
    (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ i : D.support, Legal D ∅ i)
    (hc : FactorCode (B.val.base.L 0).μ (B.val.label 0) c)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    {good : (B.val.base.L 2).X → Prop} (hg : ∀ᵐ w ∂(B.val.base.L 2).μ, good w)
    (same0 : ∀ j k : D.support, D.sameLabel (D.last 0 j) (D.last 0 k)) :
    ∀ᵐ p ∂(B.val.base.L 1).μ,
      ∀ᵐ β ∂((B.val.base.L 1).μ.map (fun z => (c (slots B 0 z r), b z))).condKernel
        (c (slots B 0 p r)), ∀ i j : D.support,
        ∃ w, a.row B 1 i w = p ∧ b (diagColumn B j w) = β ∧ good w := by
  have all := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    a.beta_redraw B i j sat closed (ok i) hc hb hg
  filter_upwards [base_uniform B hc same0,all] with p hp draws
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have h := draws i j
  rwa [common_kernel (beta_law B hc hb i r same0),hp j r] at h

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
