import Dynamics.SixthSignalClosure
import Dynamics.SixthSignalSquare

/-! # Local regression before choosing coordinates for the exact products -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared SignalTest
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1536
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i : D.support)
  [Nonempty (B.val.base.L 0).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}

theorem local_regressions (sat : Rich D B) (closed : a.ClosedTests) (ok : Legal D ∅ i)
    (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (sp : ∀ᵐ w ∂(B.val.base.L 2).μ, a.BlockSpans B i i w) :
    ∀ᵐ q ∂(B.val.base.L 1).μ, FullRegression (joint B 0 q)
      (cells (B.val.base.L 0).μ u (lower B i u q)) i := by
  haveI : Nonempty (B.val.base.L 1).X :=
    ⟨(ae_of_all (B.val.base.L 1).μ fun _ => trivial).exists.choose⟩
  have hi := B.val.base.preserve (D.last 0 i)
  let k := cells (B.val.base.L 1).μ (lower B i u)
  let κ := cells (B.val.base.L 0).μ u
  have mu := hu.measurable.mono hu.le le_rfl
  have mix : (B.val.base.L 1).μ = k ∘ₘ (B.val.base.L 0).μ.map u := by
    have h := cells.mixture (η := (B.val.base.L 1).μ) (mu.comp hi.measurable)
    rw [← Measure.map_map mu hi.measurable,hi.map_eq] at h
    exact h
  have read : ∀ᵐ t ∂(B.val.base.L 0).μ.map u, ∀ᵐ q ∂k t, lower B i u q = t := by
    have h := cells.read (η := (B.val.base.L 1).μ) (mu.comp hi.measurable)
    rw [← Measure.map_map mu hi.measurable,hi.map_eq] at h
    exact h
  have same : ∀ᵐ q ∂(B.val.base.L 1).μ, κ (lower B i u q) = localCell B 0 i q :=
    hi.quasiMeasurePreserving.ae hu.cells_eq
  have group := a.diagonal_grouped B i sat.sat closed ok card
    (sp.mono fun w hw => a.block_to_split B i i w hw)
  have pair := a.redraw B i sat closed ok hu (CrossSpan i)
    (group.mono fun _ h => CrossSpan.of_grouped h)
  have reg := joint_all B 0 (le_trans (by decide : 2 ≤ 3) card)
  suffices h : ∀ᵐ q ∂(B.val.base.L 1).μ, FullRegression (joint B 0 q) (localCell B 0 i q) i by
    filter_upwards [same,h] with q eq e
    change FullRegression _ (κ _) _
    rwa [eq]
  apply regressions card i reg mix
  filter_upwards [pair,read,fibre_transfer mix same,fibre_transfer mix reg] with t p r s m
  have gt : ∀ᵐ q ∂k t, localCell B 0 i q = κ t := by
    filter_upwards [r,s] with q h e
    rw [← e,h]
  have marg : ∀ᵐ q ∂k t, MeasurePreserving (fun y => y i) (joint B 0 q) (κ t) := by
    filter_upwards [gt,m] with q e h
    rw [← e]
    exact h.1 i
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  filter_upwards [gt,exact_span_on_draws marg p] with q e h
  rw [e]
  exact fun v => (h v).mp

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
