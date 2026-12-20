import Dynamics.PlusBinary
import Dynamics.PlusDecoded

/-! # Recovering the listed line events on every active local domain -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared LocalChart Profiles
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 180000
variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {u : (B.val.base.L 0).X → ℕ → Bool}
  {L : Index D.support → (B.val.base.L 0).X → ℂ}
  {F : Index D.support → Set (ℕ → Bool)}
  {E : Index D.support → Set (B.val.base.L 1).X}
  {W : D.support → Index D.support → Set (B.val.base.L 1).X}

theorem active_indicators (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (h : labels B u L F E W) :
    ∃ g : D.support → Index D.support → (B.val.base.L 1).X → ENNReal,
      (∀ i : D.support, ∀ n, Measurable[a.localInfo B 0 i] (g i n)) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, y ∈ W i n ↔
        lower B i u y ∈ F n ∧ g i n y = 1) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
          LineEq (a.atCorner B i j w) (χ j) (L n) →
          LineEq (a.atCorner B i k w) (χ k) (L m) →
          g i n (diagColumn B j w) = g i m (diagColumn B k w) := by
  obtain ⟨g,mg,eq,bin,partner⟩ := a.active_binary B sat closed ok card hu h
  refine ⟨g,mg,?_,partner⟩
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
  have same : ∀ᵐ y ∂(B.val.base.L 1).μ,
      cells (B.val.base.L 0).μ u (lower B i u y) = localCell B 0 i y :=
    (B.val.base.preserve (D.last 0 i)).quasiMeasurePreserving.ae hu.cells_eq
  filter_upwards [h.2.2,same,eq,bin,a.decoded B card h.1.meas h.1.unit i n]
    with y hy hs he hb hd
  rw [hy i n,hs,he i n]
  apply and_congr_right
  intro dom
  apply hd
  rw [← he i n]
  exact hb i n dom

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
