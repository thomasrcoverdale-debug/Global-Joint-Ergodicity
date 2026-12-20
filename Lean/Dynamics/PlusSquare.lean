import Dynamics.PlusActive
import Dynamics.PlusRead

/-! # Occurrence and agreement on the actual square, expressed on two bit codes -/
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

variable {b : (B.val.base.L 1).X → ℕ → Bool}

omit [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X] in
theorem lower_diagonal (i j : D.support) (w : (B.val.base.L 2).X) :
    lower B i u (diagColumn B j w) = lower B j u (a.row B 1 i w) := by
  have e := (a.meet_col B i j w).symm.trans (a.meet_row B i j w)
  exact congrArg u e

theorem profile_square (sat : Rich D B) (closed : a.ClosedTests)
    (ok : ∀ j : D.support, Legal D ∅ j) (card : 3 ≤ Fintype.card D.support)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (hb : FactorCode (B.val.base.L 1).μ (B.val.label 1) b)
    (h : labels B u L F E W) :
    ∃ C : D.support → Index D.support → Set ((ℕ → Bool) × (ℕ → Bool)),
      (∀ i n, MeasurableSet (C i n)) ∧
      (∀ᵐ y ∂(B.val.base.L 1).μ, ∀ i n, y ∈ W i n ↔ lower B i u y ∈ F n ∧
        (b y, lower B i u y) ∈ C i n) ∧
      ∀ᵐ w ∂(B.val.base.L 2).μ, ∀ i j k : D.support, j ≠ k →
        ∀ χ, ExactProduct (a.atRow B i w) χ → ∀ n m,
          LineEq (a.atCorner B i j w) (χ j) (L n) →
          LineEq (a.atCorner B i k w) (χ k) (L m) →
          ((b (diagColumn B j w),lower B j u (a.row B 1 i w)) ∈ C i n ↔
           (b (diagColumn B k w),lower B k u (a.row B 1 i w)) ∈ C i m) := by
  obtain ⟨g,mg,ev,agr⟩ := a.active_indicators B sat closed ok card hu h
  choose C mc eq using fun i n => a.read_profile B i hb hu (mg i n)
  have eq' := ae_all_iff.mpr fun i => ae_all_iff.mpr (eq i)
  refine ⟨C,mc,?_,?_⟩
  · filter_upwards [eq',ev] with y hy hey i n
    exact (hey i n).trans (and_congr_right fun _ => hy i n)
  · have cg (j : D.support) := (B.val.base.preserve (D.last 1 j)).quasiMeasurePreserving.ae eq'
    filter_upwards [agr,ae_all_iff.mpr cg] with w hw he i j k ne χ hχ n m hn hm
    rw [← a.lower_diagonal B i j w,← a.lower_diagonal B i k w]
    exact (he j i n).symm.trans ((iff_of_eq (congrArg (· = 1)
      (hw i j k ne χ hχ n m hn hm))).trans (he k i m))

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
