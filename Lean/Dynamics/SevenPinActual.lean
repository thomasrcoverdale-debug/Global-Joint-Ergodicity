import Dynamics.SevenPinArrow
import Dynamics.SevenPinLaw

/-! # Lattice conclusion for the concrete positive term of a retained tuple -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Diagonal Saturation.Inverse.Relative
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)

open Dynamics.Joint.Strip.Labels

variable [Nonempty (B.val.base.L 0).X]

def TransportAt (d : (B.val.base.L 0).X → ℕ → Bool)
    (z : (B.val.base.L 1).X) (a : o.s → Model U o.R → ℂ)
    (χ : o.s → (B.val.base.L 0).X → ℂ) : Prop :=
  ∃ (D : Setting o.s (ℕ → Bool)), D.i.val = Sum.inl o.i ∧
    Nonempty (FibreTransport D ((A.bottom B z).map d) (cells (B.val.base.L 0).μ d)
      d χ (fun i => a i ∘ A.originalZero B) (retainedShift A B)) ∧
    Independent ((A.bottom B z).map d) D

theorem relation_at {d : (B.val.base.L 0).X → ℕ → Bool}
    {z w : (B.val.base.L 1).X} {a : o.s → Model U o.R → ℂ}
    {χ : o.s → (B.val.base.L 0).X → ℂ}
    (mov : Moving ρ moving) (chosen : A.chosen = o.i)
    (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (decomp : A.bottom B z = cells (B.val.base.L 0).μ d ∘ₘ (A.bottom B z).map d)
    (eq : A.bottom B w = A.bottom B z)
    (ha : ∀ i, BM (a i)) (hχ : ∀ i, BM (χ i))
    (sq : ∀ i : o.s, i.val = Sum.inl o.i →
      ∀ᵐ t ∂(A.bottom B z).map d, let κ := cells (B.val.base.L 0).μ d t
      ∀ᵐ q ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n y => a i (A.originalZero B (A.timeZero B n y))) N q) atTop (𝓝 0))
    (pos : Joint.Strip.Positive (fun n => Joint.Strip.mean (ρ n)
      (fun p => ‖∫ y, ∏ i, lineProjection (cells (B.val.base.L 0).μ d) d (χ i)
        (a i ∘ A.originalZero B) (A.translateZero B (p,p) i y) ∂A.bottom B w‖)))
    (g : TransportAt A B d z a χ) : Relation ρ moving := by
  obtain ⟨D,hm,⟨fibre⟩,indep⟩ := g
  have md : Measurable d := hd.measurable.mono hd.le le_rfl
  haveI : IsProbabilityMeasure ((A.bottom B z).map d) := isProbabilityMeasure_map md.aemeasurable
  have mark : o.input D.i ∈ moving := by
    rw [show o.input D.i = o.i from Sum.inl_injective ((input_eq D.i).symm.trans hm)]
    exact o.moves
  have hf (j : o.s) : BM (a j ∘ A.originalZero B) := by
    obtain ⟨ma,C,hC,bd⟩ := ha j
    exact ⟨ma.comp (A.originalZero_pres B).measurable,C,hC,fun _ => bd _⟩
  refine relation_of_transport (e := o.input) A.hl mov D mark d md decomp
    χ (fun i => a i ∘ A.originalZero B) hχ hf (retainedShift A B) fibre ?_ ?_ indep
  · rw [eq] at pos
    simp_rw [retainedShift_layout]
    exact pos
  · simp_rw [Function.comp_apply,retainedShift_mark A B chosen D.i hm]
    exact sq D.i hm

end Single.Failure
end Dynamics.JointRotation.Join
