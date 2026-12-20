import Dynamics.SevenOrbitAction
import Dynamics.SevenOrbitWitness
import Dynamics.SevenActual

/-! # Transport at the same earlier base for every eligible event -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
open Diagonal Saturation.Inverse.Relative LocalChart
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
open Axis
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}
  {P : group U →* Equiv.Perm (ℕ → Bool)}

theorem orbit_change (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (link : ∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) :
    ∀ᵐ q ∂(B.val.base.L 1).μ, ∀ g (i : o.s),
      lower B i d (timeArrow B 1 g q) = P g (lower B i d q) ∧
      ∀ f, Appears (joint B 0 q) i (cells (B.val.base.L 0).μ d (lower B i d q))
        (fun y => f (timeArrow B 0 g y)) ↔
        Appears (joint B 0 (timeArrow B 1 g q)) i
          (cells (B.val.base.L 0).μ d (lower B i d (timeArrow B 1 g q))) f := by
  have read (i : o.s) := (B.val.base.preserve (A.layout.last 0 i)).quasiMeasurePreserving.ae link
  have marg (i : o.s) : ∀ᵐ p ∂(B.val.base.L 1).μ,
      cells (B.val.base.L 0).μ d (lower B i d p) = localCell B 0 i p :=
    (B.val.base.preserve (A.layout.last 0 i)).quasiMeasurePreserving.ae hd.cells_eq
  have shifted (g : group U) :=
    (timeArrow_pres B 1 g).quasiMeasurePreserving.ae (ae_all_iff.mpr marg)
  filter_upwards [ae_all_iff.mpr read,ae_all_iff.mpr marg,ae_all_iff.mpr shifted,
    timeArrow_appearance B] with q hq hm hs he g i
  constructor
  · change d (slots B 0 (timeArrow B 1 g q) i) = _
    rw [timeArrow_slots]
    exact hq i g
  · intro f
    rw [hm i,hs g i]
    exact he g i f

variable [Nonempty (B.val.base.L 1).X]

theorem orbit_rows (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (mp : ∀ g, Measurable ⇑(P g))
    (link : ∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ L F W H,
      FixedBase ((A.bottom B z).map d) (baseFibre A B z) (cells (B.val.base.L 0).μ d)
        (joint B 0) (fun i => lower B i d) (localDraw A B d) (globalKernel A B)
        (L : Index o.s → (B.val.base.L 0).X → ℂ) F W H →
      ∀ᵐ t ∂(A.bottom B z).map d, ∀ g, Motion (baseFibre A B z)
        (cells (B.val.base.L 0).μ d) L F H t (P g t) (timeEquiv B 0 g) := by
  have md := hd.measurable.mono hd.le le_rfl
  have inside := (B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae
    ((ae_all_iff.mpr (timeArrow_global B 0)).and (ae_inside (B.val.sub 0) link))
  have change := ae_inside (Field.sub B.val (A.layout.earlier 0))
    ((orbit_change A B hd link).and (ae_all_iff.mpr (timeArrow_global B 1)))
  filter_upwards [inside,change,transfer_bottom A B hd (coded_cells B 0 hd mp link)]
    with z hz hc ht L F W H h
  letI : IsProbabilityMeasure ((A.bottom B z).map d) := isProbabilityMeasure_map md.aemeasurable
  refine ae_all_iff.mpr fun g => ?_
  exact h.motion (timeArrow_pres B 1 g).measurable
    (hc.mono fun _ h => h.2 g) (cells.side md (hz.1 g) (mp g) md (hz.2.mono fun _ h => h g))
    (ht.mono fun _ h => h g) (hc.mono fun _ h => h.1 g)

end Single.Failure
end Dynamics.JointRotation.Join
