import Dynamics.SevenOrbitTimed
import Dynamics.SevenOrbitLaw
import Dynamics.SevenSyncStep
import Dynamics.SevenTerm

/-! # The counted time action and simultaneous edge invariance on a retained term -/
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
  {A : Data μ U ρ (encode U o.hb) o.u o.s}
  {B : Obj A.layout}
open Axis
variable [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {d : (B.val.base.L 0).X → ℕ → Bool} {z : (B.val.base.L 1).X}

namespace Family.Term
variable {f : Family A B d z} (l : f.Term)

open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
variable [MeasurableSpace (Option (Index o.s))] [MeasurableSingletonClass (Option (Index o.s))]

theorem time_laws (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (co : ∀ i j, Commute (U i) (U j))
    (P : group U →* Equiv.Perm (ℕ → Bool))
    (pres : ∀ g, MeasurePreserving ⇑(P g) ((A.bottom B z).map d) ((A.bottom B z).map d))
    (mot : ∀ᵐ t ∂(A.bottom B z).map d, ∀ g, Motion (baseFibre A B z)
      (cells (B.val.base.L 0).μ d) f.L f.F f.H t (P g t) (timeEquiv B 0 g))
    (keep : ∀ g, ∀ᵐ b ∂baseFibre A B z,
      MeasurePreserving (timeArrow B 1 g) (globalKernel A B b) (globalKernel A B b))
    (timed : ∀ g, ∀ᵐ q ∂baseFibre A B z,
      (∀ i : o.s, lower B i d (timeArrow B 1 g q) = P g (lower B i d q)) ∧
      MeasurePreserving (fun y i => timeEquiv B 0 g (y i))
        (joint B 0 q) (joint B 0 (timeArrow B 1 g q))) :
    letI : AddCommGroup (Additive (group U)) := Orbit.abelian co
    letI : IsMarkovKernel (show Kernel (B.val.base.L 1).X (o.s → (B.val.base.L 0).X) from joint B 0) :=
      joint_markov B 0
    let M := Counted.law ((A.bottom B z).map d) (domains (baseFibre A B z) f.F f.H l.E)
    let σ := fun g : Additive (group U) => timeLabel (baseFibre A B z)
      (cells (B.val.base.L 0).μ d) f.L f.F f.H l.E ⇑(P g.toMul) (timeEquiv B 0 g.toMul)
    (∀ g, MeasurePreserving (σ g) M M) ∧ (∀ᵐ v ∂M, σ 0 v = v) ∧
    (∀ g k, ∀ᵐ v ∂M, σ (g+k) v = σ g (σ k v)) ∧
    ∀ g, ∀ᵐ b ∂baseFibre A B z, b ∈ l.E → ∀ i j,
      (M ⊗ₘ atGlobal (f.fixed.step l.measurable i j) b).map (Prod.map (σ g) (σ g)) =
        M ⊗ₘ atGlobal (f.fixed.step l.measurable i j) b := by
  letI : AddCommGroup (Additive (group U)) := Orbit.abelian co
  letI := f.ct
  haveI : IsMarkovKernel (show Kernel (B.val.base.L 1).X (o.s → (B.val.base.L 0).X) from joint B 0) :=
    joint_markov B 0
  haveI : IsProbabilityMeasure ((A.bottom B z).map d) :=
    isProbabilityMeasure_map (hd.measurable.mono hd.le le_rfl).aemeasurable
  let R := fun g : Additive (group U) => ⇑(P g.toMul)
  let T := fun g : Additive (group U) => timeEquiv B 0 g.toMul
  have po (t) : R 0 t = t := by change P 1 t = t; rw [map_one]; rfl
  have pa (g k t) : R (g+k) t = R g (R k t) := by
    change P (g.toMul*k.toMul) t = _
    rw [map_mul]
    rfl
  have law := f.fixed.timeLabel_laws (P := R) (T := T) l.measurable l.mass
    (fun g => pres g.toMul) (mot.mono fun _ h g => h g.toMul) po (timeArrow_one B 0)
    pa (fun g k => timeArrow_mul B 0 g.toMul k.toMul)
  refine ⟨law.1,law.2.1,law.2.2,fun g => ?_⟩
  exact f.fixed.time_step (P := R g) (T := T g) f.part l.measurable l.mass
    (pres g.toMul).measurable (mot.mono fun _ h => h g.toMul) (keep g.toMul) (timed g.toMul)

end Family.Term
end Single.Failure
end Dynamics.JointRotation.Join
