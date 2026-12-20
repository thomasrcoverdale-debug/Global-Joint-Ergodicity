import Dynamics.SevenOrbitBottom
import Dynamics.SevenPinArrow
import Dynamics.SixthLatticeIndependent

/-! # The time-action inputs for the lattice theorem -/
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
namespace Orbit
variable {ι X J : Type} {U : ι → Equiv.Perm X}
  (P : group U →* Equiv.Perm (ℕ → Bool))

def abelian (co : ∀ i j, Commute (U i) (U j)) : AddCommGroup (Additive (group U)) where
  __ := inferInstanceAs (AddGroup (Additive (group U)))
  add_comm g h := congrArg Additive.ofMul (Subtype.ext (group_comm co g.toMul h.toMul))

def acting : AddAction (Additive (group U)) (ℕ → Bool) where
  vadd g t := P g.toMul t
  zero_vadd t := by change P 1 t = t; rw [map_one]; rfl
  add_vadd g h t := by change P (g.toMul*h.toMul) t = _; rw [map_mul]; rfl

def atTime (input : J → ι) (j : J) (n : ℤ) := ⇑(P (generator U (input j) ^ n))

/-- The entire acting group on the selected code is the original countable
group. All algebraic identities hold everywhere, including outside the
support of the conditional law. -/
theorem temporal [Fintype ι] (co : ∀ i j, Commute (U i) (U j))
    {σ : Measure (ℕ → Bool)} (pres : ∀ g, MeasurePreserving ⇑(P g) σ σ) (input : J → ι) :
    letI : AddCommGroup (Additive (group U)) := abelian co
    letI : AddAction (Additive (group U)) (ℕ → Bool) := acting P
    letI : MeasurableSpace (Additive (group U)) := ⊤
    MeasurableVAdd (Additive (group U)) (ℕ → Bool) ∧
    VAddInvariantMeasure (Additive (group U)) (ℕ → Bool) σ ∧
    (∀ j, JointRotation.Pres σ (P (generator U (input j)))) ∧
    (∀ j n, atTime P input j n = ⇑((P (generator U (input j)))^n)) ∧
    (∀ j n, ∃ g : Additive (group U), atTime P input j n = (g +ᵥ ·)) ∧
    (∀ j n (g : Additive (group U)) t,
      atTime P input j n (g +ᵥ t) = g +ᵥ atTime P input j n t) := by
  letI : AddCommGroup (Additive (group U)) := abelian co
  letI : AddAction (Additive (group U)) (ℕ → Bool) := acting P
  letI : MeasurableSpace (Additive (group U)) := ⊤
  letI : MeasurableConstVAdd (Additive (group U)) (ℕ → Bool) :=
    ⟨fun g => (pres g.toMul).measurable⟩
  refine ⟨⟨fun _ _ _ => trivial⟩,
    ⟨fun g _ hs => (pres g.toMul).measure_preimage hs.nullMeasurableSet⟩,
    fun j n => ?_,fun j n => ?_,fun j n => ⟨Additive.ofMul (generator U (input j)^n),rfl⟩,
    fun j n g t => ?_⟩
  · rw [← map_zpow]
    exact pres _
  · unfold atTime
    rw [map_zpow]
  · let a := generator U (input j)^n
    change P a (P g.toMul t) = P g.toMul (P a t)
    have e : a*g.toMul = g.toMul*a := Subtype.ext (group_comm co a g.toMul)
    change (P a * P g.toMul) t = (P g.toMul * P a) t
    rw [← map_mul,← map_mul,e]

end Orbit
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

variable [Nonempty (B.val.base.L 0).X] {d : (B.val.base.L 0).X → ℕ → Bool}

theorem retainedShift_cells (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {P : group U →* Equiv.Perm (ℕ → Bool)} (mp : ∀ g, Measurable ⇑(P g))
    (link : ∀ᵐ y ∂(B.val.base.L 0).μ, ∀ g, d (timeArrow B 0 g y) = P g (d y)) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ t ∂(A.bottom B z).map d, ∀ j n,
      MeasurePreserving (retainedShift A B j n) (cells (B.val.base.L 0).μ d t)
        (cells (B.val.base.L 0).μ d (Orbit.atTime P o.input j n t)) := by
  filter_upwards [transfer_bottom A B hd (coded_cells B 0 hd mp link)] with z hz
  filter_upwards [hz] with t ht j n
  exact ht (generator U (o.input j)^n)

end Single.Failure
end Dynamics.JointRotation.Join
