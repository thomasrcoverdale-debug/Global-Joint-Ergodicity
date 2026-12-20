import Dynamics.NextMean
import Mathlib.MeasureTheory.Integral.Pi

/-! # Cartesian product test in complex L²

The product averages are series of actual vectors in L². Strong and weak
convergence are tested on every vector of the full product space. -/
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence

variable {ι X : Type} [Fintype ι] [MeasurableSpace X]

abbrev spaceLaw (ι : Type) [Fintype ι] (μ : Measure X) := Measure.pi (fun _ : ι => μ)

def move (U : ι → Equiv.Perm X) (t : Times ι) (x : ι → X) : ι → X :=
  fun i => (U i ^ t i) (x i)

def op (μ : Measure X) (U : ι → Equiv.Perm X) (p : Times ι → ℝ)
    (v : Lp ℂ 2 (spaceLaw ι μ)) : Lp ℂ 2 (spaceLaw ι μ) :=
  ∑' t, (p t : ℂ) • element (spaceLaw ι μ) (v ∘ move U t)

def target {μ : Measure X} (v : Lp ℂ 2 (spaceLaw ι μ)) : Lp ℂ 2 (spaceLaw ι μ) :=
  element (spaceLaw ι μ) (fun _ => ∫ x, v x ∂spaceLaw ι μ)

def Strong (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ v : Lp ℂ 2 (spaceLaw ι μ), Tendsto (fun n => op μ U (ρ n) v) atTop (𝓝 (target v))

def Weak (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ v w : Lp ℂ 2 (spaceLaw ι μ), Tendsto (fun n => ⟪w, op μ U (ρ n) v⟫_ℂ)
    atTop (𝓝 ⟪w, target v⟫_ℂ)

variable {μ : Measure X} {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem Strong.weak (h : Strong μ U ρ) : Weak μ U ρ :=
  fun v _ => tendsto_const_nhds.inner (h v)

theorem move_pres [IsProbabilityMeasure μ] (hu : ∀ i, Pres μ (U i)) (t : Times ι) :
    MeasurePreserving (move U t) (spaceLaw ι μ) (spaceLaw ι μ) :=
  measurePreserving_pi _ _ (f := fun i => ⇑(U i ^ t i)) (fun i => hu i (t i))

end Dynamics.JointRotation.Cartesian
