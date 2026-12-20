import Dynamics.JFlagship
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable [MeasurableSpace X]
abbrev ZZ := ℤ × ℤ
abbrev Bi := Circle × Circle
def plane (θ : Bi) (m : ZZ) : ℂ := (θ.1:ℂ)^m.1 * (θ.2:ℂ)^m.2
def QPos (k : ZZ → ℂ) := ∀ (s : Finset ZZ) (z : ZZ → ℂ),
  0 ≤ (∑ a ∈ s, ∑ b ∈ s, (z a * conj (z b)) * k (a-b)).re
def corr2 (μ : Measure X) (U V : Equiv.Perm X) (f g : X → ℂ) (m : ZZ) :=
  ∫ x, f ((U ^ m.1) x) * conj (g ((V ^ m.2) x)) ∂μ
def overlap (s : Finset ZZ) (m : ZZ) : ℂ := ((s.card:ℂ)⁻¹) * ((s.filter (fun x => x + m ∈ s)).card : ℂ)

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
inductive Represented : (ZZ → ℂ) → Prop
  | basic (μ : Measure Bi) [IsFiniteMeasure μ] (h : μ {1} = 0) :
      Represented (fun m => ∫ θ, plane θ m ∂μ)
  | add {f g} : Represented f → Represented g → Represented (fun p => f p + g p)
  | scale (c : ℂ) {f} : Represented f → Represented (fun p => c * f p)

end Dynamics.JointRotation
