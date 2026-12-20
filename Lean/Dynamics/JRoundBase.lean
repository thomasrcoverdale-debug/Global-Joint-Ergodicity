import Dynamics.JTorusBoxTimes
import Dynamics.JTorusBoxMetric

open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
variable {J : Type} [Fintype J]
open scoped Classical

abbrev Vert (c : Coordinates J) (M : ℕ) := Multiplicative (∀ j, c.I j → AddCircle (M:ℝ))
def mods (c : Coordinates J) (M : ℕ) := fun j => (c.q j).toNat * M
def addrWalk (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) : Res (mods c M) :=
  fun j => Multiplicative.ofAdd ((readSlots e n j : ℤ) : ZMod (mods c M j))
def vertWalk (c : Coordinates J) (M : ℕ) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) : Vert c M :=
  Multiplicative.ofAdd (fun j i => ((((readSlots e n j : ℝ) * (c.θ j i / (c.q j:ℝ))) : ℝ) : AddCircle (M:ℝ)))
def vertCenter (c : Coordinates J) (M : ℕ) (v : Grid c) : Vert c M :=
  Multiplicative.ofAdd (fun j i => (((((c.d j : ℝ) * (c.θ j i / (c.q j:ℝ))) +
    ((Multiplicative.toAdd v j).2 i : ℝ)) : ℝ) : AddCircle (M:ℝ)))

end Dynamics.JointRotation
