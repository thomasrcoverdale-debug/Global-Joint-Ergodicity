import Dynamics.JointLattice
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The profinite completion of a commutative lattice as the closed diagonal
in the product of all its finite quotients. Every finite action used
in Theorem C extends to this completion, with clopen fibers. -/

noncomputable section
namespace Dynamics.Joint
open MeasureTheory
open scoped Classical

variable (S : Type) [CommGroup S]

abbrev Level := {N : Subgroup S // N.FiniteIndex}

def Res (N : Level S) := S ⧸ N.val

instance (N : Level S) : CommGroup (Res S N) := inferInstanceAs (CommGroup (S ⧸ N.val))
instance (N : Level S) : Finite (Res S N) := by
  letI := N.property
  exact inferInstanceAs (Finite (S ⧸ N.val))

instance (N : Level S) : TopologicalSpace (Res S N) := ⊥
instance (N : Level S) : DiscreteTopology (Res S N) := ⟨rfl⟩
instance (N : Level S) : IsTopologicalGroup (Res S N) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

def diagonal : S →* (∀ N : Level S, Res S N) where
  toFun s N := QuotientGroup.mk' N.val s
  map_mul' a b := funext fun N => map_mul (QuotientGroup.mk' N.val) a b
  map_one' := funext fun N => map_one (QuotientGroup.mk' N.val)

abbrev Hat := (diagonal S).range.topologicalClosure

def intoHat : S →* Hat S :=
  (diagonal S).codRestrict (Hat S)
    (fun s => (diagonal S).range.le_topologicalClosure ⟨s,rfl⟩)

instance : CompactSpace (Hat S) :=
  isCompact_iff_compactSpace.mp (diagonal S).range.isClosed_topologicalClosure.isCompact

theorem intoHat_extends : ExtendsFinite (intoHat S) := by
  intro G g f q
  let N : Level S := ⟨q.ker,inferInstance⟩
  let read : Hat S →* Res S N :=
    { toFun := fun x => x.val N
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let π : Res S N →* G := QuotientGroup.lift q.ker q le_rfl
  refine ⟨π.comp read,fun s => QuotientGroup.lift_mk' q.ker (φ:=q) le_rfl s,?_⟩
  intro z
  have hc : Continuous read := (continuous_apply N).comp continuous_subtype_val
  exact (isClosed_discrete (π ⁻¹' {z})).preimage hc


instance : MeasurableSpace (Hat S) := borel _
instance : BorelSpace (Hat S) := ⟨rfl⟩

def hatHaar : Measure (Hat S) := Measure.haarMeasure ⊤

instance : (hatHaar S).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤
instance : IsProbabilityMeasure (hatHaar S) := ⟨Measure.haarMeasure_self⟩

theorem check_mul : MeasurableMul (Hat S) := by infer_instance

end Dynamics.Joint
