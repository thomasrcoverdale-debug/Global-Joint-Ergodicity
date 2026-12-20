import Dynamics.SixthLocalNames
import Dynamics.SixthTransportFixed
import Dynamics.SixthEndpoint
import Dynamics.SixthLatticeSquare

/-! # Positive projected return on the saturated extension
Each label in the selected tuple belongs to a fixed dictionary on the
local state. Its presence event has positive conditional mass at the
selected global law. A stronger statement matching the entire local
restriction at every typical global is separate. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
open Profiles LocalChart Diagonal
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 200000
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
namespace Obstruction
variable {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)
  [Nonempty (B.val.base.L 0).X] [Nonempty (B.val.base.L 1).X]
  {f : Slots ι → Model U o.R → ℂ}

def DecayAt (d : (B.val.base.L 0).X → ℕ → Bool) (w : (B.val.base.L 1).X) : Prop :=
  ∀ a : Model U o.R → ℂ, BM a →
    (μ.map (encode U o.hb))[a | centerField o] =ᵐ[μ.map (encode U o.hb)] 0 →
    ∀ᵐ t ∂(A.bottom B w).map d, let κ := cells (B.val.base.L 0).μ d t
    ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
      (fun n y => a (A.originalZero B (A.timeZero B n y))) N z) atTop (𝓝 0)

def ProjectedReturn : Prop :=
  ∃ d : (B.val.base.L 0).X → ℕ → Bool, ∃ L F E W,
    FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
    Axis.labels B d L F E W ∧
    (∀ j, MeasurableSet (presence (A.globalLaw B 1) W j)) ∧
    ∀ Good : (B.val.base.L 1).X → Prop, (∀ᵐ w ∂(B.val.base.L 1).μ, Good w) →
      FixedReturn A B d (presence (A.globalLaw B 1) W) (sections d L F)
        (fun w => Good w ∧ DecayAt A B d w)

theorem Marked.projected (extn : Nonempty (Map A.raw B.val)) (h : o.Marked o.index f)
    (sat : Rich A.layout B) (gen : A.gen = modelTime U o.R o.index) :
    ProjectedReturn A B := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  obtain ⟨d,r,hd,hr,hdx⟩ := exists_readable A B extn gen
  have ok := fun i : o.s => A.legal_empty i.property
  have sys := A.axis.draw_system B sat A.closed ok card hd
  obtain ⟨L,F,E,W,labels,hP,named⟩ := A.axis.local_names B sat A.closed ok card hd
  obtain ⟨bm,orth,normal⟩ := Dictionary.sections_valid sys labels.1
  have decay : ∀ᵐ w ∂(B.val.base.L 1).μ, DecayAt A B d w := by
    have sq := A.bottom_square_all B hd
    rw [gen] at sq
    exact sq
  refine ⟨d,L,F,E,W,hd,labels,hP,?_⟩
  intro Good hg
  exact h.return_fixed A B extn sat hd hr hdx hP bm (fun _ => ⟨none,rfl,rfl⟩)
    orth normal named (hg.and decay)

end Obstruction
end Dynamics.JointRotation.Join
