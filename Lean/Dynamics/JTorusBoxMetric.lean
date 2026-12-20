import Dynamics.JTorusBox
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Filter MeasureTheory Topology
open scoped BigOperators Classical Function
noncomputable section
namespace Dynamics.JointRotation

open Dynamics.Joint.Strip
variable {J ι G : Type} [Fintype J] [Fintype ι] [Group G] [Fintype G]

/-- The remaining geometric input may be phrased entirely in terms
of a rotation and a uniformly separated lattice of centers.
No measurable cells or measure estimates need to be included. -/
def LatticeRotation (c : Coordinates J) (e : J ↪ ι ⊕ ι) : Prop :=
  ∀ {H : Type} [Group H] [Fintype H] (q : Grid c →* H), Function.Surjective q →
    ∃ (K : Type) (_ : CommGroup K) (_ : MetricSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (a b : ι → K) (w : Grid c → K),
      separates K ∧ DenseRange (walk a b) ∧
      (∀ t x y : K, dist (t*x) (t*y) = dist x y) ∧
      (∀ u v, w (u*v) = (w u / w 1) * w v) ∧
      (∀ v v', dist (w v) (w v') < 1 → q v = q v') ∧
      ∀ n v, Narrow c e n v → dist (walk a b n) (w v) < 1/4

omit [Fintype J] in
theorem boxes_of_lattice_rotation (c : Coordinates J) (e : J ↪ ι ⊕ ι)
    (h : LatticeRotation c e) : Boxes c e := by
  intro H _ _ q sur
  obtain ⟨K,g,m,t,k,a,b,w,sep,hd,iso,shift,apart,near⟩ := h q sur
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let μ : Measure K := Measure.haarMeasure C
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  let W : ℝ → H → Set K := fun r i => {x | ∃ v, q v = i ∧ dist x (w v) < r}
  let F := fun i => closure (W (1/4) i)
  let V := W (1/3)
  refine ⟨K,g,inferInstance,t,k,inferInstance,inferInstance,inferInstance,μ,
    inferInstance,inferInstance,a,b,F,V,sep,hd,fun _ => isClosed_closure,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Metric.isOpen_iff]
    rintro x ⟨v,hv,hx⟩
    refine ⟨1/3 - dist x (w v),sub_pos.mpr hx,?_⟩
    intro y hy
    refine ⟨v,hv,?_⟩
    exact (dist_triangle y x (w v)).trans_lt (lt_sub_iff_add_lt.mp (Metric.mem_ball.mp hy))
  · intro i x hx
    obtain ⟨y,⟨v,hv,hy⟩,hxy⟩ := Metric.mem_closure_iff.mp hx (1/12) (by norm_num)
    refine ⟨v,hv,(dist_triangle x y (w v)).trans_lt ?_⟩
    linarith
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨v,rfl,hv⟩ ⟨v',rfl,hv'⟩
    apply hij
    apply apart
    apply (dist_triangle (w v) x (w v')).trans_lt
    rw [dist_comm (w v) x]
    linarith
  · intro i
    obtain ⟨u,rfl⟩ := sur i
    have heq : (fun y => (w u / w 1) * y) ⁻¹' V (q u) = V 1 := by
      ext x
      constructor
      · rintro ⟨v,hv,he⟩
        refine ⟨u⁻¹*v,by rw [map_mul,map_inv,hv,inv_mul_cancel],?_⟩
        rw [← iso (w u / w 1), ← shift,mul_inv_cancel_left]
        exact he
      · rintro ⟨v,hv,hx⟩
        refine ⟨u*v,by rw [map_mul,hv,mul_one],?_⟩
        rw [shift,iso]
        exact hx
    rw [← heq]
    exact congrArg ENNReal.toReal (measure_preimage_mul μ _ _).symm
  · intro n v hn
    exact subset_closure (show walk a b n ∈ W (1/4) (q v) from ⟨v,rfl,near n v hn⟩)

