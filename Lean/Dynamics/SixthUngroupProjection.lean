import Dynamics.SixthUngroupGrid
import Dynamics.SixthProjectionNull

/-! # Regressions of the two unwrapped edges at the marked corner
Any joint law on level two may be used. Each edge only requires its
own triple law and marginal. The two edges use opposite orientations. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 1600000

variable {I K : Type}

theorem outside_complement (i : I) (t : Others i) :
    ComplementPair i (fun y : I → K => y t.val) (others t ∘ others i) := by
  intro x y
  constructor
  · intro h j hj
    by_cases he : j = t.val
    · rw [he]
      exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h)
        (⟨⟨j,hj⟩,fun H => he (congrArg Subtype.val H)⟩ : Others t)
  · intro h
    exact Prod.ext (h t.val t.property) (funext fun u => h u.val.val u.val.property)

theorem outside_complement_swap (i : I) (t : Others i) :
    ComplementPair i (others t ∘ others i) (fun y : I → K => y t.val) := by
  intro x y
  rw [← outside_complement i t x y]
  exact ⟨fun h => congrArg Prod.swap h,fun h => congrArg Prod.swap h⟩

section Lift
variable {Ω J X Y : Type} [MeasurableSpace K] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace K] [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure (J → X)}
    {p : Ω → J → X} {x : Ω → X} {u : Ω → K} {v : Ω → Y}
    {idx : (J → X) → K} {out : (J → X) → Y} {k : J}

theorem slotActive_lift_edge
    (hp : MeasurePreserving p μ ρ)
    (mi : Measurable idx) (my : Measurable out)
    (ex : x = fun w => p w k) (ei : u = idx ∘ p) (ey : v = out ∘ p)
    (pair : ComplementPair k idx out)
    (F : Edge K (μ.map x) (μ.map v))
    (law : μ.map (fun w => (u w,x w,v w)) = μ.map u ⊗ₘ F.law) :
    slotActive ρ (μ.map x) k = active (μ.map u) F.op := by
  haveI : IsProbabilityMeasure ρ := by rw [← hp.map_eq]; exact isProbabilityMeasure_map hp.aemeasurable
  have mx : Measurable x := ex ▸ (measurable_pi_apply k).comp hp.measurable
  have mv : Measurable v := ey ▸ my.comp hp.measurable
  haveI := isProbabilityMeasure_map (μ := μ) mx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) mv.aemeasurable
  have hx : MeasurePreserving (fun q => q k) ρ (μ.map x) := by
    refine ⟨measurable_pi_apply _,?_⟩
    rw [← hp.map_eq,Measure.map_map (measurable_pi_apply _) hp.measurable,ex]
    rfl
  have hy : MeasurePreserving out ρ (μ.map v) := by
    refine ⟨my,?_⟩
    rw [← hp.map_eq,Measure.map_map my hp.measurable,ey]
  have eq : μ.map u = ρ.map idx := by
    rw [← hp.map_eq,Measure.map_map mi hp.measurable,ei]
  rw [eq] at law ⊢
  apply slotActive_of_edge F hx mi hy pair
  refine Eq.trans ?_ law
  rw [← hp.map_eq,Measure.map_map
    (mi.prodMk ((measurable_pi_apply k).prodMk my)) hp.measurable]
  exact congrArg (fun z => μ.map z) (funext fun w => Prod.ext (congrFun ei w).symm
    (Prod.ext (congrFun ex w).symm (congrFun ey w).symm))
end Lift

namespace Saturation.Inverse.Ordered.Axis
variable {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j)
  (ν : Measure (B.val.base.L 2).X) [IsProbabilityMeasure ν]
  {ρ σ : Measure (D.support → (B.val.base.L 0).X)}

theorem grid_col_active
    (hp : MeasurePreserving (alongCol B 0 j) ν σ)
    (F : Edge (Others t → (B.val.base.L 0).X)
      (ν.map (a.grid_corner B i j t l)) (ν.map (a.grid_i B i j t l)))
    (law : ν.map (fun w => (a.grid_j B i j t l w,a.grid_corner B i j t l w,a.grid_i B i j t l w)) =
      ν.map (a.grid_j B i j t l) ⊗ₘ F.law) :
    slotActive σ (ν.map (a.grid_corner B i j t l)) i = active (ν.map (a.grid_j B i j t l)) F.op :=
  slotActive_lift_edge hp ((others_meas t).comp (others_meas i)) (measurable_pi_apply t.val)
    (funext (a.meet_col B i j)) rfl (funext (a.meet_col B t.val j))
    (outside_complement_swap i t) F law

theorem grid_row_active
    (hp : MeasurePreserving (a.alongRow B 0 i) ν ρ)
    (F : Edge (B.val.base.L 0).X
      (ν.map (a.grid_corner B i j t l)) (ν.map (a.grid_d B i j t l)))
    (law : ν.map (fun w => (a.grid_c B i j t l w,a.grid_corner B i j t l w,a.grid_d B i j t l w)) =
      ν.map (a.grid_c B i j t l) ⊗ₘ F.law) :
    slotActive ρ (ν.map (a.grid_corner B i j t l)) j = active (ν.map (a.grid_c B i j t l)) F.op :=
  slotActive_lift_edge hp (measurable_pi_apply l.val) ((others_meas l).comp (others_meas j))
    (funext (a.meet_row B i j)) (funext (a.meet_row B i l.val)) rfl
    (outside_complement j l) F law

end Saturation.Inverse.Ordered.Axis
end Dynamics.JointRotation.Join
