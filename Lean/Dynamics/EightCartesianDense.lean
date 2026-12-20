import Dynamics.EightCartesianBasic
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Density of rectangular tests in the full product Hilbert space

A vector orthogonal to every bounded product test integrates to zero
over every rectangle. The π-system argument works without any countable
generation hypothesis on the underlying measurable space. -/
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence
set_option maxHeartbeats 760000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]

private theorem zero_on_boxes (v : Lp ℂ 2 (spaceLaw ι μ))
    (zero : ∀ d : ι → Set X, (∀ i, MeasurableSet (d i)) →
      (∫ x in Set.univ.pi d, v x ∂spaceLaw ι μ) = 0) : v = 0 := by
  have iv := (Lp.memLp v).integrable (by norm_num)
  have total : (∫ x, v x ∂spaceLaw ι μ) = 0 := by
    simpa using zero (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have all : ∀ s : Set (ι → X), MeasurableSet s → (∫ x in s, v x ∂spaceLaw ι μ) = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ =>
      (∫ x in s, v x ∂spaceLaw ι μ) = 0)
      generateFrom_pi.symm isPiSystem_pi (by simp) ?_ ?_ ?_
    · rintro _ ⟨d,hd,rfl⟩
      exact zero d (fun i => hd i (Set.mem_univ i))
    · intro s hs ih
      rw [setIntegral_compl hs iv,total,ih,sub_zero]
    · intro s hd hs ih
      rw [integral_iUnion hs hd iv.integrableOn]
      simp [ih]
  apply Lp.ext
  exact (iv.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => all s hs)).trans
    (Lp.coeFn_zero _ _ _).symm

theorem rect_dense (P : Submodule ℂ (Lp ℂ 2 (spaceLaw ι μ)))
    (hc : IsClosed (P : Set (Lp ℂ 2 (spaceLaw ι μ))))
    (ht : ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      element (spaceLaw ι μ) (fun x => ∏ i, f i (x i)) ∈ P) : P = ⊤ := by
  rw [← hc.submodule_topologicalClosure_eq,Submodule.topologicalClosure_eq_top_iff]
  apply bot_unique
  intro v hv
  change v = 0
  apply zero_on_boxes
  intro d hd
  let f := fun i => (d i).indicator (fun _ => (1:ℂ))
  let s := Set.univ.pi d
  have hs : MeasurableSet s := MeasurableSet.univ_pi hd
  have m (i) : Measurable (f i) := measurable_const.indicator (hd i)
  have b (i x) : ‖f i x‖ ≤ 1 := by
    by_cases e : x ∈ d i <;> simp [f,e]
  have eq : (fun x : ι → X => ∏ i, f i (x i)) = s.indicator (fun _ => (1:ℂ)) := by
    funext x
    by_cases h : x ∈ s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (Set.mem_univ_pi.mp h i) _
    · rw [Set.indicator_of_not_mem h]
      obtain ⟨i,hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)
  have inner := (Submodule.mem_orthogonal _ _).mp hv _ (ht f m b)
  rw [eq,L2.inner_def] at inner
  have bm : BM (s.indicator (fun _ => (1:ℂ))) := by
    refine ⟨measurable_const.indicator hs,1,zero_le_one,fun x => ?_⟩
    by_cases h : x ∈ s <;> simp [h]
  rw [← integral_indicator hs]
  refine Eq.trans (integral_congr_ae ?_) inner
  filter_upwards [element_ae (μ := spaceLaw ι μ) bm] with x hx
  rw [hx,RCLike.inner_apply]
  by_cases h : x ∈ s <;> simp [h]

end Dynamics.JointRotation.Cartesian
