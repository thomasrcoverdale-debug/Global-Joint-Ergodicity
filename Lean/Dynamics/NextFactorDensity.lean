import Dynamics.JRotationTorus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Regular

/-! A separating algebra on a compact factor gives L² approximants on
the original system. The factor map need not be one-to-one. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Dynamics.JointRotation.Diagonal.Coding

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y] [T2Space Y]
    [BorelSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.WeaklyRegular]

theorem algebra_dense (A : StarSubalgebra ℂ C(Y,ℂ)) (sep : A.SeparatesPoints)
    {g : Y → ℂ} (hg : MemLp g 2 ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ P ∈ A, (∫ x, ‖g x - P x‖ ^ 2 ∂ν) < ε := by
  have hl : MemLp g (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hg
  obtain ⟨w,hw,hm⟩ := hl.exists_boundedContinuous_integral_rpow_sub_le (by norm_num)
    (show 0 < ε / 8 by positivity)
  have hw' : (∫ x, ‖g x - w x‖ ^ 2 ∂ν) ≤ ε / 8 := by
    simpa only [Real.rpow_two] using hw
  have hm' : MemLp w 2 ν := by simpa using hm
  let G : C(Y,ℂ) := ⟨w,w.continuous⟩
  have cl : G ∈ closure (A : Set C(Y,ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
    exact trivial
  obtain ⟨P,hP,hδ⟩ := Metric.mem_closure_iff.mp cl (Real.sqrt (ε/8)) (by positivity)
  refine ⟨P,hP,?_⟩
  have hb (x) : ‖g x - P x‖ ^ 2 ≤ 2 * ‖g x - w x‖ ^ 2 + ε/4 := by
    have h₁ : ‖w x - P x‖ < Real.sqrt (ε/8) := by
      simpa only [G,ContinuousMap.coe_mk,dist_eq_norm] using
        (ContinuousMap.dist_apply_le_dist (f := G) (g := P) x).trans_lt hδ
    have h₂ := (Real.lt_sqrt (norm_nonneg _)).mp h₁
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (g x) (w x) (P x)) 2
    nlinarith only [h₂,h₃,sq_nonneg (‖g x - w x‖ - ‖w x - P x‖)]
  have hint : Integrable (fun x => ‖g x - w x‖ ^ 2) ν := (hg.sub hm').norm.integrable_sq
  have hu := integral_mono_of_nonneg (μ := ν) (f := fun x => ‖g x - P x‖ ^ 2)
    (ae_of_all _ fun _ => sq_nonneg _)
    ((hint.const_mul (2:ℝ)).add (integrable_const (ε/4))) (ae_of_all _ hb)
  simp only [Pi.add_apply] at hu
  rw [integral_add (hint.const_mul _) (integrable_const _),integral_const_mul] at hu
  simp [integral_const] at hu
  linarith

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {V : Equiv.Perm X}

def pulled (μ : Measure X) (V : Equiv.Perm X) (p : X → Y) : StarSubalgebra ℂ C(Y,ℂ) where
  carrier := {g | Poly μ V (g ∘ p)}
  mul_mem' h k := Poly.mul h k
  add_mem' h k := Poly.add h k
  algebraMap_mem' c := Poly.atom (Eigen.const μ V c)
  star_mem' h := Poly.conj h

theorem pull_dense {p : X → Y} (hp : Measurable p) [(μ.map p).WeaklyRegular]
    (sep : (pulled μ V p).SeparatesPoints) {H : Y → ℂ} (hH : Measurable H)
    (h : MemLp (H ∘ p) 2 μ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, Poly μ V w ∧ (∫ x, ‖H (p x) - w x‖ ^ 2 ∂μ) < ε := by
  haveI : IsProbabilityMeasure (μ.map p) := isProbabilityMeasure_map hp.aemeasurable
  have hm := (memLp_map_measure_iff hH.aestronglyMeasurable hp.aemeasurable).mpr h
  obtain ⟨P,hP,he⟩ := algebra_dense _ sep hm ε hε
  refine ⟨P ∘ p,hP,?_⟩
  rw [integral_map hp.aemeasurable
    ((hH.sub P.continuous.measurable).norm.pow_const 2).aestronglyMeasurable] at he
  exact he

end Dynamics.JointRotation.Diagonal.Coding
