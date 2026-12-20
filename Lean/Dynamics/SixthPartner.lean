import Dynamics.SixthUngroupOrders
import Dynamics.SixthAuditTransfer
import Dynamics.FifthTransportSquare

/-! # Opposite projection outcomes force vanishing of an exact partner test -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Join
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2200
set_option synthInstance.maxHeartbeats 190000
variable {Ω I J C D X Y Z T R : Type} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    [MeasurableSpace R] [StandardBorelSpace X] [StandardBorelSpace Y]
    [StandardBorelSpace Z] [StandardBorelSpace T]
    [StandardBorelSpace Ω] [StandardBorelSpace I] [StandardBorelSpace J]
    [StandardBorelSpace C] [StandardBorelSpace D]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i : Ω → I} {j : Ω → J}
    {c : Ω → C} {d : Ω → D} {x : Ω → X} {y : Ω → Y} {z : Ω → Z} {t : Ω → T}
    {r : Ω → R}

local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩

theorem GridOrder.partner_test (h : GridOrder μ i j c d x y z t r)
    (hi : Measurable i) (hj : Measurable j) (hc : Measurable c) (hd : Measurable d)
    (hx : Measurable x) (hy : Measurable y) (hr : Measurable r)
    (yi : μ.map (fun w => (y w,i w)) = (μ.map y).prod (μ.map i))
    (P : Lp ℂ 2 (μ.map x) →L[ℂ] Lp ℂ 2 (μ.map x))
    (Q : Lp ℂ 2 (μ.map y) →L[ℂ] Lp ℂ 2 (μ.map y))
    (ex : ∀ K : Edge C (μ.map x) (μ.map z),
      μ.map (fun w => (c w,x w,z w)) = μ.map c ⊗ₘ K.law → P = active (μ.map c) K.op)
    (ey : ∀ N : Edge D (μ.map y) (μ.map t),
      μ.map (fun w => (d w,y w,t w)) = μ.map d ⊗ₘ N.law → Q = active (μ.map d) N.op)
    {u : Lp ℂ 2 (μ.map x)} {v : Lp ℂ 2 (μ.map y)} (pu : P u = u) (qv : Q v = 0)
    (f : I → ℂ) (mf : Measurable f) (uf : ∀ s, ‖f s‖ = 1) :
    (∫ w, f (i w) * ⟪u (x w),v (y w)⟫_ℂ ∂μ) = 0 := by
  obtain ⟨⟨F,G,K,N,hF,_,hK,hN,rect,_⟩,outside⟩ := h
  rw [ex K hK] at pu
  rw [ey N hN] at qv
  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hx.aemeasurable
  haveI := isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  have eq := (outside.cross (F := F.op) (G := G.op) (K := K.op) (N := N.op)
    hi hj hc hd hr (ae_of_ae_map (frame_meas hi hj hc hd).aemeasurable rect)).1
  have iy : μ.map (fun w => (i w,y w)) = (μ.map i).prod (μ.map y) := by
    rw [← Measure.prod_swap,← yi,Measure.map_map measurable_swap (hy.prodMk hi)]
    rfl
  have hf : MemLp f 2 (μ.map i) :=
    MemLp.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun s => (uf s).le)
  have mi : MeasurePreserving i μ (μ.map i) := ⟨hi,rfl⟩
  have mx : MeasurePreserving x μ (μ.map x) := ⟨hx,rfl⟩
  have my : MeasurePreserving y μ (μ.map y) := ⟨hy,rfl⟩
  have zero : ∀ᵐ a ∂μ.map i, ⟪u,F.op a v⟫_ℂ = 0 := by
    filter_upwards [eq] with a ha
    have e := congrArg (fun A => A v) ha
    simp only [comp_apply,qv,map_zero] at e
    rw [← pu,← (spans_active (μ.map c) K.op).symm,adjoint_inner_left,e,inner_zero_right]
  refine Eq.trans (integral_congr_ae ?_) ((F.triple mx mi my hF iy (hf.toLp _) u v).trans ?_)
  · filter_upwards [mi.quasiMeasurePreserving.ae_eq hf.coeFn_toLp] with w hw
    exact congrArg (· * ⟪u (x w),v (y w)⟫_ℂ) hw.symm
  · exact integral_eq_zero_of_ae (zero.mono fun _ h => by simp [h])

end Dynamics.JointRotation.Plane.Shared
