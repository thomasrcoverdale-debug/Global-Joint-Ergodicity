import Dynamics.SixthProjection
/-! # Separating the adjoint kernels by tests supported on index events -/
noncomputable section
open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 1536

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : Measurable i) (hy : MeasurePreserving y μ β)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)

include hx hi hy law in
theorem test_pair (u : Lp ℂ 2 α) (v : Lp ℂ 2 β) (s : Set I) (hs : MeasurableSet s) :
    ∃ w : Lp ℂ 2 μ, (⇑w =ᵐ[μ] fun z => s.indicator (fun _ => v (y z)) (i z)) ∧
      ⟪((pull hx)†) w,u⟫_ℂ = ∫ t in s, ⟪F.op t v,u⟫_ℂ ∂μ.map i := by
  let g := (i ⁻¹' s).indicator (⇑v ∘ y)
  have lg : MemLp g 2 μ := ((Lp.memLp v).comp_measurePreserving hy).indicator (hi hs)
  let w := lg.toLp g
  let G (z : I × Y) := s.indicator (fun _ => v z.2) z.1
  have mg : Measurable G := ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).indicator
    (measurable_fst hs)
  have eg : ⇑w =ᵐ[μ] fun z => G (i z,y z) := by
    refine lg.coeFn_toLp.trans (ae_of_all _ fun z => ?_)
    by_cases h : i z ∈ s <;> simp [G,g,h]
  refine ⟨w,eg,?_⟩
  rw [F.regression_inner hx hi hy.measurable law u w G mg eg,← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases h : t ∈ s
  · simpa only [G,indicator_of_mem h] using (F.op_pairing t u v).symm
  · simp [G,h]

include hx hi hy law in
theorem adjoint_null [SecondCountableTopology (Lp ℂ 2 β)] (u : Lp ℂ 2 α)
    (ann : ∀ w : Lp ℂ 2 μ, ∀ G : I × Y → ℂ, (⇑w =ᵐ[μ] fun z => G (i z,y z)) →
      ⟪((pull hx)†) w,u⟫_ℂ = 0) :
    ∀ᵐ t ∂μ.map i, ((F.op t)†) u = 0 := by
  haveI := isProbabilityMeasure_map (μ := μ) hi.aemeasurable
  have zero (v : Lp ℂ 2 β) : ∀ᵐ t ∂μ.map i, ⟪F.op t v,u⟫_ℂ = 0 := by
    have bound : Integrable (fun t => ⟪F.op t v,u⟫_ℂ) (μ.map i) := by
      refine (integrable_const (‖v‖ * ‖u‖)).mono' (F.inner_measurable u v).aestronglyMeasurable ?_
      exact ae_of_all _ fun t => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (((F.op t).le_of_opNorm_le (F.contractive t) v).trans
          (one_mul _).le) (norm_nonneg _))
    apply bound.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro s hs _
    obtain ⟨w,ew,eq⟩ := F.test_pair hx hi hy law u v s hs
    exact eq.symm.trans (ann w (fun z => s.indicator (fun _ => v z.2) z.1) ew)
  filter_upwards [ae_all_iff.mpr (fun n => zero (denseSeq (Lp ℂ 2 β) n))] with t ht
  have all : (fun v => ⟪F.op t v,u⟫_ℂ) = fun _ => 0 :=
    (denseRange_denseSeq _).equalizer ((F.op t).continuous.inner continuous_const)
      continuous_const (funext ht)
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,inner_zero_right]
  exact congrFun all v

end Dynamics.JointRotation.Plane.Shared.Edge

namespace Dynamics.JointRotation.Join
open Plane Plane.Shared
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1536
variable {J I X Y : Type} [Fintype J] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace I] [StandardBorelSpace Y]
  {ρ : Measure (J → X)} [IsProbabilityMeasure ρ]
  {α : Measure X} {β : Measure Y} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {k : J} {i : (J → X) → I} {y : (J → X) → Y}

def ComplementPair (k : J) (i : (J → X) → I) (y : (J → X) → Y) : Prop :=
  ∀ a b, (i a,y a) = (i b,y b) ↔ ∀ j, j ≠ k → a j = b j

/-- For a tuple split into the marked cell, an index and another block,
the active projection built from the pair kernels is exactly slotActive. -/
theorem slotActive_of_edge (F : Edge I α β)
    (hx : MeasurePreserving (fun z : J → X => z k) ρ α) (hi : Measurable i)
    (hy : MeasurePreserving y ρ β) (pair : ComplementPair k i y)
    (law : ρ.map (fun z => (i z,z k,y z)) = ρ.map i ⊗ₘ F.law) :
    slotActive ρ α k = active (ρ.map i) F.op := by
  haveI : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have eq : (Submodule.span ℂ (slotRegressions hx))ᗮ =
      nullFamily (ρ.map i) (fun t => (F.op t)†) := by
    ext u
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      apply F.adjoint_null hx hi hy law u
      intro w G eg
      exact h _ (Submodule.subset_span
        ⟨w,fun z => G (i z,y z),eg,fun a b e => congrArg G ((pair a b).mpr e),rfl⟩)
    · intro h v hv
      induction hv using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨w,H,ew,hH,rfl⟩ := hr
        obtain ⟨G,mg,e⟩ := Edge.measurable_fibre_version (hi.prodMk hy.measurable)
          w ew (fun a b e => hH a b ((pair a b).mp e))
        exact F.null_regression hx hi hy.measurable law u h w G mg e
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]
  rw [slotActive,dif_pos hx]
  exact congrArg (fun D : Submodule ℂ (Lp ℂ 2 α) => Dᗮ.subtypeL ∘L Dᗮ.orthogonalProjection) eq

end Dynamics.JointRotation.Join
