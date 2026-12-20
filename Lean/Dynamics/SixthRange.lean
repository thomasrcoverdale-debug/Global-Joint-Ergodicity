import Dynamics.SixthProjectionNull

/-! # Closed span of the actual two-input contractions
This gives a common projection for every ordering of a row. It also
identifies projections built from independently chosen kernel versions. -/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap TopologicalSpace
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 180000
variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} {δ : Measure I} [IsProbabilityMeasure α]
  [IsProbabilityMeasure β] [IsProbabilityMeasure δ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : MeasurePreserving i μ δ) (hy : MeasurePreserving y μ β)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)
  (ind : μ.map (fun z => (i z,y z)) = δ.prod β)
  (M : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 β →L[ℂ] Lp ℂ 2 α)
  (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
    ∫ ω, conj (cellValue w (x ω)) * (cellValue f (i ω) * cellValue g (y ω)) ∂μ)

omit [IsProbabilityMeasure α] [IsProbabilityMeasure δ] [IsProbabilityMeasure β]
    [IsProbabilityMeasure μ] in
include hx hi hy test in
theorem prod_regression (f : Lp ℂ 2 δ) (g : Lp ℂ 2 β) (w : Lp ℂ 2 μ)
    (hw : ⇑w =ᵐ[μ] fun z => f (i z) * g (y z)) :
    M f g = ((pull hx)†) w := by
  apply ext_inner_left ℂ
  intro u
  rw [test,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.quasiMeasurePreserving.ae_eq (cellValue_ae u),
    hi.quasiMeasurePreserving.ae_eq (cellValue_ae f),hy.quasiMeasurePreserving.ae_eq
      (cellValue_ae g),hw,Lp.coeFn_compMeasurePreserving u hx] with z eu ef eg ew ep
  change _ = ⟪pull hx u z,w z⟫_ℂ
  simp only [Function.comp_apply] at eu ef eg
  change pull hx u z = u (x z) at ep
  rw [eu,ef,eg,ep,ew,RCLike.inner_apply,mul_comm]

include hx hi hy law ind test in
theorem active_eq [SecondCountableTopology (Lp ℂ 2 β)] :
    active (μ.map i) F.op = lineProj (Set.range fun q : Lp ℂ 2 δ × Lp ℂ 2 β => M q.1 q.2) := by
  let T := Set.range fun q : Lp ℂ 2 δ × Lp ℂ 2 β => M q.1 q.2
  have eq : nullFamily (μ.map i) (fun t => (F.op t)†) = (Submodule.span ℂ T)ᗮ := by
    ext u
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h v hv
      induction hv using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨⟨f,g⟩,rfl⟩ := hr
        obtain ⟨m,_,em⟩ := cell_product (μ := δ) (η := β)
        have hp : MeasurePreserving (fun z => (i z,y z)) μ (δ.prod β) :=
          ⟨hi.measurable.prodMk hy.measurable,ind⟩
        let w := pull hp (m f g)
        have hw : ⇑w =ᵐ[μ] fun z => f (i z) * g (y z) :=
          (Lp.coeFn_compMeasurePreserving (m f g) hp).trans (hp.quasiMeasurePreserving.ae (em f g))
        change ⟪M f g,u⟫_ℂ = _
        rw [prod_regression hx hi hy M test f g w hw]
        exact F.null_regression hx hi.measurable hy.measurable law u h w
          (fun p => f p.1 * g p.2)
          (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
            ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)) hw
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
      | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]
    · intro h
      haveI := isProbabilityMeasure_map (μ := μ) hi.measurable.aemeasurable
      have zero (v : Lp ℂ 2 β) : ∀ᵐ t ∂μ.map i, ⟪F.op t v,u⟫_ℂ = 0 := by
        have bound : Integrable (fun t => ⟪F.op t v,u⟫_ℂ) (μ.map i) := by
          refine (integrable_const (‖v‖ * ‖u‖)).mono' (F.inner_measurable u v).aestronglyMeasurable ?_
          exact ae_of_all _ fun t => (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (((F.op t).le_of_opNorm_le (F.contractive t) v).trans
              (one_mul _).le) (norm_nonneg _))
        apply bound.ae_eq_zero_of_forall_setIntegral_eq_zero
        intro s hs _
        obtain ⟨w,ew,e⟩ := F.test_pair hx hi.measurable hy law u v s hs
        let f := indicatorConstLp 2 hs (measure_ne_top δ s) (1 : ℂ)
        have hw : ⇑w =ᵐ[μ] fun z => f (i z) * v (y z) := by
          have ef : ⇑f =ᵐ[δ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
          filter_upwards [ew,hi.quasiMeasurePreserving.ae_eq ef] with z ez hz
          simp only [Function.comp_apply] at hz
          by_cases hz' : i z ∈ s <;> simp [ez,hz,hz']
        rw [← e,← prod_regression hx hi hy M test f v w hw]
        exact h _ (Submodule.subset_span ⟨(f,v),rfl⟩)
      change ∀ᵐ t ∂μ.map i, ((F.op t)†) u = 0
      filter_upwards [ae_all_iff.mpr (fun n => zero (denseSeq (Lp ℂ 2 β) n))] with t ht
      have all : (fun v => ⟪F.op t v,u⟫_ℂ) = fun _ => 0 :=
        (denseRange_denseSeq _).equalizer ((F.op t).continuous.inner continuous_const)
          continuous_const (funext ht)
      apply ext_inner_left ℂ
      intro v
      rw [adjoint_inner_right,inner_zero_right]
      exact congrFun all v
  exact congrArg (fun D : Submodule ℂ (Lp ℂ 2 α) => Dᗮ.subtypeL ∘L Dᗮ.orthogonalProjection) eq

end Dynamics.JointRotation.Plane.Shared.Edge
