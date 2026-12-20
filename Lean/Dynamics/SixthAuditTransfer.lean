import Dynamics.SixthProjection
import Dynamics.SixthPolar
import Dynamics.SixthAuditFamily

/-! # From actual three-cell laws to the two projection transfers
We may test any index weight in L² because the index and the source
cell have product law. -/
open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared.Edge
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1536

variable {Ω I X Y : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Measure X} {β : Measure Y} {δ : Measure I}
  [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ]
  {x : Ω → X} {y : Ω → Y} {i : Ω → I} (F : Edge I α β)
  (hx : MeasurePreserving x μ α) (hi : MeasurePreserving i μ δ)
  (hy : MeasurePreserving y μ β)
  (law : μ.map (fun z => (i z,x z,y z)) = μ.map i ⊗ₘ F.law)
  (ind : μ.map (fun z => (i z,y z)) = δ.prod β)

omit [IsProbabilityMeasure α] in
theorem star_vector (u : Lp ℂ 2 α) :
    ∃ v : Lp ℂ 2 α, ∀ᵐ x ∂α, v x = conj (cellValue u x) := by
  let f := fun x => conj (u x)
  have hf : MemLp f 2 α := by
    apply (Lp.memLp u).mono
    · exact (Complex.continuous_conj.measurable.comp
        (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
    · exact ae_of_all _ fun _ => (RCLike.norm_conj _).le
  refine ⟨hf.toLp _,?_⟩
  filter_upwards [hf.coeFn_toLp,cellValue_ae u] with x e h
  rw [e,h]

include hx hi hy law ind in
theorem triple (f : Lp ℂ 2 δ) (u : Lp ℂ 2 α) (v : Lp ℂ 2 β) :
    (∫ ω, f (i ω) * ⟪u (x ω), v (y ω)⟫_ℂ ∂μ) =
      ∫ t, f t * ⟪u, F.op t v⟫_ℂ ∂δ := by
  let g := fun z : I × X × Y => f z.1 * ⟪u z.2.1, v z.2.2⟫_ℂ
  have mg : Measurable g := ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
    (((Lp.stronglyMeasurable u).measurable.comp measurable_snd.fst).inner
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd.snd))
  obtain ⟨m,_,em⟩ := cell_product (μ := δ) (η := β)
  have hp : MeasurePreserving (fun z => (i z,y z)) μ (δ.prod β) :=
    ⟨hi.measurable.prodMk hy.measurable,ind⟩
  have ig : Integrable (fun ω => g (i ω,x ω,y ω)) μ := by
    apply (L2.integrable_inner (pull hx u) (pull hp (m f v))).congr
    filter_upwards [Lp.coeFn_compMeasurePreserving u hx,Lp.coeFn_compMeasurePreserving (m f v) hp,
      hp.quasiMeasurePreserving.ae (em f v)] with ω h k a
    change ⟪pull hx u ω, pull hp (m f v) ω⟫_ℂ = _
    simp only [g,Function.comp_apply] at h k a ⊢
    change pull hx u ω = u (x ω) at h
    change pull hp (m f v) ω = m f v (i ω,y ω) at k
    rw [h,k,a,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
  refine (F.edge_integral hx hi.measurable hy.measurable law g mg ig).trans ?_
  rw [hi.map_eq]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change (∫ z, f t * ⟪u z.1,v z.2⟫_ℂ ∂F.law t) = f t * ⟪u,F.op t v⟫_ℂ
  rw [integral_const_mul,← inner_conj_symm u, F.op_pairing,← integral_conj]
  simp only [inner_conj_symm]

include hx hi hy law ind in
theorem transfer
    (M : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 β →L[ℂ] Lp ℂ 2 α)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (x ω)) * (cellValue f (i ω) * cellValue g (y ω)) ∂μ)
    (P : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 α) (Q : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 β)
    (self : P† = P)
    (eq : ∀ᵐ t ∂δ, P ∘L F.op t = F.op t ∘L Q) :
    ∀ f g, P (M f g) = M f (Q g) := by
  have eval (f g w) : ⟪w,M f g⟫_ℂ = ∫ t, f t * ⟪w,F.op t g⟫_ℂ ∂δ := by
    rw [test,← F.triple hx hi hy law ind]
    apply integral_congr_ae
    filter_upwards [hx.quasiMeasurePreserving.ae_eq (cellValue_ae w),
      hi.quasiMeasurePreserving.ae_eq (cellValue_ae f),hy.quasiMeasurePreserving.ae_eq
        (cellValue_ae g)] with ω h k a
    simp only [Function.comp_apply] at h k a
    rw [h,k,a,RCLike.inner_apply,mul_comm (conj _),mul_assoc]
  intro f g
  apply ext_inner_left ℂ
  intro w
  rw [← adjoint_inner_left,self,eval,eval]
  apply integral_congr_ae
  filter_upwards [eq] with t ht
  rw [← self,adjoint_inner_left,← comp_apply,ht,comp_apply]

include hx hi hy law ind in
theorem coefficient
    (M : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (i ω)) * (cellValue f (x ω) * cellValue g (y ω)) ∂μ)
    (f : Lp ℂ 2 α) (g : Lp ℂ 2 β) :
    ∃ u : Lp ℂ 2 α, ∀ᵐ ω ∂μ, cellValue (M f g) (i ω) = ⟪u,F.op (i ω) g⟫_ℂ := by
  obtain ⟨u,eu⟩ := star_vector f
  let φ (t : I) := ⟪u,F.op t g⟫_ℂ
  have mφ : Measurable φ := by
    simpa only [inner_conj_symm,Function.comp_def,Complex.conjCLE_apply,φ] using
      Complex.continuous_conj.measurable.comp (F.inner_measurable u g)
  have lφ : MemLp φ 2 δ := by
    refine MemLp.of_bound mφ.aestronglyMeasurable (‖u‖ * ‖g‖) ?_
    exact ae_of_all _ fun t => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (((F.op t).le_of_opNorm_le (F.contractive t) g).trans
        (one_mul _).le) (norm_nonneg _))
  have eq : M f g = lφ.toLp φ := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨w',ew⟩ := star_vector w
    rw [test,L2.inner_def]
    refine Eq.trans ?_ ((F.triple hx hi hy law ind w' u g).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hi.quasiMeasurePreserving.ae_eq ew, hx.quasiMeasurePreserving.ae_eq eu,
        hy.quasiMeasurePreserving.ae_eq (cellValue_ae g)] with ω h k a
      simp only [Function.comp_apply] at h k a
      rw [h,k,a,RCLike.inner_apply,starRingEnd_self_apply,mul_comm (g _)]
    · apply integral_congr_ae
      filter_upwards [ew,cellValue_ae w,lφ.coeFn_toLp] with t h k a
      simp only [φ] at a
      rw [h,k,RCLike.inner_apply,a,mul_comm]
  have hev : cellValue (M f g) =ᵐ[δ] φ := by
    rw [eq]
    exact (cellValue_ae (lφ.toLp φ)).trans lφ.coeFn_toLp
  exact ⟨u,hi.quasiMeasurePreserving.ae_eq hev⟩

include hx hi hy law ind in
theorem compressed
    (A : Submodule ℂ (Lp ℂ 2 α)) (B : Submodule ℂ (Lp ℂ 2 β))
    [CompleteSpace A] [CompleteSpace B]
    (M : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 β →L[ℂ] Lp ℂ 2 δ)
    (test : ∀ f g w, ⟪w,M f g⟫_ℂ =
      ∫ ω, conj (cellValue w (i ω)) * (cellValue f (x ω) * cellValue g (y ω)) ∂μ)
    (P : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ)
    (left : ∀ f g, P (M f g) = M f (B.orthogonalProjection g))
    (lands : ∀ᵐ ω ∂μ, ∀ v ∈ B, F.op (i ω) v ∈ A) :
    ∀ w ∈ Set.range (fun q : Lp ℂ 2 α × Lp ℂ 2 β => M q.1 q.2),
    ∃ (a : A) (v : B), ∀ᵐ ω ∂μ,
      cellValue (P w) (i ω) = ⟪a,Cut.cut A B (F.op (i ω)) v⟫_ℂ := by
  rintro _ ⟨⟨f,g⟩,rfl⟩
  let v := B.orthogonalProjection g
  obtain ⟨u,eu⟩ := F.coefficient hx hi hy law ind M test f v
  refine ⟨A.orthogonalProjection u,v,?_⟩
  filter_upwards [eu,lands] with ω e h
  rw [left,e,← Submodule.adjoint_subtypeL,adjoint_inner_left]
  exact congrArg (fun b => ⟪u,b⟫_ℂ) (Cut.cut_val A B h v).symm
end Dynamics.JointRotation.Plane.Shared.Edge
