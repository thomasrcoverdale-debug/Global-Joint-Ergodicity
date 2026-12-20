import Dynamics.AdvanceExactGrouped
import Dynamics.AdvanceSquareRegression
import Dynamics.AdvanceExtensionLaw
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import Dynamics.AdvanceSquareSelection
import Dynamics.AdvanceExtensionRoll

-- Source module Dynamics.AdvanceExactCell
section
/-!
# The concrete L² model for a cell

Modify the representative on a null set when the class is unimodular,
so every phase has modulus one at every point. No representative choice
for a moving parameter is needed in this fixed-law statement.
-/
open MeasureTheory Filter
open scoped InnerProduct ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
  {μ : Measure S} {ν : Measure Ω} {x : Ω → S}

def cellValue (v : Lp ℂ 2 μ) (s : S) : ℂ :=
  if ∀ᵐ t ∂μ, ‖v t‖ = 1 then if ‖v s‖ = 1 then v s else 1 else v s

theorem cellValue_measurable (v : Lp ℂ 2 μ) : Measurable (cellValue v) := by
  have mv := (Lp.stronglyMeasurable v).measurable
  unfold cellValue
  by_cases h : ∀ᵐ t ∂μ, ‖v t‖ = 1
  · simp only [if_pos h]
    exact Measurable.ite (measurableSet_eq_fun mv.norm measurable_const) mv measurable_const
  · simp only [if_neg h]
    exact mv

theorem cellValue_ae (v : Lp ℂ 2 μ) : cellValue v =ᵐ[μ] v := by
  by_cases h : ∀ᵐ t ∂μ, ‖v t‖ = 1
  · filter_upwards [h] with s hs
    simp [cellValue,h,hs]
  · exact Eventually.of_forall fun s => by simp [cellValue,h]

theorem cellValue_unit (v : Lp ℂ 2 μ) (h : ∀ᵐ t ∂μ, ‖v t‖ = 1) (s : S) :
    ‖cellValue v s‖ = 1 := by
  by_cases hs : ‖v s‖ = 1 <;> simp [cellValue,h,hs]

theorem lp_cell_model [IsFiniteMeasure μ] (hx : MeasurePreserving x ν μ) :
    CellModel ν x (cellValue (μ := μ)) := by
  have pull (v : Lp ℂ 2 μ) : ∀ᵐ ω ∂ν, cellValue v (x ω) = v (x ω) :=
    hx.quasiMeasurePreserving.ae_eq (cellValue_ae v)
  refine ⟨cellValue_measurable,⟨?_,?_⟩,?_,?_⟩
  · intro c u
    filter_upwards [pull (c • u),pull u,hx.quasiMeasurePreserving.ae_eq
      (Lp.coeFn_smul c u)] with ω e₁ e₂ e₃
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at e₃ ⊢
    rw [e₁,e₂,e₃]
  · intro u v h
    have e : cellValue u =ᵐ[ν.map x] cellValue v := by
      exact (ae_map_iff hx.measurable.aemeasurable
        (measurableSet_eq_fun (cellValue_measurable u) (cellValue_measurable v))).mpr h
    rw [hx.map_eq] at e
    exact Lp.ext ((cellValue_ae u).symm.trans (e.trans (cellValue_ae v)))
  · intro u v
    have m : Measurable (fun t => conj (cellValue u t) * cellValue v t) :=
      (Complex.conjCLE.continuous.measurable.comp (cellValue_measurable u)).mul
        (cellValue_measurable v)
    rw [L2.inner_def,← integral_map hx.measurable.aemeasurable m.aestronglyMeasurable,
      hx.map_eq]
    apply integral_congr_ae
    filter_upwards [cellValue_ae u,cellValue_ae v] with t hu hv
    simp only [hu,hv,RCLike.inner_apply,mul_comm]
  · intro h mh uh
    have mem : MemLp h 2 μ := MemLp.of_bound mh.aestronglyMeasurable 1
      (Eventually.of_forall fun t => (uh t).le)
    let v := mem.toLp h
    have ev : v =ᵐ[μ] h := mem.coeFn_toLp
    have uv : ∀ᵐ t ∂μ, ‖v t‖ = 1 := by
      filter_upwards [ev] with t ht
      rw [ht,uh]
    exact ⟨v,cellValue_unit v uv,
      hx.quasiMeasurePreserving.ae_eq ((cellValue_ae v).trans ev)⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactProductMap
section
/-!
# The actual bilinear contraction on three cells

Independence of the two source cells makes pointwise multiplication a
bounded bilinear map into the L² space of their common law. Composing
with the adjoint of the target pullback gives the tested conditional
contraction used in grouped_from_stationary.
-/

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {S T R Ω : Type} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace R] [MeasurableSpace Ω]
  {μ : Measure S} {η : Measure T} {ρ : Measure R} {ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure η] in
private theorem prod_mem (f : Lp ℂ 2 μ) (g : Lp ℂ 2 η) :
    MemLp (fun p : S × T => f p.1 * g p.2) 2 (μ.prod η) := by
  have mf := (Lp.stronglyMeasurable f).measurable
  have mg := (Lp.stronglyMeasurable g).measurable
  apply (memLp_two_iff_integrable_sq_norm
    ((mf.comp measurable_fst).mul (mg.comp measurable_snd)).aestronglyMeasurable).mpr
  have i := (memLp_two_iff_integrable_sq_norm mf.aestronglyMeasurable).mp (Lp.memLp f)
  have j := (memLp_two_iff_integrable_sq_norm mg.aestronglyMeasurable).mp (Lp.memLp g)
  simpa only [norm_mul,mul_pow] using i.mul_prod j

/-- The Hilbert tensor norm identity on elementary tensors, with its
pointwise almost everywhere interpretation. -/
theorem cell_product :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 η →L[ℂ] Lp ℂ 2 (μ.prod η),
      (∀ f g, ‖M f g‖ = ‖f‖ * ‖g‖) ∧
      ∀ f g, ∀ᵐ p ∂μ.prod η, M f g p = f p.1 * g p.2 := by
  let m := fun (f : Lp ℂ 2 μ) (g : Lp ℂ 2 η) => (prod_mem f g).toLp _
  have ae (f g) : ∀ᵐ p ∂μ.prod η, m f g p = f p.1 * g p.2 := (prod_mem f g).coeFn_toLp
  have fst {u v : S → ℂ} (e : u =ᵐ[μ] v) : ∀ᵐ p ∂μ.prod η, u p.1 = v p.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq e
  have snd {u v : T → ℂ} (e : u =ᵐ[η] v) : ∀ᵐ p ∂μ.prod η, u p.2 = v p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq e
  have add₁ (f f' g) : m (f + f') g = m f g + m f' g := by
    apply Lp.ext
    filter_upwards [ae (f+f') g,ae f g,ae f' g,fst (Lp.coeFn_add f f'),
      Lp.coeFn_add (m f g) (m f' g)] with p a b c d e
    rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c,add_mul]
  have smul₁ (c : ℂ) (f g) : m (c • f) g = c • m f g := by
    apply Lp.ext
    filter_upwards [ae (c • f) g,ae f g,fst (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (m f g)] with p a b d e
    rw [a,d,e,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,mul_assoc]
  have add₂ (f g g') : m f (g + g') = m f g + m f g' := by
    apply Lp.ext
    filter_upwards [ae f (g+g'),ae f g,ae f g',snd (Lp.coeFn_add g g'),
      Lp.coeFn_add (m f g) (m f g')] with p a b c d e
    rw [a,d,e,Pi.add_apply,Pi.add_apply,b,c,mul_add]
  have smul₂ (c : ℂ) (f g) : m f (c • g) = c • m f g := by
    apply Lp.ext
    filter_upwards [ae f (c • g),ae f g,snd (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (m f g)] with p a b d e
    rw [a,d,e,Pi.smul_apply,Pi.smul_apply,b,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have normm (f g) : ‖m f g‖ = ‖f‖ * ‖g‖ := by
    have inner : ⟪m f g,m f g⟫ = ⟪f,f⟫ * ⟪g,g⟫ := by
      rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards [ae f g] with p hp
      simp only [hp,inner_self_eq_norm_sq_to_K,norm_mul,RCLike.ofReal_mul,mul_pow]
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      ← mul_pow] at inner
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    exact_mod_cast inner
  let L := LinearMap.mk₂ ℂ m add₁ smul₁ add₂ smul₂
  have bound (f g) : ‖L f g‖ ≤ 1 * ‖f‖ * ‖g‖ := by
    rw [one_mul]
    exact (normm _ _).le
  exact ⟨L.mkContinuous₂ 1 bound,normm,ae⟩

variable
  {x : Ω → S} {y : Ω → T} {z : Ω → R}

theorem cell_contraction (hx : MeasurePreserving x ν μ) (hy : MeasurePreserving y ν η)
    (hz : MeasurePreserving z ν ρ) (ind : ν.map (fun ω => (x ω,y ω)) = μ.prod η) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ρ,
      (∀ f g, ‖M f g‖ ≤ ‖f‖ * ‖g‖) ∧
      ∀ f g h, ⟪h,M f g⟫ = ∫ ω, conj (cellValue h (z ω)) *
        (cellValue f (x ω) * cellValue g (y ω)) ∂ν := by
  have pair : MeasurePreserving (fun ω => (x ω,y ω)) ν (μ.prod η) :=
    ⟨hx.measurable.prodMk hy.measurable,ind⟩
  let A : Lp ℂ 2 (μ.prod η) →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ _ pair
  let B : Lp ℂ 2 ρ →ₗᵢ[ℂ] Lp ℂ 2 ν := Lp.compMeasurePreservingₗᵢ ℂ _ hz
  let C := (B.toContinuousLinearMap)† ∘L A.toContinuousLinearMap
  obtain ⟨m,nm,em⟩ := cell_product (μ := μ) (η := η)
  refine ⟨(compL ℂ _ _ _ C) ∘L m,?_,?_⟩
  · intro f g
    change ‖((B.toContinuousLinearMap)†) (A (m f g))‖ ≤ _
    have b : ‖((B.toContinuousLinearMap)†)‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact opNorm_le_bound _ zero_le_one (fun v => by simp)
    refine (((B.toContinuousLinearMap)†).le_opNorm _).trans ?_
    rw [A.norm_map,nm]
    exact mul_le_of_le_one_left (by positivity) b
  · intro f g h
    have e : ∀ᵐ ω ∂ν, A (m f g) ω = f (x ω) * g (y ω) :=
      (Lp.coeFn_compMeasurePreserving (m f g) pair).trans
        (pair.quasiMeasurePreserving.ae (em f g))
    have b : ∀ᵐ ω ∂ν, B h ω = h (z ω) := Lp.coeFn_compMeasurePreserving h hz
    change ⟪h,((B.toContinuousLinearMap)†) (A (m f g))⟫ = _
    rw [adjoint_inner_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e,b,hx.quasiMeasurePreserving.ae_eq (cellValue_ae f),
      hy.quasiMeasurePreserving.ae_eq (cellValue_ae g),
      hz.quasiMeasurePreserving.ae_eq (cellValue_ae h)] with ω he hb fx gy hy'
    change ⟪B h ω,A (m f g) ω⟫ = _
    simp only [Function.comp_apply] at fx gy hy'
    rw [hb,he,RCLike.inner_apply,fx,gy,hy',mul_comm]

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceExactSupport
section
/-!
# Exact lines belong to the contraction range

A singleton split gives an elementary tensor in the two source spaces.
Testing the contraction against every target vector identifies its
image with the original line. Consequently the two corresponding
range projections fix every simultaneous exact line.
-/

open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane

variable {ι Ω X Y Z T R : Type} [MeasurableSpace Ω]
  [MeasurableSpace T] [MeasurableSpace R]
  {L : ι → Type} [∀ k, MeasurableSpace (L k)]
  {ν : Measure Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {r : Ω → (∀ k, L k)} {z : Ω → R} {i : ι} {t : (∀ k, L k) → T}
  {f : X → L i → ℂ} {g : Y → T → ℂ} {p : Z → R → ℂ}

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem split_in_range (xf : CellModel ν (fun ω => r ω i) f)
    (yg : CellModel ν (t ∘ r) g) (zp : CellModel ν z p)
    (s : T → (∀ k, L k)) (ms : Measurable s)
    (rest : ∀ l k, k ≠ i → s (t l) k = l k)
    (M : X →L[ℂ] Y →L[ℂ] Z)
    (test : ∀ x y w, ⟪w,M x y⟫ =
      ∫ ω, conj (p w (z ω)) * (f x (r ω i) * g y (t (r ω))) ∂ν) :
    splitLines ν z r p i ⊆ Set.range (fun q : X × Y => M q.1 q.2) := by
  rintro v ⟨_,_,a,b,ma,ua,mb,ub,ib,h⟩
  obtain ⟨x,_,hx⟩ := xf.unit a ma ua
  obtain ⟨y,_,hy⟩ := yg.unit (b ∘ s) (mb.comp ms) (fun u => ub _)
  refine ⟨(x,y),?_⟩
  apply ext_inner_left ℂ
  intro w
  change ⟪w,M x y⟫ = _
  rw [test,zp.pair]
  apply integral_congr_ae
  filter_upwards [h,hx,hy] with ω he ha hb
  simp only [Function.comp_apply] at he ha hb ⊢
  rw [ha,hb,ib _ _ (rest (r ω)),he]


/-- For commuting active projections built from two contraction
ranges, obtain the idempotence, containment and common-line assertions
used in grouped_from_stationary. -/
theorem common_contraction_support [CompleteSpace Z] {A B S T : Set Z}
    (sa : S ⊆ A) (tb : T ⊆ B)
    (comm : lineProj A ∘L lineProj B = lineProj B ∘L lineProj A) :
    let R := lineProj A ∘L lineProj B
    R ∘L R = R ∧ (∀ w, R w ∈ lineSpan A) ∧
      (∀ w, w ∈ S → w ∈ T → w ∈ Set.range R) := by
  have fix (D : Set Z) {w : Z} (h : w ∈ D) : lineProj D w = w :=
    lineProj_fixes _ (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span h))
  refine ⟨?_,fun w => lineProj_range A _,?_⟩
  · ext w
    simp only [comp_apply]
    rw [show lineProj B (lineProj A (lineProj B w)) =
      lineProj A (lineProj B (lineProj B w)) from DFunLike.congr_fun comm.symm _,
      lineProj_fixes _ (lineProj_range B w),lineProj_fixes _ (lineProj_range A _)]
  · intro w hs ht
    exact ⟨w,by rw [comp_apply,fix _ (tb ht),fix _ (sa hs)]⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceSquareColumns
section
/-!
# Obtaining the column laws from the conditional product identity

Translate the conditional expectation identity for one family of planes
into the kernel law used in the square argument. Each marginal is a
single-column assertion. The finite joint law is proved from the
conditional product property, not assumed at the level of the sampled
parameters.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
open Join.Saturation.Inverse

variable {B Ω X J : Type} [Fintype J] [MeasurableSpace B] [MeasurableSpace X]
    {R : J → MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure B} [IsProbabilityMeasure ρ]
    {b : Ω → B} {K : Kernel B X} [IsMarkovKernel K]

private theorem marginal_ce (hb : MeasurePreserving b μ ρ)
    {x : Ω → X} (hx : Measurable x)
    (law : μ.map (fun ω => (b ω,x ω)) = ρ ⊗ₘ K)
    {t : Set X} (ht : MeasurableSet t) :
    (fun ω => (K (b ω) t).toReal) =ᵐ[μ]
      μ[(x ⁻¹' t).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap b inferInstance] := by
  have h := K.measurable_coe ht
  have h' : Measurable (fun ω => K (b ω) t) := h.comp hb.measurable
  have hbm : Measurable[MeasurableSpace.comap b inferInstance] b :=
    Measurable.of_comap_le le_rfl
  have hi : Integrable (fun ω => (K (b ω) t).toReal) μ := by
    refine (integrable_const (1 : ℝ)).mono' h'.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  refine ae_eq_condExp_of_forall_setIntegral_eq hb.measurable.comap_le
    ((integrable_const _).indicator (hx ht)) (fun _ _ _ => hi.integrableOn) ?_
    (h.ennreal_toReal.comp hbm).aestronglyMeasurable
  rintro _ ⟨c,hc,rfl⟩ _
  have ev := congrArg (fun v : Measure (B × X) => v (c ×ˢ t)) law
  dsimp only at ev
  rw [Measure.map_apply (hb.measurable.prodMk hx) (hc.prod ht),
    Measure.compProd_apply_prod hc ht, ← hb.map_eq, setLIntegral_map hc h hb.measurable] at ev
  rw [integral_toReal h'.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    integral_indicator (hx ht), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply (hx ht), inter_comm, ← ev]
  rfl

/-- A conditional product identity on the actual plane fields determines
all finite rectangular tests of the selected columns. -/
theorem conditional_box (hb : MeasurePreserving b μ ρ)
    (hR : ∀ i, R i ≤ m) {x : J → Ω → X} (hx : ∀ i, Measurable[R i] (x i))
    (law : ∀ i, μ.map (fun ω => (b ω,x i ω)) = ρ ⊗ₘ K)
    (prod : ProductLaw μ (MeasurableSpace.comap b inferInstance) R
      (fun _ => MeasurableSpace.comap b inferInstance))
    {c : Set B} (hc : MeasurableSet c) {t : J → Set X} (ht : ∀ i, MeasurableSet (t i)) :
    μ ((⋂ i, x i ⁻¹' t i) ∩ b ⁻¹' c) = ∫⁻ a in c, ∏ i, K a (t i) ∂ρ := by
  classical
  let M := MeasurableSpace.comap b inferInstance
  letI : MeasurableSpace Ω := m
  let E := ⋂ i, x i ⁻¹' t i
  let F := fun i => (x i ⁻¹' t i).indicator (fun _ => (1 : ℝ))
  have hF i : StronglyMeasurable[R i] (F i) :=
    stronglyMeasurable_const.indicator (hx i (ht i))
  have bF i : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖F i ω‖ ≤ C := by
    refine ⟨1,ae_of_all _ fun ω => ?_⟩
    by_cases h : ω ∈ x i ⁻¹' t i <;> simp [F,h]
  have eF : (∏ i, F i) = E.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    rw [Finset.prod_apply]
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (mem_iInter.mp h i) _
    · rw [indicator_of_not_mem h]
      have : ∃ i, ω ∉ x i ⁻¹' t i := by
        by_contra! h'
        exact h (mem_iInter.mpr h')
      obtain ⟨i,hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)
  have test := prod F hF bF
  rw [eF] at test
  have each : ∀ᵐ ω ∂μ, ∀ i, (μ[F i|M]) ω = (K (b ω) (t i)).toReal :=
    ae_all_iff.mpr fun i =>
      (marginal_ce hb ((hx i).mono (hR i) le_rfl) (law i) (ht i)).symm
  have he : MeasurableSet E :=
    MeasurableSet.iInter fun i => hR i _ (hx i (ht i))
  have hm : M ≤ m := hb.measurable.comap_le
  have hc' : MeasurableSet[M] (b ⁻¹' c) := ⟨c,hc,rfl⟩
  let f := fun a => ∏ i, K a (t i)
  have mf : Measurable f := Finset.measurable_prod _ fun i _ => K.measurable_coe (ht i)
  have fin (a) : f a ≠ ∞ := ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _)
  have nn : 0 ≤ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) :=
    ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have lhs : (∫⁻ ω in b ⁻¹' c, ENNReal.ofReal
      (μ[E.indicator (fun _ => (1 : ℝ)) | M] ω) ∂μ) = μ (E ∩ b ⁻¹' c) := by
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg nn)),
      setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator he) hc',
      integral_indicator he, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply he, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  change μ (E ∩ b ⁻¹' c) = ∫⁻ a in c, f a ∂ρ
  rw [← lhs, ← hb.map_eq, setLIntegral_map hc mf hb.measurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (test.and each)] with ω h
  change ENNReal.ofReal (μ[E.indicator (fun _ => (1 : ℝ)) | M] ω) = f (b ω)
  trans ENNReal.ofReal (f (b ω)).toReal
  · congr 1
    rw [h.1, Finset.prod_apply, show f (b ω) = ∏ i, K (b ω) (t i) from rfl, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => h.2 i
  · exact ENNReal.ofReal_toReal (fin _)


variable {Q Y U : Type} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace U]
  {π : Kernel B Q} [IsMarkovKernel π] {η : Kernel U Y} [IsMarkovKernel η]
  {e : Q → U} {y : Ω → J → Y} {v : Ω → B × (J → Q)}

/-- A one-column marginal specifies the joint law of the parameter and
the state at its intersection with the row. It makes no reference to
other columns. -/
def Single (μ : Measure Ω) (ρ : Measure B) (π : Kernel B Q) [IsMarkovKernel π]
    (η : Kernel U Y) [IsMarkovKernel η] {e : Q → U} (he : Measurable e)
    (y : Ω → J → Y) (v : Ω → B × (J → Q)) : Prop :=
  ∀ i, μ.map (fun ω => ((v ω).1, (v ω).2 i, y ω i)) =
    ρ ⊗ₘ (π ⊗ₖ η.comap (fun z : B × Q => e z.2) (he.comp measurable_snd))

/-- The single-column marginals and the first conditional product law of
(9) imply the selected-column formula used by the parameter identity. -/
theorem Single.columns (he : Measurable e)
    (hb : MeasurePreserving (fun ω => (v ω).1) μ ρ)
    (hR : ∀ i, R i ≤ m)
    (hx : ∀ i, Measurable[R i] (fun ω => ((v ω).2 i, y ω i)))
    (law : Single μ ρ π η he y v)
    (prod : ProductLaw μ (MeasurableSpace.comap (fun ω => (v ω).1) inferInstance) R
      (fun _ => MeasurableSpace.comap (fun ω => (v ω).1) inferInstance)) :
    Columns μ ρ π η e y v := by
  intro c hc t ht d hd
  let x i := fun ω => ((v ω).2 i, y ω i)
  let r := fun i => t i ×ˢ d i
  have ebox : y ⁻¹' univ.pi d ∩ v ⁻¹' (c ×ˢ univ.pi t) =
      (⋂ i, x i ⁻¹' r i) ∩ (fun ω => (v ω).1) ⁻¹' c := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, forall_const,
      mem_prod, mem_iInter, x, r, forall_and]
    tauto
  have h := conditional_box hb hR hx law prod hc (fun i => (ht i).prod (hd i))
  rw [ebox]
  refine h.trans ?_
  apply lintegral_congr
  intro a
  refine Finset.prod_congr rfl ?_
  intro i _
  exact Kernel.compProd_apply_prod (ht i) (hd i)

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareRectangle
section
/-! # From the four cell distributions to the operator rectangle

The grouped probability space may vary with the outside parameters.
Only the two-cell distributions survive in the four edge operators.
-/
open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω X Y Z T : Type} {A B : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
  {μ : Measure Ω} {α : Measure X} {β : Measure Y} {γ : Measure Z} {δ : Measure T}
  {x : Ω → X} {y : Ω → Y} {z : Ω → Z} {t : Ω → T}

theorem coupling_inner (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β)
    (u : Lp ℂ 2 α) (v : Lp ℂ 2 β) :
    ⟪coupling hx hy v,u⟫_ℂ = ∫ r, ⟪v r.2,u r.1⟫_ℂ ∂μ.map (fun ω => (x ω,y ω)) := by
  have hm : Measurable fun r : X × Y => ⟪v r.2,u r.1⟫_ℂ :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).inner
      ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)
  rw [coupling,comp_apply,adjoint_inner_left,L2.inner_def,
    integral_map (hx.measurable.prodMk hy.measurable).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  have e : (pull hx u : Ω → ℂ) =ᵐ[μ] (u : X → ℂ) ∘ x := Lp.coeFn_compMeasurePreserving u hx
  have f : (pull hy v : Ω → ℂ) =ᵐ[μ] (v : Y → ℂ) ∘ y := Lp.coeFn_compMeasurePreserving v hy
  filter_upwards [e,f] with ω hω kω
  rw [hω,kω]
  rfl

/-- Couplings from different realizations agree whenever the pair laws agree. -/
theorem coupling_eq {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {x' : Ω' → X} {y' : Ω' → Y}
    (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β)
    (hx' : MeasurePreserving x' ν α) (hy' : MeasurePreserving y' ν β)
    (law : μ.map (fun ω => (x ω,y ω)) = ν.map (fun ω => (x' ω,y' ω))) :
    coupling hx hy = coupling hx' hy' := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun u => ?_
  rw [coupling_inner,coupling_inner,law]

/-- Grouped column data from marginal laws and the four event regressions. -/
def columns_of_regression [IsProbabilityMeasure μ]
    (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β)
    (hz : MeasurePreserving z μ γ) (ht : MeasurePreserving t μ δ)
    (ha : A ≤ m) (hb : B ≤ m)
    (mx : Measurable[A] x) (mz : Measurable[A] z)
    (my : Measurable[B] y) (mt : Measurable[B] t)
    (av : Stable μ (MeasurableSpace.comap y inferInstance) A
      (MeasurableSpace.comap x inferInstance))
    (al : Stable μ (MeasurableSpace.comap t inferInstance) A
      (MeasurableSpace.comap z inferInstance))
    (bu : Stable μ (MeasurableSpace.comap x inferInstance) B
      (MeasurableSpace.comap y inferInstance))
    (bw : Stable μ (MeasurableSpace.comap z inferInstance) B
      (MeasurableSpace.comap t inferInstance)) :
    ColumnData (coupling hx hy) (coupling hz ht) (coupling hx hz) (coupling hy ht)
      (Lp ℂ 2 μ) where
  u := pull hx
  v := pull hy
  w := pull hz
  l := pull ht
  A := project μ ha
  B := project μ hb
  sa := project_self ha
  sb := project_self hb
  au := project_pull hx ha mx
  aw := project_pull hz ha mz
  bv := project_pull hy hb my
  bl := project_pull ht hb mt
  left := rfl
  right := rfl
  av := regression hx hy ha av
  al := regression hz ht ha al
  bu := by rw [coupling_reverse]; exact regression hy hx hb bu
  bw := by rw [coupling_reverse]; exact regression ht hz hb bw

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareEdges
section
/-! # Operators indexed by a coupling kernel

Each edge operator depends on one parameter. The ambient grouped law
can depend on all parameters simultaneously. Matching only the four
pair marginals and testing real events recovers the operator rectangle.
-/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

/-- A family of two-cell laws with the prescribed cell marginals. -/
structure Edge (I : Type) [MeasurableSpace I] {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] (α : Measure X) (β : Measure Y) where
  law : Kernel I (X × Y)
  left : ∀ i, MeasurePreserving Prod.fst (law i) α
  right : ∀ i, MeasurePreserving Prod.snd (law i) β

namespace Edge
variable {Ω X Y I : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] {μ : Measure Ω} {α : Measure X} {β : Measure Y}
  {x : Ω → X} {y : Ω → Y} (e : Edge I α β)

def op (i : I) : Lp ℂ 2 β →L[ℂ] Lp ℂ 2 α := coupling (e.left i) (e.right i)

theorem realize (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β)
    {i : I} (eq : μ.map (fun ω => (x ω,y ω)) = e.law i) :
    coupling hx hy = e.op i := by
  apply coupling_eq
  rw [eq]
  exact (Measure.map_id (μ := e.law i)).symm

theorem inner_measurable (u : Lp ℂ 2 α) (v : Lp ℂ 2 β) :
    Measurable fun i => ⟪e.op i v,u⟫_ℂ := by
  have hm : Measurable fun r : X × Y => ⟪v r.2,u r.1⟫_ℂ :=
    ((Lp.stronglyMeasurable v).measurable.comp measurable_snd).inner
      ((Lp.stronglyMeasurable u).measurable.comp measurable_fst)
  have eq : (fun i => ⟪e.op i v,u⟫_ℂ) =
      fun i => ∫ r : X × Y, ⟪v r.2,u r.1⟫_ℂ ∂e.law i := by
    funext i
    rw [op,coupling_inner]
    change (∫ r : X × Y, ⟪v r.2,u r.1⟫_ℂ ∂(e.law i).map id) = _
    rw [Measure.map_id]
  rw [eq]
  exact (hm.stronglyMeasurable.integral_kernel (κ := e.law)).measurable

/-- Measurable dependence of each operator applied to a fixed test. -/
theorem op_measurable [MeasurableSpace (Lp ℂ 2 α)] [BorelSpace (Lp ℂ 2 α)]
    [SecondCountableTopology (Lp ℂ 2 α)] {J : Type} [Countable J]
    (b : HilbertBasis J ℂ (Lp ℂ 2 α)) (v : Lp ℂ 2 β) :
    Measurable fun i => e.op i v := by
  have h : ∀ j, Measurable fun i => b.repr (e.op i v) j := by
    intro j
    simp_rw [HilbertBasis.repr_apply_apply,← inner_conj_symm (b j)]
    exact Complex.conjCLE.continuous.measurable.comp (e.inner_measurable (b j) v)
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset J))
    (fun s => s.measurable_sum (f := fun j i => b.repr (e.op i v) j • b j)
      (fun j _ => (h j).smul_const (b j))) ?_
  exact tendsto_pi_nhds.mpr (fun i => b.hasSum_repr (e.op i v))

end Edge

variable {Ω X Y Z T I J C D : Type} [m : MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
  {μ : Measure Ω} {α : Measure X} {β : Measure Y} {γ : Measure Z} {δ : Measure T}
  {F : Edge I α β} {G : Edge J γ δ} {K : Edge C α γ} {N : Edge D β δ}
  {i : I} {j : J} {c : C} {d : D}

/-- A grouped fiber specified entirely in terms of measures and events. -/
structure Fiber (μ : Measure Ω) (F : Edge I α β) (G : Edge J γ δ)
    (K : Edge C α γ) (N : Edge D β δ) (i : I) (j : J) (c : C) (d : D) where
  x : Ω → X
  y : Ω → Y
  z : Ω → Z
  t : Ω → T
  top : MeasurePreserving (fun ω => (x ω,y ω)) μ (F.law i)
  bottom : MeasurePreserving (fun ω => (z ω,t ω)) μ (G.law j)
  left : μ.map (fun ω => (x ω,z ω)) = K.law c
  right : μ.map (fun ω => (y ω,t ω)) = N.law d
  av : Stable μ (MeasurableSpace.comap y inferInstance)
    (MeasurableSpace.comap (fun ω => (x ω,z ω)) inferInstance)
    (MeasurableSpace.comap x inferInstance)
  al : Stable μ (MeasurableSpace.comap t inferInstance)
    (MeasurableSpace.comap (fun ω => (x ω,z ω)) inferInstance)
    (MeasurableSpace.comap z inferInstance)
  bu : Stable μ (MeasurableSpace.comap x inferInstance)
    (MeasurableSpace.comap (fun ω => (y ω,t ω)) inferInstance)
    (MeasurableSpace.comap y inferInstance)
  bw : Stable μ (MeasurableSpace.comap z inferInstance)
    (MeasurableSpace.comap (fun ω => (y ω,t ω)) inferInstance)
    (MeasurableSpace.comap t inferInstance)

theorem Fiber.rect [IsProbabilityMeasure μ] (q : Fiber μ F G K N i j c d) :
    Rect (F.op i) (G.op j) (K.op c) (N.op d) := by
  have hx : MeasurePreserving q.x μ α := (F.left i).comp q.top
  have hy : MeasurePreserving q.y μ β := (F.right i).comp q.top
  have hz : MeasurePreserving q.z μ γ := (G.left j).comp q.bottom
  have ht : MeasurePreserving q.t μ δ := (G.right j).comp q.bottom
  have ha := (hx.measurable.prodMk hz.measurable).comap_le
  have hb := (hy.measurable.prodMk ht.measurable).comap_le
  have pa : Measurable[MeasurableSpace.comap (fun ω => (q.x ω,q.z ω)) inferInstance]
      (fun ω => (q.x ω,q.z ω)) := Measurable.of_comap_le le_rfl
  have pb : Measurable[MeasurableSpace.comap (fun ω => (q.y ω,q.t ω)) inferInstance]
      (fun ω => (q.y ω,q.t ω)) := Measurable.of_comap_le le_rfl
  have h := (columns_of_regression hx hy hz ht ha hb pa.fst pa.snd pb.fst pb.snd
    q.av q.al q.bu q.bw).rect
  rw [F.realize hx hy q.top.map_eq,G.realize hz ht q.bottom.map_eq,
      K.realize hx hz q.left,N.realize hy ht q.right] at h
  exact h

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareFixed
section
/-! # Fixed grouped squares from conditional probability laws

An arbitrary realization of the four-cell law is permitted at each outside
sample. The Hilbert spaces are determined by the four fixed cell marginals.
-/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω X Y Z T I J C D : Type} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C] [MeasurableSpace D]
  {α : Measure X} {β : Measure Y} {γ : Measure Z} {δ : Measure T}
  {F : Edge I α β} {G : Edge J γ δ} {K : Edge C α γ} {N : Edge D β δ}
  [SecondCountableTopology (Lp ℂ 2 α)]

theorem basis_countable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SecondCountableTopology H] {ι : Type} (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (b i) (1 / 2)) ?_ (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i,Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply Metric.ball_disjoint_ball
  have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
  rw [inner_sub_right,b.orthonormal.inner_eq_zero hij,sub_zero,
    inner_self_eq_norm_sq_to_K,b.orthonormal.1 i,one_mul] at h
  rw [dist_eq_norm]
  norm_num at h ⊢
  exact h

/-- A separable target suffices for measurability of all edge images. -/
theorem Edge.measurable [MeasurableSpace (Lp ℂ 2 α)] [BorelSpace (Lp ℂ 2 α)]
    (e : Edge I α β) (v : Lp ℂ 2 β) : Measurable fun i => e.op i v := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 α)
  haveI := basis_countable b
  exact e.op_measurable b v

omit [SecondCountableTopology (Lp ℂ 2 α)] in
theorem Edge.contractive (e : Edge I α β) (i : I) : ‖e.op i‖ ≤ 1 := by
  refine (opNorm_comp_le ((pull (e.left i))†) (pull (e.right i))).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_one₀ (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    (LinearIsometry.norm_toContinuousLinearMap_le _)

variable [SecondCountableTopology (Lp ℂ 2 β)] [StandardBorelSpace Ω]
  [StandardBorelSpace I] [StandardBorelSpace C] [StandardBorelSpace D]
  {ρ : Measure Ω} {ν : Measure I} {κ : Measure C} {τ : Measure D}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] [IsProbabilityMeasure τ]
  {i : Ω → I} {j : Ω → J} {c : Ω → C} {d : Ω → D}

/-- The grouped square conclusions with no operator identities assumed.
Even the ambient space of a conditional fiber can vary with the sample. -/
theorem fixed_from_fibers (hi : Measurable i) (hc : Measurable c) (hd : Measurable d)
    (ind : ρ.map (fun ω => (i ω,c ω,d ω)) = ν.prod (κ.prod τ))
    {W : Ω → Type} [∀ ω, MeasurableSpace (W ω)] {μ : ∀ ω, Measure (W ω)}
    [∀ ω, IsProbabilityMeasure (μ ω)]
    (fibers : ∀ᵐ ω ∂ρ, Nonempty (Fiber (μ ω) F G K N (i ω) (j ω) (c ω) (d ω))) :
    let P := active ν F.op
    let Q := active κ K.op
    let R := active τ N.op
    P ∘L Q = Q ∘L P ∧ Spans ν (fun a => Q ∘L F.op a) (P ∘L Q) ∧
    (∀ᵐ a ∂ν, Q ∘L F.op a = F.op a ∘L R) ∧
    ∃ S : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 α, (∀ᵐ a ∂κ, (K.op a ∘L (K.op a)†) ∘L P = S) ∧
      (∀ᵐ a ∂κ, ∀ u, P u = u → (((K.op a)†) u = 0 ↔ Q u = 0)) := by
  exact fixed_square hi hc hd ind (fibers.mono fun _ h => h.some.rect)

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareLists
section
/-! # Diagonal comparison for exact-line lists

In a square satisfying the local column laws and the projection identity,
one may compare a row list to an independent list at the same cell.
Use the spanning assertion for the singleton groupings on the original
square. The proof produces the diagonal comparison needed by the
un-grouping argument, without a measurable choice of bases or squares.
-/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open scoped InnerProduct

noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω B Q U Y J : Type} [Fintype J] [MeasurableSpace B] [MeasurableSpace Q]
  [MeasurableSpace U] [MeasurableSpace Y]
  {R O : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace Q]
  [Nonempty Q]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure B} [IsProbabilityMeasure ρ]
  {π : Kernel B Q} [IsMarkovKernel π] {η : Kernel U Y} [IsMarkovKernel η]
  {ν : Measure U} [IsProbabilityMeasure ν] {e : Q → U} {r : Y → U}
  {y : Ω → J → Y} {v : Ω → B × (J → Q)} {p : Ω → Q}

/-- From (9), (10), the marginal data and the fixed-square grouped span,
derive the full local list conclusion on the diagonal. The Hilbert space
may vary with the shared parameter. -/
theorem lists_from_square (hR : R ≤ m) (hO : O ≤ m)
    (hy : Measurable[R] y) (hv : Measurable[O] v)
    (stable : Stable μ R O (MeasurableSpace.comap y inferInstance))
    (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ z ∂η u, r z = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v)
    (j : J) (hp : Measurable[R] p)
    (ep : ∀ᵐ ω ∂μ, r (y ω j) = e (p ω))
    (eq : ∀ᵐ ω ∂μ, r (y ω j) = e ((v ω).2 j))
    (same : μ.map p = μ.map (fun ω => (v ω).2 j))
    {H : U → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℂ (H u)]
    [∀ u, CompleteSpace (H u)] [∀ u, SecondCountableTopology (H u)]
    (P : ∀ u, Q → H u →L[ℂ] H u) (L : ∀ u, Q → Set (H u))
    (square : ∀ᵐ ω ∂μ, let u := r (y ω j)
                         let q := (v ω).2 j
                         let A := P u (p ω)
                         let C := P u q
                         A† = A ∧ A ∘L A = A ∧
                         (∀ x ∈ L u (p ω), A x = x) ∧
                         GroupedCommon (Set.range fun x => A (C x)) (L u (p ω)) (L u q)) :
    ∀ᵐ u ∂μ.map (fun ω => r (y ω j)), ∀ᵐ a ∂mixed ρ (atCell π e) u,
      ∀ x, P u a x = x ↔ x ∈ lineSpan (L u a) := by
  have law := parameter_identity hR hO hy hv stable he hr readable base cols
  have hq : Measurable (fun ω => (v ω).2 j) :=
    (measurable_pi_apply j).comp (hv.mono hO le_rfl).snd
  have pair := (law.focus j).diagonal hR hp hq he ep eq same square
  filter_upwards [pair] with u hu
  let κ := mixed ρ (atCell π e) u
  have common : ∀ᵐ a ∂κ, ∀ᵐ b ∂κ,
      (P u a)† = P u a ∧ P u a ∘L P u a = P u a ∧
      (∀ x ∈ L u a, P u a x = x) ∧
      GroupedCommon (Set.range fun x => P u a (P u b x)) (L u a) (L u b) := by
    filter_upwards [hu] with a ha
    filter_upwards [ha] with b hb
    obtain ⟨ω,es,pa,qb,hw⟩ := hb
    dsimp only [Function.comp_apply] at es hw
    rw [← es,← pa,← qb]
    exact hw
  apply grouped_full_lists (P u) (L u)
  · filter_upwards [common] with a ha
    obtain ⟨b,hb⟩ := ha.exists
    exact ⟨hb.1,hb.2.1⟩
  · filter_upwards [common] with a ha
    obtain ⟨b,hb⟩ := ha.exists
    exact hb.2.2.1
  · filter_upwards [common] with a ha
    filter_upwards [ha] with b hb
    exact hb.2.2.2

end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.AdvanceSquareRoll
section
/-! # A realized saturated roll and its diagonal lists

The original diagram supplies the conditional product property, the
realized roll supplies the saturation identity. The two projections can
be realized on the same probability space without identifying the
conditioning fields. The local conditional kernel is constructed from
the marginal parameter law inside the proof of the square identity.
-/
open MeasureTheory ProbabilityTheory Filter Set ContinuousLinearMap
open Dynamics.JointRotation.Plane
open Dynamics.JointRotation.Plane.Shared
open scoped InnerProduct

noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Scheme

variable {S : Scheme} {A B : S.Model}
  {Ω L U Y Q : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace U]
  {ρ : Measure L} [IsProbabilityMeasure ρ]
  {π : Kernel L Q} [IsMarkovKernel π] {η : Kernel U Y} [IsMarkovKernel η]
  {e : Q → U} {d : ℕ} {y : Ω → Fin d → Y} {v : Ω → L × (Fin d → Q)}

/-- A diagram box realized on the probability space of the square supplies
the entire column hypothesis of the parameter identity. Only the single
column laws and measurability of observations in each plane are required. -/
theorem box_columns (C : S.Model) (l : ℕ) (j : Fin d → ℕ) (g : ∀ a, S.edge l (j a))
    (box : S.boxes l d j g) {w : Ω → (C.L l).X} (hw : MeasurePreserving w μ (C.L l).μ)
    (tag : (C.L l).H.comap w = MeasurableSpace.comap (fun ω => (v ω).1) inferInstance)
    (each : ∀ a, ((C.L (j a)).H.comap (C.face (g a))).comap w =
      MeasurableSpace.comap (fun ω => (v ω).1) inferInstance)
    (hx : ∀ a, Measurable[((C.L (j a)).m.comap (C.face (g a))).comap w]
      (fun ω => ((v ω).2 a,y ω a)))
    (hb : MeasurePreserving (fun ω => (v ω).1) μ ρ)
    (he : Measurable e) (law : Single μ ρ π η he y v) :
    Columns μ ρ π η e y v := by
  have prod := ProductLaw.pull (B := C.L l) hw (C.L l).sub
    (fun a => (C.preserve (g a)).measurable.comap_le)
    (fun a => (MeasurableSpace.comap_mono (C.L (j a)).sub).trans
      (C.preserve (g a)).measurable.comap_le)
    (C.product l d j g box)
  simp_rw [tag,each] at prod
  exact law.columns he hb
    (fun a => (MeasurableSpace.comap_mono (C.preserve (g a)).measurable.comap_le).trans
      hw.measurable.comap_le) hx prod

variable [StandardBorelSpace Ω] [StandardBorelSpace U] [StandardBorelSpace Q]
  [Nonempty Q] {ν : Measure U} [IsProbabilityMeasure ν] {r : Y → U}
  {p : Ω → Q}

/-- Start with the saturation statement, an admissible roll and one original
box. At a diagonal cell, the grouped spans on a conull set of squares give
the full active spaces for almost every individual list. -/
theorem lists_after_roll (sat : S.family.Saturated A) (f : Arrow A B) (i : ℕ)
    {z : Ω → (B.L i).X} (hz : MeasurePreserving z μ (B.L i).μ)
    (shared : (A.L i).H.comap ((f.proj i).map ∘ z) = MeasurableSpace.comap y inferInstance)
    (hv : Measurable[(B.L i).H.comap z] v)
    (l : ℕ) (j : Fin d → ℕ) (g : ∀ a, S.edge l (j a))
    (box : S.boxes l d j g) {w : Ω → (A.L l).X} (hw : MeasurePreserving w μ (A.L l).μ)
    (tag : (A.L l).H.comap w = MeasurableSpace.comap (fun ω => (v ω).1) inferInstance)
    (each : ∀ a, ((A.L (j a)).H.comap (A.face (g a))).comap w =
      MeasurableSpace.comap (fun ω => (v ω).1) inferInstance)
    (hx : ∀ a, Measurable[((A.L (j a)).m.comap (A.face (g a))).comap w]
      (fun ω => ((v ω).2 a,y ω a)))
    (hb : MeasurePreserving (fun ω => (v ω).1) μ ρ)
    (he : Measurable e) (law : Single μ ρ π η he y v)
    (hr : Measurable r) (readable : ∀ᵐ u ∂ν, ∀ᵐ w ∂η u, r w = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν)
    (a : Fin d) (hp : Measurable[(A.L i).m.comap ((f.proj i).map ∘ z)] p)
    (ep : ∀ᵐ ω ∂μ, r (y ω a) = e (p ω))
    (eq : ∀ᵐ ω ∂μ, r (y ω a) = e ((v ω).2 a))
    (same : μ.map p = μ.map (fun ω => (v ω).2 a))
    {H : U → Type} [∀ u, NormedAddCommGroup (H u)] [∀ u, InnerProductSpace ℂ (H u)]
    [∀ u, CompleteSpace (H u)] [∀ u, SecondCountableTopology (H u)]
    (P : ∀ u, Q → H u →L[ℂ] H u) (D : ∀ u, Q → Set (H u))
    (grouped : ∀ᵐ ω ∂μ, let u := r (y ω a)
                          let q := (v ω).2 a
                          let T := P u (p ω)
                          let C := P u q
                          T† = T ∧ T ∘L T = T ∧
                          (∀ x ∈ D u (p ω), T x = x) ∧
                          GroupedCommon (Set.range fun x => T (C x)) (D u (p ω)) (D u q)) :
    ∀ᵐ u ∂μ.map (fun ω => r (y ω a)), ∀ᵐ q ∂mixed ρ (atCell π e) u,
      ∀ x, P u q x = x ↔ x ∈ lineSpan (D u q) := by
  have hs := stable sat f i hz
  rw [shared] at hs
  have hy : Measurable[(A.L i).m.comap ((f.proj i).map ∘ z)] y :=
    Measurable.of_comap_le (shared.symm.le.trans (MeasurableSpace.comap_mono (A.L i).sub))
  have cols := box_columns A l j g box hw tag each hx hb he law
  exact lists_from_square ((f.proj i).preserve.comp hz).measurable.comap_le
    ((MeasurableSpace.comap_mono (B.L i).sub).trans hz.measurable.comap_le)
    hy hv hs he hr readable base cols a hp ep eq same P D grouped

end Dynamics.JointRotation.Join.Saturation.Inverse.Scheme
end
end
