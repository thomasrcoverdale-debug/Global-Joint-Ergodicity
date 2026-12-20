import Dynamics.SixthUngroupLaw
import Dynamics.AdvanceAdditional

/-! # Ungrouping on the true marginal L² space

Two intersecting tuples on any joint law suffice. Complements can
have different arities and different marginal measures. Only the
marked value needs to agree, up to a null set. -/
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1100000

variable {I J K Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace K] [MeasurableSpace Ω]
  {ρ : Measure (I → K)} {σ : Measure (J → K)} {η : I → Measure K} {θ : J → Measure K}
  {ν : Measure Ω} {τ : Measure K} {p : Ω → I → K} {q : Ω → J → K}
  {z : Ω → K} {i : I} {j : J}

theorem exactLines_to_slotExact
    (hp : MeasurePreserving p ν ρ) (hz : ∀ᵐ ω ∂ν, z ω = p ω i) :
    exactLines ν z (others i ∘ p) (cellValue (μ := τ)) ⊆ slotExact ρ τ i := by
  rintro v ⟨mv,uv,a,c,ma,ua,hc,e⟩
  refine ⟨cellValue v,(cellValue_ae v).symm,mv,uv,a,c,ma,ua,hc,?_⟩
  have ml : Measurable (fun y : I → K => cellValue v (y i)) := mv.comp (measurable_pi_apply _)
  have mr : Measurable (fun y : I → K => c * ∏ l : Others i, a l (y l.val)) :=
    measurable_const.mul (univ.measurable_prod fun l _ => (ma l).comp (measurable_pi_apply _))
  rw [← hp.map_eq]
  apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun ml mr)).mpr
  filter_upwards [e,hz] with ω hω eω
  rw [← eω]
  exact hω

/- A vector with one unimodular factor and a residual factor
already belongs to the active range, without proving exactness of
its residual factor. -/
omit [Fintype I] in
theorem splitLines_active (hp : MeasurePreserving p ν ρ)
    (hz : ∀ᵐ ω ∂ν, z ω = p ω i)
    (hm : MeasurePreserving (fun y => y i) ρ τ)
    {l : Others i} {v : Lp ℂ 2 τ}
    (hv : v ∈ splitLines ν z (others i ∘ p) cellValue l) :
    slotActive ρ τ i v = v := by
  obtain ⟨mv,_,a,b,ma,_,mb,_,_,e⟩ := hv
  let f : (I → K) → ℂ := fun y => a (y l.val) * b (others i y)
  have ml : Measurable (fun y : I → K => cellValue v (y i)) := mv.comp (measurable_pi_apply _)
  have mr : Measurable f := (ma.comp (measurable_pi_apply _)).mul (mb.comp (others_meas _))
  have ef : ∀ᵐ y ∂ρ, cellValue v (y i) = f y := by
    rw [← hp.map_eq]
    apply (ae_map_iff hp.aemeasurable (measurableSet_eq_fun ml mr)).mpr
    filter_upwards [e,hz] with ω hω eω
    rw [← eω]
    exact hω
  have inv : ((pull hm)†) (pull hm v) = v := by
    apply ext_inner_right ℂ
    intro w
    rw [adjoint_inner_left]
    exact (Lp.compMeasurePreservingₗᵢ ℂ _ hm).inner_map_map v w
  have reg := slotActive_regression hm (pull hm v)
    ⟨f,(Lp.coeFn_compMeasurePreserving v hm).trans
      ((hm.quasiMeasurePreserving.ae_eq_comp (cellValue_ae v).symm).trans ef), by
        intro x y hxy
        have e' : others i x = others i y := funext fun k => hxy k.val k.property
        simp only [f,e',hxy l.val l.property]⟩
  rwa [inv] at reg

omit [Fintype I] [Fintype J] in
theorem splits_in_common_range
    (hp : MeasurePreserving p ν ρ) (hq : MeasurePreserving q ν σ)
    (hzp : ∀ᵐ ω ∂ν, z ω = p ω i) (hzq : ∀ᵐ ω ∂ν, z ω = q ω j)
    (hm : MeasurePreserving (fun y => y i) ρ τ) (hn : MeasurePreserving (fun y => y j) σ τ)
    {l : Others i} {t : Others j} {v : Lp ℂ 2 τ}
    (hv : v ∈ splitLines ν z (others i ∘ p) cellValue l)
    (hw : v ∈ splitLines ν z (others j ∘ q) cellValue t) :
    v ∈ Set.range (fun x => slotActive ρ τ i (slotActive σ τ j x)) := by
  refine ⟨v,?_⟩
  change slotActive ρ τ i (slotActive σ τ j v) = v
  rw [splitLines_active hq hzq hn hw,splitLines_active hp hzp hm hv]

variable [IsProbabilityMeasure ν] [∀ i, IsProbabilityMeasure (η i)]
    [∀ j, IsProbabilityMeasure (θ j)] [IsProbabilityMeasure τ]

/-- Supply the proper laws and simultaneous singleton split spans
on a common realization. All grouped witnesses are constructed,
including the complemented test laws and the transfer of full
products back to the marginal laws. -/
theorem grouped_on_tuples (ki : 3 ≤ Fintype.card I) (kj : 3 ≤ Fintype.card J)
    (hp : MeasurePreserving p ν ρ) (hq : MeasurePreserving q ν σ)
    (hz : MeasurePreserving z ν τ)
    (hzp : ∀ᵐ ω ∂ν, z ω = p ω i) (hzq : ∀ᵐ ω ∂ν, z ω = q ω j)
    (pr : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (ps : ∀ t : Finset J, t ≠ univ →
      σ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => θ i.val))
    {D : Set (Lp ℂ 2 τ)}
    (sp : ∀ l : Others i, ∀ t : Others j, ∀ v ∈ D, v ∈ lineSpan
      (D ∩ splitLines ν z (others i ∘ p) cellValue l ∩
        splitLines ν z (others j ∘ q) cellValue t)) :
    GroupedCommon D (slotExact ρ τ i) (slotExact σ τ j) := by
  letI := nontrivial_others ki i
  letI := nontrivial_others kj j
  exact ⟨Others i,Others j,Ω,K,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,fun _ => K,fun _ => K,fun _ => inferInstance,fun _ => inferInstance,
    fun a => η a.val, fun b => θ b.val,ν, fun _ => inferInstance,fun _ => inferInstance,inferInstance,
    z,others i ∘ p,others j ∘ q,cellValue,hz.measurable,others_product pr hp i,others_product ps hq j,
    others_marginals pr hp i hzp,others_marginals ps hq j hzq,
    fun u _ v _ => (lp_cell_model hz).pair u v,sp,exactLines_to_slotExact hp hzp,
    exactLines_to_slotExact hq hzq⟩

/-- In the common active range no additional membership test is
required on a simultaneous pair of split lines. -/
theorem grouped_active_on_tuples (ki : 3 ≤ Fintype.card I) (kj : 3 ≤ Fintype.card J)
    (hp : MeasurePreserving p ν ρ) (hq : MeasurePreserving q ν σ)
    (hz : MeasurePreserving z ν τ)
    (hzp : ∀ᵐ ω ∂ν, z ω = p ω i) (hzq : ∀ᵐ ω ∂ν, z ω = q ω j)
    (hm : MeasurePreserving (fun y => y i) ρ τ) (hn : MeasurePreserving (fun y => y j) σ τ)
    (pr : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (ps : ∀ t : Finset J, t ≠ univ →
      σ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => θ i.val))
    (sp : ∀ l : Others i, ∀ t : Others j, ∀ v,
      slotActive ρ τ i (slotActive σ τ j v) ∈ lineSpan
        (splitLines ν z (others i ∘ p) cellValue l ∩
          splitLines ν z (others j ∘ q) cellValue t)) :
    GroupedCommon (Set.range fun v => slotActive ρ τ i (slotActive σ τ j v))
      (slotExact ρ τ i) (slotExact σ τ j) := by
  apply grouped_on_tuples ki kj hp hq hz hzp hzq pr ps
  rintro l t _ ⟨v,rfl⟩
  refine Submodule.orthogonal_orthogonal_monotone
    (Submodule.span_mono ?_) (sp l t v)
  rintro u ⟨hu,hu'⟩
  exact ⟨⟨splits_in_common_range hp hq hzp hzq hm hn hu hu',hu⟩,hu'⟩

end Dynamics.JointRotation.Join
