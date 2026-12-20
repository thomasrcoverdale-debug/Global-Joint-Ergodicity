import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Dynamics.PlaneRect
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

-- Source module Dynamics.AdvanceSquare
section
/-!
# The parameter identity on a square

The enlarged outside field contains the shared column label, and does not need
to contain the row label. This module uses the projection identity on row
events to lift a conditional distribution given shared states to one given
the whole row. All equalities of conditional laws are stated on testing events.
-/
open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped ENNReal

noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

section Lift

variable {Ω : Type} {S O R : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private theorem ce_event {a t : Set Ω} (ha : MeasurableSet a) (hs : S ≤ m)
    (ht : MeasurableSet[S] t) :
    (∫⁻ ω in t, ENNReal.ofReal (μ[a.indicator (fun _ => (1 : ℝ)) | S] ω) ∂μ) = μ (a ∩ t) := by
  have hn : 0 ≤ᵐ[μ] a.indicator (fun _ => (1 : ℝ)) :=
    ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
    (ae_restrict_of_ae (condExp_nonneg hn)),
    setIntegral_condExp hs ((integrable_const (1 : ℝ)).indicator ha) ht,
    integral_indicator ha, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply ha, ENNReal.ofReal_toReal (measure_ne_top μ _)]

omit [IsProbabilityMeasure μ] in
private theorem subfield_exchange {h f : Ω → ℝ≥0∞}
    (hs : S ≤ m) (hf : Measurable[S] f) (hh : Measurable h)
    {a : Set Ω} (eq : ∀ t, MeasurableSet[S] t → μ (t ∩ a) = ∫⁻ ω in t, h ω ∂μ) :
    (∫⁻ ω in a, f ω ∂μ) = ∫⁻ ω, (h * f) ω ∂μ := by
  have et : (μ.restrict a).trim hs = (μ.withDensity h).trim hs := by
    refine @Measure.ext Ω S _ _ fun t ht => ?_
    rw [trim_measurableSet_eq hs ht, trim_measurableSet_eq hs ht,
      Measure.restrict_apply (hs _ ht), withDensity_apply _ (hs _ ht), eq _ ht]
  rw [← lintegral_trim hs hf, et, lintegral_trim hs hf,
    lintegral_withDensity_eq_lintegral_mul μ hh (hf.mono hs le_rfl)]

/-- Projection identity (10) for row tests. It is enough to use indicators. -/
def Stable (μ : Measure Ω) (R O S : MeasurableSpace Ω) : Prop :=
  ∀ a, MeasurableSet[R] a →
    μ[a.indicator (fun _ => (1 : ℝ)) | O] =ᵐ[μ] μ[a.indicator (fun _ => (1 : ℝ)) | S]

/-- An outside event with known conditional probability given the shared
states has exactly that conditional probability given the full row. -/
theorem lift_event (hr : R ≤ m) (ho : O ≤ m) (hs : S ≤ m)
    (stable : Stable μ R O S) {a t : Set Ω} (ha : MeasurableSet[R] a)
    (ht : MeasurableSet[O] t) {f : Ω → ℝ≥0∞} (hf : Measurable[S] f)
    (tested : ∀ d, MeasurableSet[S] d → μ (d ∩ t) = ∫⁻ ω in d, f ω ∂μ) :
    μ (a ∩ t) = ∫⁻ ω in a, f ω ∂μ := by
  let g := fun ω => ENNReal.ofReal (μ[a.indicator (fun _ => (1 : ℝ)) | S] ω)
  have hg : Measurable[S] g := stronglyMeasurable_condExp.measurable.ennreal_ofReal
  have eg : ∀ d, MeasurableSet[S] d → μ (d ∩ a) = ∫⁻ ω in d, g ω ∂μ := by
    intro d hd
    rw [inter_comm]
    exact (ce_event (hr _ ha) hs hd).symm
  have eq : μ (a ∩ t) = ∫⁻ ω in t, g ω ∂μ := by
    rw [← ce_event (hr _ ha) ho ht]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (stable a ha)] with ω h
    exact congrArg ENNReal.ofReal h
  rw [eq, subfield_exchange hs hg (hf.mono hs le_rfl) tested,
    subfield_exchange hs hf (hg.mono hs le_rfl) eg, mul_comm]

end Lift

section Product

variable {J Y : Type} [Fintype J] [MeasurableSpace Y]

/-- Equality of measures on a finite power from the tests on boxes. -/
theorem ext_box {μ ν : Measure (J → Y)} [IsFiniteMeasure μ]
    (h : ∀ d : J → Set Y, (∀ i, MeasurableSet (d i)) → μ (univ.pi d) = ν (univ.pi d)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) generateFrom_pi.symm
    isPiSystem_pi (by ext x; exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩) ?_ (fun _ => measure_ne_top _ _) ?_
  · intro n
    exact ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact h d (fun i => hd i (mem_univ i))

private theorem eval_pi (ν : Measure Y) [IsProbabilityMeasure ν] (i : J) :
    (Measure.pi (fun _ : J => ν)).map (fun y => y i) = ν := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi (fun _ : J => ν) (Function.eval i ⁻¹' s) = _
  rw [← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

/-- Tonelli on finite independent products, with restrictions in each factor. -/
theorem box_integral (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : J → Y → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (d : J → Set Y) (hd : ∀ i, MeasurableSet (d i)) :
    (∫⁻ y in univ.pi d, ∏ i, f i (y i) ∂Measure.pi (fun _ : J => ν)) =
      ∏ i, ∫⁻ y in d i, f i y ∂ν := by
  classical
  let η := Measure.pi (fun _ : J => ν)
  let g (i : J) := (d i).indicator (f i)
  have hg (i : J) : Measurable (g i) := (hf i).indicator (hd i)
  have ind : iIndepFun (fun (i : J) (y : J → Y) => y i) η := by
    refine (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_pi_apply i).aemeasurable)).mpr ?_
    have m (i : J) : η.map (fun y => y i) = ν := eval_pi ν i
    simp_rw [m]
    exact Measure.map_id
  rw [← lintegral_indicator (MeasurableSet.univ_pi hd)]
  have e (y : J → Y) :
      (univ.pi d).indicator (fun x => ∏ i, f i (x i)) y = ∏ i, g i (y i) := by
    by_cases h : y ∈ univ.pi d
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm
    · rw [indicator_of_not_mem h]
      have hn : ∃ i, y i ∉ d i := by
        by_contra! h'
        exact h fun i _ => h' i
      obtain ⟨i,hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_not_mem hi _)).symm
  simp_rw [e]
  have he := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
    (ind.comp g hg) (fun i => (hg i).comp (measurable_pi_apply i))
  refine he.trans (Finset.prod_congr rfl ?_)
  intro i _
  change (∫⁻ y, g i (y i) ∂η) = _
  rw [← lintegral_map (hg i) (measurable_pi_apply i)]
  dsimp [η,g]
  rw [eval_pi ν i, lintegral_indicator (hd i)]

end Product

section Column

variable {B Q Y U : Type} [MeasurableSpace B] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace.CountableOrCountablyGenerated B U]
  [Nonempty Q] [StandardBorelSpace Q]

/-- The law of a column parameter given its shared coordinate, with the
column label retained as a variable of the kernel. -/
def atCell (π : Kernel B Q) [IsMarkovKernel π] (e : Q → U) : Kernel (B × U) Q :=
  (π.map (fun q => (e q,q))).condKernel

instance (π : Kernel B Q) [IsMarkovKernel π] (e : Q → U) :
    IsMarkovKernel (atCell π e) := by unfold atCell; infer_instance

/-- Disintegrate a single column. The state law is sampled from the cell
coordinate of the column parameter. The coordinate is readable from the state. -/
theorem column (π : Kernel B Q) [IsMarkovKernel π]
    (η : Kernel U Y) [IsMarkovKernel η] (ν : Measure U)
    {e : Q → U} {r : Y → U} (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ y ∂η u, r y = u)
    {b : B} (base : (π b).map e = ν)
    {t : Set Q} {d : Set Y} (ht : MeasurableSet t) (hd : MeasurableSet d) :
    (∫⁻ q in t, η (e q) d ∂π b) = ∫⁻ y in d, atCell π e (b,r y) t ∂η ∘ₘ ν := by
  let M := π.map (fun q => (e q,q))
  let k := atCell π e
  have decomp : M.fst ⊗ₖ k = M := Kernel.disintegrate M M.condKernel
  have marginal : M.fst b = ν := by
    unfold M
    rw [Kernel.fst_map_prod π (show Measurable (fun q : Q => q) from measurable_id), Kernel.map_apply π he, base]
  let f := fun p : U × Q => (Prod.snd ⁻¹' t : Set (U × Q)).indicator
    (fun z => η z.1 d) p
  have hf : Measurable f :=
    ((η.measurable_coe hd).comp measurable_fst).indicator (measurable_snd ht)
  have first : (∫⁻ q in t, η (e q) d ∂π b) = ∫⁻ p, f p ∂M b := by
    unfold M
    rw [Kernel.lintegral_map _ (he.prodMk (show Measurable (fun q : Q => q) from measurable_id)) _ hf, ← lintegral_indicator ht]
    apply lintegral_congr
    intro q
    by_cases h : q ∈ t <;> simp [f,h]
  let g := fun y : Y => k (b,r y) t
  have hg : Measurable g := (k.measurable_coe ht).comp (measurable_const.prodMk hr)
  rw [first, ← decomp, Kernel.lintegral_compProd _ _ _ hf, marginal]
  change _ = ∫⁻ y in d, g y ∂η ∘ₘ ν
  rw [← lintegral_indicator hd, Measure.lintegral_bind η.aemeasurable
    (hg.indicator hd).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [readable] with u hu
  have eq : (fun q => f (u,q)) = t.indicator (fun _ => η u d) := by
    funext q
    by_cases h : q ∈ t <;> simp [f,h]
  rw [eq, lintegral_indicator_const ht]
  trans ∫⁻ y, d.indicator (fun _ => k (b,u) t) y ∂η u
  · rw [lintegral_indicator_const hd, mul_comm]
  · apply lintegral_congr_ae
    filter_upwards [hu] with y hy
    by_cases h : y ∈ d <;> simp [g,h,hy]

end Column

section Draw

variable {J B Q U : Type} [Fintype J] [MeasurableSpace B]
  [MeasurableSpace Q] [MeasurableSpace U]

/-- Draw over all the cells with a fixed value of the common label. -/
def drawAt (k : Kernel (B × U) Q) [IsMarkovKernel k] :
    Kernel ((J → U) × B) (J → Q) where
  toFun z := Measure.pi (fun i : J => k (z.2,z.1 i))
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨t,ht,rfl⟩
    simp_rw [Measure.pi_pi]
    apply Finset.measurable_prod
    intro i _
    exact (k.measurable_coe (ht i (mem_univ i))).comp (measurable_snd.prodMk
      ((measurable_pi_apply i).comp measurable_fst))

instance (k : Kernel (B × U) Q) [IsMarkovKernel k] :
    IsMarkovKernel (drawAt (J := J) k) where
  isProbabilityMeasure z := by
    change IsProbabilityMeasure (Measure.pi (fun i : J => k (z.2,z.1 i)))
    infer_instance

/-- One label draw for all the columns, as in (11). -/
def draw (ρ : Measure B) [IsProbabilityMeasure ρ]
    (k : Kernel (B × U) Q) [IsMarkovKernel k] : Kernel (J → U) (B × (J → Q)) :=
  Kernel.const (J → U) ρ ⊗ₖ drawAt k

instance (ρ : Measure B) [IsProbabilityMeasure ρ]
    (k : Kernel (B × U) Q) [IsMarkovKernel k] : IsMarkovKernel (draw (J := J) ρ k) := by
  unfold draw
  infer_instance

theorem draw_box (ρ : Measure B) [IsProbabilityMeasure ρ]
    (k : Kernel (B × U) Q) [IsMarkovKernel k] (u : J → U)
    {c : Set B} (hc : MeasurableSet c) {t : J → Set Q} (ht : ∀ i, MeasurableSet (t i)) :
    draw ρ k u (c ×ˢ univ.pi t) = ∫⁻ b in c, ∏ i, k (b,u i) (t i) ∂ρ := by
  rw [draw, Kernel.compProd_apply_prod hc (MeasurableSet.univ_pi ht), Kernel.const_apply]
  apply lintegral_congr
  intro b
  exact Measure.pi_pi (fun i => k (b,u i)) t

end Draw


section Identity

variable {Ω B Q U Y J : Type} [Fintype J] [MeasurableSpace B] [MeasurableSpace Q]
  [MeasurableSpace U] [MeasurableSpace Y]
  {R O : MeasurableSpace Ω} [m : MeasurableSpace Ω]

private theorem ext_tagged {μ ν : Measure (B × (J → Q))} [IsFiniteMeasure μ]
    (h : ∀ c : Set B, MeasurableSet c → ∀ t : J → Set Q, (∀ i, MeasurableSet (t i)) →
      μ (c ×ˢ univ.pi t) = ν (c ×ˢ univ.pi t)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ)
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi (fun _ => isCountablySpanning_measurableSet))).symm
    (isPiSystem_measurableSet.prod isPiSystem_pi) ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0,mem_univ _⟩⟩
  · intro n
    exact ⟨univ, MeasurableSet.univ, univ,
      ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩, by simp⟩
  · rintro _ ⟨c,hc,_,⟨t,ht,rfl⟩,rfl⟩
    exact h c hc t (fun i => ht i (mem_univ i))

/-- The two column laws in (9), tested on boxes. A single label is drawn
and the selected proper family of columns is independent at that label.
In each column, the law of the shared state given the parameter is the
local law at the indicated coordinate. The full row does not occur here. -/
def Columns (μ : Measure Ω) (ρ : Measure B) (π : Kernel B Q) (η : Kernel U Y)
    (e : Q → U) (y : Ω → J → Y) (v : Ω → B × (J → Q)) : Prop :=
  ∀ c : Set B, MeasurableSet c → ∀ t : J → Set Q, (∀ i, MeasurableSet (t i)) →
    ∀ d : J → Set Y, (∀ i, MeasurableSet (d i)) →
    μ (y ⁻¹' univ.pi d ∩ v ⁻¹' (c ×ˢ univ.pi t)) =
      ∫⁻ b in c, ∏ i, ∫⁻ q in t i, η (e q) (d i) ∂π b ∂ρ

variable [MeasurableSpace.CountableOrCountablyGenerated B U]
  [Nonempty Q] [StandardBorelSpace Q]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure B} [IsProbabilityMeasure ρ]
  {π : Kernel B Q} [IsMarkovKernel π] {η : Kernel U Y} [IsMarkovKernel η]
  {ν : Measure U} [IsProbabilityMeasure ν] {e : Q → U} {r : Y → U}
  {y : Ω → J → Y} {v : Ω → B × (J → Q)}

omit [IsProbabilityMeasure μ] in
private theorem law_on_boxes (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ z ∂η u, r z = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v)
    {c : Set B} (hc : MeasurableSet c)
    {t : J → Set Q} (ht : ∀ i, MeasurableSet (t i))
    {d : J → Set Y} (hd : ∀ i, MeasurableSet (d i)) :
    μ (y ⁻¹' univ.pi d ∩ v ⁻¹' (c ×ˢ univ.pi t)) =
      ∫⁻ z in univ.pi d, draw ρ (atCell π e) (r ∘ z) (c ×ˢ univ.pi t)
        ∂Measure.pi (fun _ : J => η ∘ₘ ν) := by
  let k := atCell π e
  let f := fun (z : J → Y) (b : B) => ∏ i, k (b,r (z i)) (t i)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    apply Finset.measurable_prod
    intro i _
    exact (k.measurable_coe (ht i)).comp
      (measurable_snd.prodMk (hr.comp ((measurable_pi_apply i).comp measurable_fst)))
  rw [cols c hc t ht d hd]
  simp_rw [draw_box ρ _ _ hc ht]
  change _ = ∫⁻ z in univ.pi d, ∫⁻ b in c, f z b ∂ρ ∂Measure.pi (fun _ : J => η ∘ₘ ν)
  rw [lintegral_lintegral_swap hf.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae base] with b hb
  let g := fun (i : J) z => k (b,r z) (t i)
  have hg (i : J) : Measurable (g i) :=
    (k.measurable_coe (ht i)).comp (measurable_const.prodMk hr)
  refine Eq.trans ?_ (box_integral (η ∘ₘ ν) g hg d hd).symm
  apply Finset.prod_congr rfl
  intro i _
  exact column π η ν he hr readable hb (ht i) (hd i)


private theorem state_joint (hy : Measurable y) (hv : Measurable v)
    (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ z ∂η u, r z = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v)
    {d : Set (J → Y)} (hd : MeasurableSet d) {t : Set (B × (J → Q))}
    (ht : MeasurableSet t) :
    μ (y ⁻¹' d ∩ v ⁻¹' t) =
      ∫⁻ z in d, draw ρ (atCell π e) (r ∘ z) t
        ∂Measure.pi (fun _ : J => η ∘ₘ ν) := by
  let H := Measure.pi (fun _ : J => η ∘ₘ ν)
  let K := fun z : J → Y => draw ρ (atCell π e) (r ∘ z)
  have hK : Measurable K := (draw ρ (atCell π e)).measurable.comp
    (measurable_pi_lambda _ fun i => hr.comp (measurable_pi_apply i))
  have law : (μ.restrict (y ⁻¹' d)).map v = (H.restrict d).bind K := by
    apply ext_tagged
    intro c hc T hT
    let A := c ×ˢ univ.pi T
    have hA : MeasurableSet A := hc.prod (MeasurableSet.univ_pi hT)
    let f := fun z => K z A
    have hf : Measurable f := (Measure.measurable_coe hA).comp hK
    have shadow : (μ.restrict (v ⁻¹' A)).map y = H.withDensity f := by
      apply ext_box
      intro D hD
      rw [Measure.map_apply hy (MeasurableSet.univ_pi hD),
        Measure.restrict_apply (hy (MeasurableSet.univ_pi hD)),
        withDensity_apply _ (MeasurableSet.univ_pi hD)]
      exact law_on_boxes he hr readable base cols hc hT hD
    rw [Measure.map_apply hv hA, Measure.restrict_apply (hv hA), inter_comm,
      ← Measure.restrict_apply (hy hd), ← Measure.map_apply hy hd,
      shadow, withDensity_apply _ hd, Measure.bind_apply hA hK.aemeasurable]
  have et := congrArg (fun p : Measure (B × (J → Q)) => p t) law
  dsimp only at et
  rw [Measure.map_apply hv ht, Measure.restrict_apply (hv ht), inter_comm,
    Measure.bind_apply ht hK.aemeasurable] at et
  exact et

/-- The shared states have product law, before any projection identity
is used. In particular the marginal is fixed without averaging the
individual column kernels separately. -/
theorem shared_marginal (hy : Measurable y) (hv : Measurable v)
    (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ z ∂η u, r z = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v) :
    μ.map y = Measure.pi (fun _ : J => η ∘ₘ ν) := by
  ext d hd
  rw [Measure.map_apply hy hd]
  simpa using state_joint hy hv he hr readable base cols hd MeasurableSet.univ

/-- K is a conditional distribution of v given R, evaluated at p.
We test against all events of R and all measurable subsets of the target. -/
def Given {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (μ : Measure Ω) (R : MeasurableSpace Ω) (v : Ω → X) (p : Ω → W) (K : Kernel W X) : Prop :=
  Measurable[R] p ∧ ∀ a, MeasurableSet[R] a → ∀ t, MeasurableSet t →
    μ (a ∩ v ⁻¹' t) = ∫⁻ ω in a, K (p ω) t ∂μ

/-- Equation (11) of §5 for an arbitrary finite family of outside columns.
R is the field of the row including its global label, O the enlarged
outside field. v contains the column label and all the selected column
parameters. The shared outside states are y, read by the map r. -/
theorem parameter_identity (hR : R ≤ m) (hO : O ≤ m)
    (hy : Measurable[R] y) (hv : Measurable[O] v)
    (stable : Stable μ R O (MeasurableSpace.comap y inferInstance))
    (he : Measurable e) (hr : Measurable r)
    (readable : ∀ᵐ u ∂ν, ∀ᵐ z ∂η u, r z = u)
    (base : ∀ᵐ b ∂ρ, (π b).map e = ν) (cols : Columns μ ρ π η e y v) :
    Given μ R v (fun ω => r ∘ y ω) (draw ρ (atCell π e)) := by
  have ym := hy.mono hR le_rfl
  have vm := hv.mono hO le_rfl
  have read : Measurable (fun z : J → Y => r ∘ z) :=
    measurable_pi_lambda _ fun i => hr.comp (measurable_pi_apply i)
  refine ⟨read.comp hy, ?_⟩
  intro a ha t ht
  have test := ((draw (J := J) ρ (atCell π e)).measurable_coe ht).comp read
  have ys : Measurable[MeasurableSpace.comap y inferInstance] y :=
    Measurable.of_comap_le le_rfl
  apply lift_event hR hO ym.comap_le stable ha (hv ht) (test.comp ys)
  intro D hD
  obtain ⟨d,hd,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hD
  have hh := state_joint ym vm he hr readable base cols hd ht
  rw [← shared_marginal ym vm he hr readable base cols] at hh
  exact hh.trans (setLIntegral_map hd test ym)

end Identity
end Dynamics.JointRotation.Plane.Shared
end
end

-- Source module Dynamics.PlaneSpan
section
/-! The essential range of an edge family is the orthogonal complement
of its joint adjoint kernel. This avoids choosing a representative on
a set of measure zero. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Spans {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : X → V →L[ℂ] U) (P : U →L[ℂ] U) : Prop where
  symm : P† = P
  fixes : ∀ᵐ x ∂μ, P ∘L F x = F x
  detect : ∀ u, (∀ᵐ x ∂μ, ((F x)†) u = 0) → P u = 0

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}

theorem Spans.ext (h : Spans μ F P) {T T' : U →L[ℂ] W}
    (he : ∀ᵐ x ∂μ, T ∘L F x = T' ∘L F x) :
    T ∘L P = T' ∘L P := by
  apply adjoint.injective
  rw [adjoint_comp,adjoint_comp,h.symm]
  ext w
  rw [comp_apply,comp_apply,← sub_eq_zero,← map_sub]
  apply h.detect
  filter_upwards [he] with x hx
  have hh := congrArg adjoint hx
  rw [adjoint_comp,adjoint_comp] at hh
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun hh w

theorem Spans.idem (h : Spans μ F P) : P ∘L P = P := by
  have eq : P ∘L P = (ContinuousLinearMap.id ℂ U) ∘L P :=
    h.ext (by simpa only [id_comp] using h.fixes)
  simpa using eq

theorem Spans.intertwine (hK : Spans α K Q) (hN : Spans β N R)
    {T : V →L[ℂ] U}
    (left : ∀ᵐ b ∂β, Q ∘L (T ∘L N b) = T ∘L N b)
    (right : ∀ᵐ a ∂α, R ∘L (T† ∘L K a) = T† ∘L K a) :
    Q ∘L T = T ∘L R := by
  have l : (Q ∘L T) ∘L R = T ∘L R := hN.ext (by simpa only [comp_assoc] using left)
  have r : (R ∘L T†) ∘L Q = T† ∘L Q := hK.ext (by simpa only [comp_assoc] using right)
  have hh := congrArg adjoint r
  simp only [adjoint_comp,adjoint_adjoint,hK.symm,hN.symm] at hh
  rw [← hh,← comp_assoc,l]

theorem Spans.commute (hF : Spans μ F P) (hq : Q† = Q)
    (h : ∀ᵐ x ∂μ, Q ∘L F x = F x ∘L R) : P ∘L Q = Q ∘L P := by
  have left : (P ∘L Q) ∘L P = Q ∘L P := by
    apply hF.ext
    filter_upwards [h,hF.fixes] with x hx hf
    rw [comp_assoc,hx,← comp_assoc,hf]
  have right := congrArg adjoint left
  simp only [adjoint_comp,hF.symm,hq] at right
  rw [← comp_assoc,left] at right
  exact right.symm

/-- The projected edge spans the intersection of the active spaces. -/
theorem Spans.intersection (hF : Spans μ F P) (hq : Q† = Q) (hi : Q ∘L Q = Q)
    (h : ∀ᵐ x ∂μ, Q ∘L F x = F x ∘L R) :
    Spans μ (fun x => Q ∘L F x) (P ∘L Q) := by
  have hc := hF.commute hq h
  refine ⟨by rw [adjoint_comp,hq,hF.symm,hc],?_,?_⟩
  · filter_upwards [hF.fixes] with x hx
    rw [comp_assoc,← comp_assoc Q,hi,← comp_assoc,hc,comp_assoc,hx]
  · intro u hu
    apply hF.detect
    filter_upwards [hu] with x hx
    rw [adjoint_comp,hq] at hx
    exact hx

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneActive
section
/-! Construct the actual projections by taking orthogonal complements
of the common almost-everywhere kernels. Separability gives one conull
set that works simultaneously for all vectors. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}

open TopologicalSpace

omit [CompleteSpace U] [CompleteSpace V] in
def nullFamily (μ : Measure X) (F : X → V →L[ℂ] U) : Submodule ℂ V where
  carrier := {v | ∀ᵐ x ∂μ, F x v = 0}
  zero_mem' := by
    change ∀ᵐ x ∂μ, F x 0 = 0
    exact Eventually.of_forall fun x => map_zero (F x)
  add_mem' := by
    intro a b ha hb
    change ∀ᵐ x ∂μ, F x (a+b) = 0
    filter_upwards [ha,hb] with x hx hy
    rw [map_add,hx,hy,zero_add]
  smul_mem' := by
    intro c a ha
    change ∀ᵐ x ∂μ, F x (c • a) = 0
    filter_upwards [ha] with x hx
    rw [map_smul,hx,smul_zero]

omit [CompleteSpace U] [CompleteSpace V] in
theorem kills_null [SecondCountableTopology V] (μ : Measure X) (F : X → V →L[ℂ] U) :
    ∀ᵐ x ∂μ, ∀ v ∈ nullFamily μ F, F x v = 0 := by
  let S := nullFamily μ F
  haveI : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set V)
  let d := denseSeq S
  have hd (n : ℕ) : ∀ᵐ x ∂μ, F x (d n) = 0 := (d n).property
  filter_upwards [ae_all_iff.mpr hd] with x hx
  intro v hv
  have eq : (fun t : S => F x t) = fun _ => (0:U) := by
    apply (denseRange_denseSeq S).equalizer ((F x).continuous.comp continuous_subtype_val)
      continuous_const
    exact funext hx
  exact congrFun eq ⟨v,hv⟩

def active (μ : Measure X) (F : X → V →L[ℂ] U) : U →L[ℂ] U :=
  let D := (nullFamily μ fun x => (F x)†)ᗮ
  D.subtypeL ∘L D.orthogonalProjection

theorem spans_active [SecondCountableTopology U] (μ : Measure X) (F : X → V →L[ℂ] U) :
    Spans μ F (active μ F) := by
  let D := nullFamily μ fun x => (F x)†
  refine ⟨?_,?_,?_⟩
  · simp only [active,adjoint_comp,Submodule.adjoint_orthogonalProjection,
      Submodule.adjoint_subtypeL]
  · filter_upwards [kills_null μ (fun x => (F x)†)] with x hx
    ext v
    have hm : F x v ∈ Dᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← adjoint_inner_left,hx u hu,inner_zero_left]
    exact congrArg (fun z : Dᗮ => (z:U))
      (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨F x v, hm⟩ : Dᗮ))
  · intro u hu
    have hh : Dᗮ.orthogonalProjection u = 0 :=
      Submodule.orthogonalProjection_eq_zero_iff.mpr (D.le_orthogonal_orthogonal (show u ∈ D from hu))
    change Dᗮ.subtypeL (Dᗮ.orthogonalProjection u) = 0
    rw [hh,map_zero]

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneIntertwine
section
/-! Product laws for three out of the four arguments suffice for the
projection intertwining, regardless of their joint four-way law. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace B]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {x : Ω → X} {y : Ω → Y} {a : Ω → A} {b : Ω → B}

omit [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace A]
  [StandardBorelSpace B] [IsProbabilityMeasure ρ] in
theorem swap_law (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (h : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β)) :
    ρ.map (fun ω => (x ω, b ω, a ω)) = μ.prod (β.prod α) := by
  have e := Measure.map_prod_map μ (α.prod β) measurable_id measurable_swap
  rw [Measure.map_id,Measure.prod_swap,← h,Measure.map_map
    (measurable_id.prodMap measurable_swap) (hx.prodMk (ha.prodMk hb))] at e
  exact e.symm

omit [MeasurableSpace Y] in
theorem intertwining (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β))
    (rect : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω)))
    (hK : Spans α K Q) (hN : Spans β N R) :
    ∀ᵐ i ∂μ, Q ∘L F i = F i ∘L R := by
  have h := triple hx ha hb ind rect
  have h' := triple hx hb ha (swap_law hx ha hb ind) rect
  filter_upwards [h,h'] with i hi hi'
  apply hK.intertwine hN
  · filter_upwards [hi'] with d hd
    obtain ⟨c,⟨ω,hx',hb',ha',r⟩,hk⟩ := (hd.and hK.fixes).exists
    rw [hx',ha',hb'] at r
    rw [r.cross,← comp_assoc,hk]
  · filter_upwards [hi] with c hc
    obtain ⟨d,⟨ω,hx',ha',hb',r⟩,hn⟩ := (hc.and hN.fixes).exists
    rw [hx',ha',hb'] at r
    rw [r.rev,← comp_assoc,hn]

omit [MeasurableSpace Y] in
theorem common_range (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β))
    (rect : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω)))
    (hF : Spans μ F P) (hK : Spans α K Q) (hN : Spans β N R) :
    P ∘L Q = Q ∘L P ∧ Spans μ (fun i => Q ∘L F i) (P ∘L Q) ∧
    (∀ᵐ i ∂μ, Q ∘L F i = F i ∘L R) := by
  have ht := intertwining hx ha hb ind rect hK hN
  exact ⟨hF.commute hK.symm ht,hF.intersection hK.symm hK.idem ht,ht⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneGram
section
/-! Constant Gram operators on the common active spaces of the square.
Independence of each relevant triple suffices, without independence of
the four edges. The result also identifies the whole common kernel. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}


theorem gram_kern (T : W →L[ℂ] U) (u : U) :
    T ((T†) u) = 0 ↔ (T†) u = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h,map_zero]⟩
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [adjoint_inner_left,h,inner_zero_right]

theorem fix_gram {T : W →L[ℂ] U} (hp : P† = P) (h : P ∘L T = T) :
    (T ∘L T†) ∘L P = T ∘L T† := by
  have hh := congrArg adjoint h
  rw [adjoint_comp,hp] at hh
  rw [comp_assoc,hh]

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace B]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {x : Ω → X} {y : Ω → Y} {a : Ω → A} {b : Ω → B}

omit [MeasurableSpace Y] in
theorem constant_gram (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (a ω, x ω, b ω)) = α.prod (μ.prod β))
    (rect : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω)))
    (hF : Spans μ F P) (hK : Spans α K P) :
    ∃ S : U →L[ℂ] U, (∀ᵐ c ∂α, K c ∘L (K c)† = S) ∧
      (∀ u, S u = 0 ↔ P u = 0) ∧
      (∀ᵐ c ∂α, ∀ u, ((K c)†) u = 0 ↔ P u = 0) := by
  have mix := triple ha hx hb ind rect
  obtain ⟨c₀,hc₀,h₀⟩ := (mix.and hK.fixes).exists
  let S := K c₀ ∘L (K c₀)†
  have same : ∀ᵐ c ∂α, K c ∘L (K c)† = S := by
    filter_upwards [mix,hK.fixes] with c hc hk
    have he : ∀ᵐ i ∂μ, (K c ∘L (K c)†) ∘L F i = S ∘L F i := by
      filter_upwards [hc,hc₀] with i hi hi₀
      obtain ⟨d,⟨ω,e,f,g,r⟩,ω',e',f',g',r'⟩ := (hi.and hi₀).exists
      rw [e,f,g] at r
      rw [e',f',g'] at r'
      exact r.gram.trans r'.gram.symm
    have hs := hF.ext he
    unfold S at hs ⊢
    rwa [fix_gram hK.symm hk, fix_gram hK.symm h₀] at hs
  have ker : ∀ u, S u = 0 ↔ P u = 0 := by
    intro u
    constructor
    · intro hu
      apply hK.detect
      filter_upwards [same] with c hc
      apply (gram_kern _ _).mp
      exact (DFunLike.congr_fun hc u).trans hu
    · intro hu
      have hsp : S ∘L P = S := fix_gram hK.symm h₀
      rw [← hsp,comp_apply,hu,map_zero]
  refine ⟨S,same,ker,?_⟩
  filter_upwards [same] with c hc
  intro u
  rw [← ker,← hc,comp_apply,gram_kern]

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneSquare
section
/-! A single product law on the three retained arguments determines the
projection and the restricted Gram operator, before any polar choices. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace B]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {x : Ω → X} {y : Ω → Y} {a : Ω → A} {b : Ω → B}

omit [MeasurableSpace Y] in
theorem restricted_gram (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (a ω, x ω, b ω)) = α.prod (μ.prod β))
    (rect : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω)))
    (hF : Spans μ F P) (hK : Spans α K Q) :
    ∃ S : U →L[ℂ] U, (∀ᵐ c ∂α, (K c ∘L (K c)†) ∘L P = S) ∧
      (∀ᵐ c ∂α, ∀ u, P u = u → (((K c)†) u = 0 ↔ Q u = 0)) := by
  have mix := triple ha hx hb ind rect
  obtain ⟨c₀,hc₀⟩ := mix.exists
  let S := (K c₀ ∘L (K c₀)†) ∘L P
  have same : ∀ᵐ c ∂α, (K c ∘L (K c)†) ∘L P = S := by
    filter_upwards [mix] with c hc
    have he : ∀ᵐ i ∂μ, (K c ∘L (K c)†) ∘L F i = (K c₀ ∘L (K c₀)†) ∘L F i := by
      filter_upwards [hc,hc₀] with i hi hi₀
      obtain ⟨d,⟨ω,e,f,g,r⟩,ω',e',f',g',r'⟩ := (hi.and hi₀).exists
      rw [e,f,g] at r
      rw [e',f',g'] at r'
      exact r.gram.trans r'.gram.symm
    exact hF.ext he
  refine ⟨S,same,?_⟩
  filter_upwards [same,hK.fixes] with c hc hk
  intro u hu
  constructor
  · intro h
    apply hK.detect
    filter_upwards [same] with d hd
    have hd' := DFunLike.congr_fun (hd.trans hc.symm) u
    simp only [comp_apply,hu,h,map_zero] at hd'
    exact (gram_kern _ _).mp hd'
  · intro h
    have eq := congrArg adjoint hk
    rw [adjoint_comp,hK.symm] at eq
    rw [← eq, comp_apply,h,map_zero]

omit [StandardBorelSpace Ω] [StandardBorelSpace X] [StandardBorelSpace A]
  [StandardBorelSpace B] [IsProbabilityMeasure ρ] in
theorem front_swap (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β)) :
    ρ.map (fun ω => (a ω, x ω, b ω)) = α.prod (μ.prod β) := by
  have hr : ρ.map (fun ω => ((x ω, a ω), b ω)) = (μ.prod α).prod β := by
    have hs := (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ α β)).map_eq
    rw [← ind,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hx.prodMk (ha.prodMk hb))] at hs
    exact hs
  have e := Measure.map_prod_map (μ.prod α) β measurable_swap measurable_id
  rw [Measure.map_id,Measure.prod_swap,← hr,Measure.map_map
    (measurable_swap.prodMap measurable_id) ((hx.prodMk ha).prodMk hb)] at e
  have eq : ρ.map (fun ω => ((a ω, x ω), b ω)) = (α.prod μ).prod β := e.symm
  have hs := (measurePreserving_prodAssoc α μ β).map_eq
  rw [← eq,Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ha.prodMk hx).prodMk hb)] at hs
  exact hs

omit [MeasurableSpace Y] in
theorem fixed_square [SecondCountableTopology U] [SecondCountableTopology V]
    (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β))
    (rect : ∀ᵐ ω ∂ρ, Rect (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω))) :
    let P := active μ F
    let Q := active α K
    let R := active β N
    P ∘L Q = Q ∘L P ∧ Spans μ (fun i => Q ∘L F i) (P ∘L Q) ∧
    (∀ᵐ i ∂μ, Q ∘L F i = F i ∘L R) ∧
    ∃ S : U →L[ℂ] U, (∀ᵐ c ∂α, (K c ∘L (K c)†) ∘L P = S) ∧
      (∀ᵐ c ∂α, ∀ u, P u = u → (((K c)†) u = 0 ↔ Q u = 0)) := by
  have hf := spans_active μ F
  have hk := spans_active α K
  obtain ⟨hc,hs,ht⟩ := common_range hx ha hb ind rect hf hk (spans_active β N)
  exact ⟨hc,hs,ht,restricted_gram hx ha hb (front_swap hx ha hb ind) rect hf hk⟩

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.PlaneColumns
section
/-! A grouped square at a fixed value of the outside coordinates.
Map each cell Hilbert space to the ambient conditional L² space by
pullback. The two column pairs give conditional projections there. -/
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Plane
variable {U V W L H : Type} 
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- The two pair marginals give K,N. The last four equations say that
conditioning an opposite cell on a pair uses only the cell in its own
row. The same argument applies to every ordering of the groups. -/
structure ColumnData (F : V →L[ℂ] U) (G : L →L[ℂ] W)
    (K : W →L[ℂ] U) (N : L →L[ℂ] V) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  u : U →L[ℂ] H
  v : V →L[ℂ] H
  w : W →L[ℂ] H
  l : L →L[ℂ] H
  A : H →L[ℂ] H
  B : H →L[ℂ] H
  sa : A† = A
  sb : B† = B
  au : A ∘L u = u
  aw : A ∘L w = w
  bv : B ∘L v = v
  bl : B ∘L l = l
  left : u† ∘L w = K
  right : v† ∘L l = N
  av : A ∘L v = u ∘L F
  al : A ∘L l = w ∘L G
  bu : B ∘L u = v ∘L F†
  bw : B ∘L w = l ∘L G†

omit [CompleteSpace L] in
private theorem insert {A : H →L[ℂ] H} {u : U →L[ℂ] H} {l : L →L[ℂ] H}
    (h : A† = A) (e : A ∘L u = u) :
    u† ∘L (A ∘L l) = u† ∘L l := by
  have eq := congrArg adjoint e
  rw [adjoint_comp,h] at eq
  rw [← comp_assoc,eq]

theorem ColumnData.rect {F : V →L[ℂ] U} {G : L →L[ℂ] W}
    {K : W →L[ℂ] U} {N : L →L[ℂ] V} (s : ColumnData F G K N H) :
    Rect F G K N := by
  have ul : (s.u)† ∘L s.l = K ∘L G := by
    rw [← insert s.sa s.au,s.al,← comp_assoc,s.left]
  have lu : (s.l)† ∘L s.u = N† ∘L F† := by
    have hn := congrArg adjoint s.right
    rw [adjoint_comp,adjoint_adjoint] at hn
    rw [← insert s.sb s.bl,s.bu,← comp_assoc,hn]
  have vw : (s.v)† ∘L s.w = N ∘L G† := by
    rw [← insert s.sb s.bv,s.bw,← comp_assoc,s.right]
  have wv : (s.w)† ∘L s.v = K† ∘L F := by
    have hk := congrArg adjoint s.left
    rw [adjoint_comp,adjoint_adjoint] at hk
    rw [← insert s.sa s.aw,s.av,← comp_assoc,hk]
  constructor
  · have e := congrArg adjoint lu
    rw [adjoint_comp,adjoint_comp,adjoint_adjoint,adjoint_adjoint,adjoint_adjoint] at e
    exact e.symm.trans ul
  · have e := congrArg adjoint wv
    rw [adjoint_comp,adjoint_comp,adjoint_adjoint,adjoint_adjoint] at e
    exact e.symm.trans vw

variable {X Y A B : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {α : Measure A} {β : Measure B}
  {F : X → V →L[ℂ] U} {G : Y → L →L[ℂ] W}
  {K : A → W →L[ℂ] U} {N : B → L →L[ℂ] V}
  {P Q : U →L[ℂ] U} {R : V →L[ℂ] V} {S : W →L[ℂ] W}
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace B]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {x : Ω → X} {y : Ω → Y} {a : Ω → A} {b : Ω → B}
omit [MeasurableSpace Y] in
theorem grouped_square [SecondCountableTopology U] [SecondCountableTopology V]
    (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    (ind : ρ.map (fun ω => (x ω, a ω, b ω)) = μ.prod (α.prod β))
    (rect : ∀ᵐ ω ∂ρ, Nonempty (ColumnData (F (x ω)) (G (y ω)) (K (a ω)) (N (b ω)) H)) :
    let P := active μ F
    let Q := active α K
    let R := active β N
    P ∘L Q = Q ∘L P ∧ Spans μ (fun i => Q ∘L F i) (P ∘L Q) ∧
    (∀ᵐ i ∂μ, Q ∘L F i = F i ∘L R) ∧
    ∃ S : U →L[ℂ] U, (∀ᵐ c ∂α, (K c ∘L (K c)†) ∘L P = S) ∧
      (∀ᵐ c ∂α, ∀ u, P u = u → (((K c)†) u = 0 ↔ Q u = 0)) := by
  exact fixed_square hx ha hb ind (rect.mono fun _ h => h.some.rect)

end Dynamics.JointRotation.Plane
end
end

-- Source module Dynamics.AdvanceSquareRegression
section
/-! # Conditional regression on grouped cells

The cell couplings are adjoint composites of actual L² pullbacks. The
conditional projection onto a coordinate field is the corresponding
range projection. Real indicator tests suffice to identify the complex
L² regressions of opposite cells on the columns.
-/
open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared

variable {Ω X Y : Type} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {α : Measure X} {β : Measure Y}
  {x : Ω → X} {y : Ω → Y}

/-- Isometric inclusion by composition with the observed coordinate. -/
def pull (hx : MeasurePreserving x μ α) : Lp ℂ 2 α →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ x hx).toContinuousLinearMap

/-- Pair operator from the second coordinate to the first. -/
def coupling (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β) :
    Lp ℂ 2 β →L[ℂ] Lp ℂ 2 α := (pull hx)† ∘L pull hy

theorem coupling_reverse (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β) :
    (coupling hx hy)† = coupling hy hx := by
  rw [coupling,coupling,adjoint_comp,adjoint_adjoint]

/-- A conditional projection acting in the ambient space. -/
def project (μ : Measure Ω) (ha : A ≤ m) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (lpMeas ℂ ℂ A 2 μ).subtypeL ∘L condExpL2 ℂ ℂ ha

theorem project_self (ha : A ≤ m) : (project μ ha)† = project μ ha := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => ?_
  rw [adjoint_inner_left]
  exact (inner_condExpL2_left_eq_right ha (𝕜 := ℂ) (f := u) (g := v)).symm

theorem pull_meas (hx : MeasurePreserving x μ α) (h : Measurable[A] x) (u : Lp ℂ 2 α) :
    AEStronglyMeasurable[A] (pull hx u : Ω → ℂ) μ :=
  ((Lp.stronglyMeasurable u).comp_measurable h).aestronglyMeasurable.congr
    (Lp.coeFn_compMeasurePreserving u hx).symm

theorem project_pull (hx : MeasurePreserving x μ α) (ha : A ≤ m) (h : Measurable[A] x) :
    project μ ha ∘L pull hx = pull hx := by
  refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
  exact (inner_condExpL2_left_eq_right ha (𝕜 := ℂ) (f := v) (g := pull hx u)).symm.trans
    (inner_condExpL2_eq_inner_fun ha v _ (pull_meas hx h u))

theorem project_coordinate (hx : MeasurePreserving x μ α) :
    project μ hx.measurable.comap_le = pull hx ∘L (pull hx)† := by
  refine ContinuousLinearMap.ext fun u => ?_
  let v := project μ hx.measurable.comap_le u
  have hv : AEStronglyMeasurable[MeasurableSpace.comap x inferInstance] (v : Ω → ℂ) μ :=
    aestronglyMeasurable_condExpL2 (𝕜 := ℂ) hx.measurable.comap_le u
  obtain ⟨f,hf,ef⟩ := hv.stronglyMeasurable_mk.exists_eq_measurable_comp
  have ev : (v : Ω → ℂ) =ᵐ[μ] f ∘ x := hv.ae_eq_mk.trans (EventuallyEq.of_eq ef)
  have hf₂ : MemLp f 2 α := by
    rw [← hx.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable hx.aemeasurable]
    exact (memLp_congr_ae ev).mp (Lp.memLp v)
  let w := hf₂.toLp f
  have eq : v = pull hx w := by
    apply Lp.ext
    exact ev.trans (((Lp.coeFn_compMeasurePreserving w hx).trans
      (hx.quasiMeasurePreserving.ae_eq_comp hf₂.coeFn_toLp)).symm)
  have ew : w = ((pull hx)†) u := by
    apply ext_inner_right ℂ
    intro z
    rw [adjoint_inner_left]
    have ip : ⟪pull hx w, pull hx z⟫_ℂ = ⟪w,z⟫_ℂ :=
      (Lp.compMeasurePreservingₗᵢ ℂ x hx).inner_map_map w z
    rw [← ip, ← eq]
    exact inner_condExpL2_eq_inner_fun hx.measurable.comap_le u _
      (pull_meas hx (Measurable.of_comap_le le_rfl) z)
  exact eq.trans (congrArg (pull hx) ew)

private theorem pull_indicator (hy : MeasurePreserving y μ β) {s : Set Y}
    (hs : MeasurableSet s) (hβ : β s ≠ ⊤) (hμ : μ (y ⁻¹' s) ≠ ⊤) (c : ℂ) :
    pull hy (indicatorConstLp 2 hs hβ c) =
      indicatorConstLp 2 (hs.preimage hy.measurable) hμ c := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hy).trans
    ((hy.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn).trans ?_)
  refine EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
  exact ae_of_all _ fun _ => (indicator_comp_right y).symm

variable [IsProbabilityMeasure μ]

private theorem project_indicator (ha : A ≤ m) {s : Set Ω} (hs : MeasurableSet s) (c : ℂ) :
    (project μ ha (indicatorConstLp 2 hs (measure_ne_top μ s) c) : Ω → ℂ) =ᵐ[μ]
      fun ω => μ[s.indicator (fun _ => (1 : ℝ)) | A] ω • c := by
  refine (condExpL2_indicator_ae_eq_smul ℂ ha hs _ c).trans ?_
  have hi := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).indicator hs
  filter_upwards [hi.condExpL2_ae_eq_condExp (𝕜 := ℝ) ha] with ω hω
  exact congrArg (fun a : ℝ => a • c) hω

/-- Stability on events extends to all complex L² cell tests. -/
theorem regression (hx : MeasurePreserving x μ α) (hy : MeasurePreserving y μ β)
    (ha : A ≤ m)
    (stable : Stable μ (MeasurableSpace.comap y inferInstance) A
      (MeasurableSpace.comap x inferInstance)) :
    project μ ha ∘L pull hy = pull hx ∘L coupling hx hy := by
  rw [coupling,← comp_assoc,← project_coordinate hx]
  refine ContinuousLinearMap.ext fun u => ?_
  refine Lp.induction (by norm_num)
    (fun v : Lp ℂ 2 β => project μ ha (pull hy v) =
      project μ hx.measurable.comap_le (pull hy v)) ?_ ?_ ?_ u
  · intro c s hs hβ
    rw [Lp.simpleFunc.coe_indicatorConst, pull_indicator hy hs hβ.ne (measure_ne_top μ _)]
    apply Lp.ext
    refine (project_indicator ha _ c).trans
      (EventuallyEq.trans ?_ (project_indicator hx.measurable.comap_le _ c).symm)
    filter_upwards [stable (y ⁻¹' s) ⟨s,hs,rfl⟩] with ω hω
    exact congrArg (fun a : ℝ => a • c) hω
  · intro f g hf hg _ ef eg
    rw [map_add,map_add,map_add,ef,eg]
  · exact isClosed_eq ((project μ ha).continuous.comp (pull hy).continuous)
      ((project μ hx.measurable.comap_le).continuous.comp (pull hy).continuous)

end Dynamics.JointRotation.Plane.Shared
end
end
