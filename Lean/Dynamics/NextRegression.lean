import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Complex.Basic
import Dynamics.AdvanceExtensionBlocks
import Dynamics.AdvanceExtensionTime
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Regression is stable under ordered weak mixtures of continuous sections
with a common projected law. The tests and the response are approximated
separately. No continuity of a conditional expectation is required. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped Classical BoundedContinuousFunction
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered.Regression

variable {A B C I : Type} {mB : MeasurableSpace B} [mA : MeasurableSpace A] [ambient : MeasurableSpace B]
  [TopologicalSpace C] [MetrizableSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  {μ : Measure A} {ν : Measure B} {p : A → B} {r : A → C}

/-- Test against arbitrary observed sets. The approximating measure
includes the absolute residual, so only integrability is needed. -/
private theorem extend_tests (hr : Measurable r) {R : A → ℝ} (hi : Integrable R μ)
    (h : ∀ g : C →ᵇ ℝ, (∫ x, g (r x) * R x ∂μ) = 0)
    {s : Set C} (hs : MeasurableSet s) : ∫ x in r ⁻¹' s, R x ∂μ = 0 := by
  let ρ := μ.withDensity (fun a => ENNReal.ofReal ‖R a‖)
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hi.norm.hasFiniteIntegral
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Integrable f (ρ.map r) := (integrable_const _).indicator hs
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,_⟩ := hf.exists_boundedContinuous_integral_sub_le hε
  have hg' : Integrable (fun a => g (r a) * R a) μ :=
    hi.bdd_mul ((g.continuous.measurable.comp hr).aestronglyMeasurable)
      ⟨‖g‖,fun _ => g.norm_coe_le_norm _⟩
  erw [integral_map hr.aemeasurable ((hf.aestronglyMeasurable.sub
    g.continuous.aestronglyMeasurable).norm)] at hg
  unfold ρ at hg
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.norm.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hg
  rw [zero_add,← integral_indicator (hr hs), ← sub_zero (∫ x, _ ∂μ), ← h g,
    ← integral_sub (hi.indicator (hr hs)) hg']
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hg)
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : r a ∈ s
  · simp only [f,Pi.sub_apply,Set.indicator_of_mem (show a ∈ r ⁻¹' s from ha),
      Set.indicator_of_mem ha,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
    rw [show R a - g (r a) * R a = (1 - g (r a)) * R a by ring,norm_mul,mul_comm]
  · simp [f,ha,mul_comm]

variable [TopologicalSpace A] [TopologicalSpace B] [MetrizableSpace B] [CompactSpace B] [BorelSpace B]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : I → B → A}


omit [TopologicalSpace A] [IsFiniteMeasure μ] in
private theorem test_error {R w g : A → ℝ} (hi : Integrable R μ) (hw : Integrable w μ)
    {M : ℝ} (hm : Measurable g) (hg : ∀ a, ‖g a‖ ≤ M) :
    ‖(∫ a, g a * R a ∂μ) - ∫ a, g a * w a ∂μ‖ ≤ M * ∫ a, ‖R a - w a‖ ∂μ := by
  rw [← integral_sub (hi.bdd_mul hm.aestronglyMeasurable ⟨M,hg⟩)
    (hw.bdd_mul hm.aestronglyMeasurable ⟨M,hg⟩),← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi.sub hw).norm.const_mul M)
  filter_upwards with a
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)

/-- A weak mixture of sections. The observed coordinates on a section
are measurable for the projected observation field. -/
structure Sections (μ : Measure A) (ν : Measure B) (p : A → B) (r : A → C)
    (δ : I → B → A) : Prop where
  sub : mB ≤ ambient
  projection : MeasurePreserving p μ ν
  cont : Continuous p
  obs : Continuous r
  meas : Measurable[MeasurableSpace.comap r inferInstance,mB] p
  right : ∀ i b, p (δ i b) = b
  local_obs : ∀ i, Measurable[mB] (r ∘ δ i)
  mixture : ∀ H : A → ℝ, Continuous H → ∀ M : ℝ,
    (∀ i, ‖∫ b, H (δ i b) ∂ν‖ ≤ M) → ‖∫ a, H a ∂μ‖ ≤ M

variable [BorelSpace A]

theorem Sections.real (d : Sections (mB := mB) μ ν p r δ) {F : B → ℝ} (hF : Integrable F ν) :
    μ[F ∘ p|MeasurableSpace.comap r inferInstance] =ᵐ[μ] (ν[F|mB]) ∘ p := by
  have hp := d.projection
  have hr := d.obs.measurable
  let T := ν[F|mB]
  have hT : Integrable T ν := integrable_condExp
  have hTp := (hp.integrable_comp hT.aestronglyMeasurable).mpr hT
  have hFp := (hp.integrable_comp hF.aestronglyMeasurable).mpr hF
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr.comap_le hFp
    (fun _ _ _ => hTp.integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable d.meas).aestronglyMeasurable).symm
  rintro _ ⟨s,hs,rfl⟩ _
  rw [← sub_eq_zero, ← integral_sub hTp.integrableOn hFp.integrableOn]
  let R := fun b => T b - F b
  have hi : Integrable R ν := hT.sub hF
  have hip := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine extend_tests hr hip ?_ hs
  intro g
  have hexact (i : I) : ∫ b, g (r (δ i b)) * R b ∂ν = 0 := by
    let f := fun b => g (r (δ i b))
    have hf : Measurable[mB] f := g.continuous.measurable.comp (d.local_obs i)
    have hf' : AEStronglyMeasurable f ν := (hf.mono d.sub le_rfl).aestronglyMeasurable
    have hb : ∃ M, ∀ b, ‖f b‖ ≤ M := ⟨‖g‖,fun _ => g.norm_coe_le_norm _⟩
    have hfg : Integrable (f * F) ν := hF.bdd_mul hf' hb
    have hft : Integrable (f * T) ν := hT.bdd_mul hf' hb
    have heq : ∫ b, (f * T) b ∂ν = ∫ b, (f * F) b ∂ν := by
      rw [← integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
        hf.stronglyMeasurable hfg hF),integral_condExp d.sub]
    simp only [R,mul_sub]
    erw [integral_sub hft hfg,heq,sub_self]
  apply norm_le_zero_iff.mp
  apply le_of_not_gt
  intro hpos
  let L := ‖∫ a, g (r a) * (R ∘ p) a ∂μ‖
  let ε := L / (2 * ‖g‖ + 1)
  have hL : 0 < L := hpos
  have hε : 0 < ε := div_pos hL (by positivity)
  obtain ⟨w,hw,hwi⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  let H := fun a => g (r a) * w (p a)
  have hH : Continuous H := (g.continuous.comp d.obs).mul (w.continuous.comp d.cont)
  have hinner : ‖∫ a, H a ∂μ‖ ≤ ‖g‖ * ε := by
    apply d.mixture H hH
    intro i
    have err := test_error hi hwi
      (g.continuous.measurable.comp ((d.local_obs i).mono d.sub le_rfl))
      (fun _ => g.norm_coe_le_norm _)
    simp only [Function.comp_def,hexact,zero_sub,norm_neg] at err
    simp only [H,d.right]
    exact err.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hwi' := (hp.integrable_comp hwi.aestronglyMeasurable).mpr hwi
  have herr := test_error hip hwi' (g.continuous.measurable.comp hr)
    (fun _ => g.norm_coe_le_norm _)
  have hmap := integral_map hp.measurable.aemeasurable
    (f := fun b => ‖R b - w b‖) (by rw [hp.map_eq]; exact (hi.sub hwi).norm.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  have houter := herr.trans (mul_le_mul_of_nonneg_left (hmap.symm.le.trans hw) (norm_nonneg _))
  have tri (x y : ℝ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  have hbound : L ≤ ‖g‖ * ε + ‖g‖ * ε := (tri _ _).trans
    (add_le_add houter hinner)
  have he : ε * (2 * ‖g‖ + 1) = L := div_mul_cancel₀ _ (by positivity)
  nlinarith


omit [TopologicalSpace A] [BorelSpace A] in
private theorem project_linear {m : MeasurableSpace A} (hm : m ≤ mA)
    (L : ℂ →L[ℝ] ℝ) {F : A → ℂ} (hF : Integrable F μ) :
    (L ∘ μ[F|m]) =ᵐ[μ] μ[L ∘ F|m] := by
  letI : MeasurableSpace A := mA
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hF)
    (fun _ _ _ => (L.integrable_comp integrable_condExp).integrableOn) ?_ ?_
  · intro s hs _
    simp only [Function.comp_apply]
    rw [L.integral_comp_comm integrable_condExp.integrableOn,
      L.integral_comp_comm hF.integrableOn,setIntegral_condExp hm hF hs]
  · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable

theorem Sections.complex (d : Sections (mB := mB) μ ν p r δ) {F : B → ℂ}
    (hF : Integrable F ν) :
    μ[F ∘ p|MeasurableSpace.comap r inferInstance] =ᵐ[μ] (ν[F|mB]) ∘ p := by
  have hp := d.projection
  have hFp := (hp.integrable_comp hF.aestronglyMeasurable).mpr hF
  have h (L : ℂ →L[ℝ] ℝ) :
      L ∘ μ[F ∘ p|MeasurableSpace.comap r inferInstance] =ᵐ[μ] L ∘ ((ν[F|mB]) ∘ p) := by
    refine (project_linear d.obs.measurable.comap_le L hFp).trans
      ((d.real (L.integrable_comp hF)).trans ?_)
    exact (project_linear d.sub L hF).symm.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [h Complex.reCLM,h Complex.imCLM] with a ha hb
  exact Complex.ext ha hb

end Dynamics.JointRotation.Join.Ordered.Regression
end

/-! Concatenating layouts and words without interchanging any two
ordered limits. At a fixed prefix layout every row is a continuous
translate of any chosen row. -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered.Regression

variable {P ι X K : Type} {m n : ℕ}

/-- Prefix-first concatenation respecting the project's last-axis recursion. -/
def cat (a : Fin m → P) : (n : ℕ) → (Fin n → P) → Fin (m+n) → P
  | 0, _ => a
  | n+1, b => Fin.snoc (cat a n (Fin.init b)) (b (Fin.last n))

theorem prefix_all (a : Fin m → P) : (Mask.prefix.all m).select a = a := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih => simp only [Mask.prefix.all,Mask.select,ih,Fin.snoc_init_self]

theorem suffix_none (a : Fin m → P) (b : Fin 0 → P) :
    (Mask.suffix.none m).insert a b = a := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih => simp only [Mask.suffix.none,Mask.insert,ih,Fin.snoc_init_self]

theorem prefix_cat (a : Fin m → P) (b : Fin n → P) :
    (Mask.prefix m n).select (cat a n b) = a := by
  induction n with
  | zero => exact prefix_all a
  | succ n ih => simp only [Mask.prefix,cat,Mask.select,Fin.init_snoc,ih]

theorem suffix_cat (a : Fin m → P) (b : Fin n → P) :
    (Mask.suffix m n).select (cat a n b) = b := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [Mask.suffix,cat,Mask.select,Fin.init_snoc,ih]
    erw [Fin.snoc_last,Fin.snoc_init_self]

theorem suffix_insert (a : Fin (m+n) → P) (b : Fin n → P) :
    (Mask.suffix m n).insert a b = cat ((Mask.prefix m n).select a) n b := by
  induction n with
  | zero =>
    simp only [Mask.suffix,Mask.prefix,cat,prefix_all]
    exact suffix_none a b
  | succ n ih => simp only [Mask.suffix,Mask.prefix,cat,Mask.insert,Mask.select,ih]

theorem cat_select (a : Fin (m+n) → P) :
    cat ((Mask.prefix m n).select a) n ((Mask.suffix m n).select a) = a := by
  induction n with
  | zero => exact prefix_all a
  | succ n ih =>
    simp only [Mask.suffix,Mask.prefix,cat,Mask.select,Fin.init_snoc,Fin.snoc_last,ih]
    exact Fin.snoc_init_self a

theorem avg_split (q : ℕ → P → ℝ) (u : Ultrafilter ℕ)
    (F : (Fin (m+n) → P) → ℂ) :
    avg q u (m+n) F = avg q u m (fun a => avg q u n fun b => F (cat a n b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_succ,avg,cat,Fin.init_snoc,Fin.snoc_last]
    exact ih (fun a => limUnder (u : Filter ℕ) fun k => expect (q k) fun p => F (Fin.snoc a p))

theorem avg_le {q : ℕ → P → ℝ} (hq : ∀ k, prob (q k)) (u : Ultrafilter ℕ)
    {F : (Fin m → P) → ℂ} {C : ℝ} (hf : ∀ a, ‖F a‖ ≤ C) :
    ‖avg q u m F‖ ≤ C := by
  induction m with
  | zero => exact hf _
  | succ m ih =>
    rw [avg]
    exact ih (fun a => last_bound hq (F := fun p => F (Fin.snoc a p)) fun _ => hf _)

variable {U : ι → Equiv.Perm X} {code : X → K}

def wordMove (U : ι → Equiv.Perm X) (a : Fin m → PairTimes ι)
    (v : Fin m → Slots ι) : group U :=
  (List.ofFn (fun r => move U (a r) (v r))).prod

theorem wordMove_cat (a : Fin m → PairTimes ι) (b : Fin n → PairTimes ι)
    (v : Fin m → Slots ι) (w : Fin n → Slots ι) :
    wordMove U (cat a n b) (cat v n w) = wordMove U a v * wordMove U b w := by
  induction n with
  | zero => simp [wordMove,cat]
  | succ n ih =>
    unfold wordMove at *
    simp only [Nat.add_succ,cat,List.ofFn_succ',Fin.snoc_castSucc,Fin.snoc_last,
      List.concat_eq_append,List.prod_append,List.prod_singleton,← mul_assoc]
    erw [Fin.snoc_last,Fin.snoc_last]
    exact congrArg (fun g => g * move U (b (Fin.last n)) (w (Fin.last n)))
      (ih (Fin.init b) (Fin.init w))

variable [TopologicalSpace K]

/-- A compact coding carrying continuous translates of the original action. -/
structure Action (U : ι → Equiv.Perm X) (code : X → K) where
  act : group U → K → K
  cont : ∀ g, Continuous (act g)
  one : ∀ x, act 1 x = x
  equiv : ∀ (g : group U) (x : X), code (g.val x) = act g (code x)

namespace Action
variable (T : Action U code)

def delta (a : Fin m → PairTimes ι) (c : Fin m → Slots ι) (y : Cube ι K n) :
    Cube ι K (m+n) := fun v =>
  T.act (wordMove U a ((Mask.prefix m n).select v) * (wordMove U a c)⁻¹)
      (y ((Mask.suffix m n).select v))

theorem delta_cont (a : Fin m → PairTimes ι) (c : Fin m → Slots ι) :
    Continuous (T.delta (n := n) a c) := continuous_pi fun _ =>
  (T.cont _).comp (continuous_apply _)

theorem restrict_delta (a : Fin m → PairTimes ι) (z : Fin (m+n) → Slots ι)
    (y : Cube ι K n) :
    (Mask.suffix m n).restrict z (T.delta a ((Mask.prefix m n).select z) y) = y := by
  funext w
  simp only [Mask.restrict,suffix_insert,delta,prefix_cat,suffix_cat,mul_inv_cancel,T.one]

theorem delta_cube (a : Fin m → PairTimes ι) (b : Fin n → PairTimes ι)
    (z : Fin (m+n) → Slots ι) (x : X) :
    T.delta a ((Mask.prefix m n).select z)
      ((Mask.suffix m n).restrict z (cube U code (cat a n b) x)) =
      cube U code (cat a n b) x := by
  funext v
  let c := (Mask.prefix m n).select z
  let i := (Mask.prefix m n).select v
  let w := (Mask.suffix m n).select v
  change T.act (wordMove U a i * (wordMove U a c)⁻¹)
    (code ((wordMove U (cat a n b) ((Mask.suffix m n).insert z w)).val x)) =
    code ((wordMove U (cat a n b) v).val x)
  have hv : wordMove U (cat a n b) v = wordMove U a i * wordMove U b w := by
    simpa only [i,w,cat_select] using (wordMove_cat (U := U) a b i w)
  rw [hv,suffix_insert,wordMove_cat,← T.equiv,← Equiv.Perm.mul_apply,← Subgroup.coe_mul]
  change code (((wordMove U a i * (wordMove U a c)⁻¹) *
    (wordMove U a c * wordMove U b w)).val x) = _
  rw [mul_assoc,inv_mul_cancel_left]

end Action
end Dynamics.JointRotation.Join.Ordered.Regression
end

/-! The ordered joint law of a graph label and its sampled array is a
weak mixture of prefix sections of the suffix space. -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered.Regression

theorem continuous_diagonal {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {H : ProbabilityMeasure K × K → ℂ}
    (hH : Continuous H) :
    Continuous (fun θ : ProbabilityMeasure K => ∫ y, H (θ,y) ∂(θ : Measure K)) := by
  let G : C(ProbabilityMeasure K, C(K, ℂ)) := (⟨H,hH⟩ : C(ProbabilityMeasure K × K,ℂ)).curry
  have hi (θ η : ProbabilityMeasure K) : Integrable (G θ) (η : Measure K) :=
    (G θ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [continuous_iff_continuousAt]
  intro θ
  have fixed := (continuous_law_test (G θ).continuous).continuousAt (x := θ)
  have small : Tendsto (fun η : ProbabilityMeasure K =>
      (∫ y, G η y ∂(η : Measure K)) - ∫ y, G θ y ∂(η : Measure K)) (𝓝 θ) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (G.continuous.tendsto θ))
    intro η
    rw [← integral_sub (hi η η) (hi θ η)]
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (η : Measure K)) (f := fun y => G η y - G θ y)
        (ae_of_all _ fun y => (G η - G θ).norm_coe_le_norm y))
  have h := small.add fixed.tendsto
  simp only [sub_add_cancel,zero_add] at h
  exact h

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m n : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+n))} {τ : Measure (Label ι K n)}

namespace Action
variable (T : Action U code)

def label (a : Fin m → PairTimes ι) (c : Fin m → Slots ι) (θ : Label ι K n) :
    Label ι K (m+n) := θ.map (T.delta_cont a c).measurable.aemeasurable

omit [CompactSpace K] [MetrizableSpace K] [MeasurableSpace X] in
theorem label_cont (a : Fin m → PairTimes ι) (c : Fin m → Slots ι) :
    Continuous (T.label (n := n) a c) := ProbabilityMeasure.continuous_map (T.delta_cont _ _)

def sectionMap (c : Fin m → Slots ι) (a : Fin m → PairTimes ι) :
    State ι K n → State ι K (m+n) := Prod.map (T.label a c) (T.delta a c)

omit [CompactSpace K] [MetrizableSpace K] [MeasurableSpace X] in
theorem section_cont (c : Fin m → Slots ι) (a : Fin m → PairTimes ι) :
    Continuous (T.sectionMap (n := n) c a) :=
  (T.label_cont a c).prodMap (T.delta_cont a c)

omit [CompactSpace K] [MetrizableSpace K] in
theorem label_atom (hu : ∀ i, Pres μ (U i)) (hc : Measurable code)
    (co : ∀ i j, Commute (U i) (U j))
    (a : Fin m → PairTimes ι) (b : Fin n → PairTimes ι) (z : Fin (m+n) → Slots ι) :
    T.label a ((Mask.prefix m n).select z) (atom hu hc b) = atom hu hc (cat a n b) := by
  have h := (Mask.suffix m n).project_atom co hu hc (cat a n b) z
  rw [suffix_cat] at h
  rw [← h]
  apply ProbabilityMeasure.toMeasure_injective
  let c := (Mask.prefix m n).select z
  change ((μ.map (cube U code (cat a n b))).map ((Mask.suffix m n).restrict z)).map
    (T.delta a c) = μ.map (cube U code (cat a n b))
  rw [Measure.map_map (T.delta_cont _ _).measurable ((Mask.suffix m n).restrict_cont z).measurable,
    Measure.map_map ((T.delta_cont _ _).measurable.comp
      ((Mask.suffix m n).restrict_cont z).measurable) (cube_meas hu hc _)]
  exact congrArg (fun f => μ.map f) (funext (T.delta_cube a b z))

omit [CompactSpace K] [MetrizableSpace K] in
theorem labels (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (co : ∀ i j, Commute (U i) (U j)) (z : Fin (m+n) → Slots ι)
    {G : Label ι K (m+n) → ℂ} (hG : Continuous G) :
    (∫ θ, G θ ∂σ) = avg (fun k => twice (ρ k)) u m
      (fun a => ∫ θ, G (T.label a ((Mask.prefix m n).select z) θ) ∂τ) := by
  rw [hσ.2 G hG,avg_split]
  apply congrArg (avg _ _ _)
  funext a
  erw [hτ.2 _ (hG.comp (T.label_cont a ((Mask.prefix m n).select z)))]
  simp only [Function.comp_apply,T.label_atom hu hc co]

theorem states (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (co : ∀ i j, Commute (U i) (U j)) (z : Fin (m+n) → Slots ι)
    {H : State ι K (m+n) → ℂ} (hH : Continuous H) :
    (∫ x, H x ∂initial σ) = avg (fun k => twice (ρ k)) u m
      (fun a => ∫ x, H (T.sectionMap ((Mask.prefix m n).select z) a x) ∂initial τ) := by
  haveI := hσ.1
  haveI := hτ.1
  have hi : Integrable H (σ ⊗ₘ draw) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold initial
  rw [Measure.integral_compProd hi]
  refine (T.labels hσ hτ co z (continuous_diagonal hH)).trans ?_
  apply congrArg (avg _ _ _)
  funext a
  let c := (Mask.prefix m n).select z
  have hj : Integrable (H ∘ T.sectionMap c a) (τ ⊗ₘ draw) :=
    (hH.comp (T.section_cont c a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  erw [Measure.integral_compProd hj]
  apply integral_congr_ae
  filter_upwards with θ
  have hm : Continuous (fun y => H (T.label a c θ,y)) := hH.comp (continuous_const.prodMk continuous_id)
  exact integral_map (T.delta_cont a c).measurable.aemeasurable hm.aestronglyMeasurable

theorem states_bound (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j))
    (z : Fin (m+n) → Slots ι) (H : State ι K (m+n) → ℝ) (hH : Continuous H) (M : ℝ)
    (h : ∀ a, ‖∫ x, H (T.sectionMap ((Mask.prefix m n).select z) a x) ∂initial τ‖ ≤ M) :
    ‖∫ x, H x ∂initial σ‖ ≤ M := by
  have e := T.states hσ hτ co z (Complex.continuous_ofReal.comp hH)
  simp only [Function.comp_apply,integral_complex_ofReal] at e
  rw [← Complex.norm_real,e]
  exact avg_le (fun k => double_prob (q := ρ k) (hl k)) u (fun a => by
    rw [Complex.norm_real]; exact h a)

end Action
end Dynamics.JointRotation.Join.Ordered.Regression
end

/-! Suffix regression (S) for initial ordered graph-labelled arrays.
The observation set is arbitrary and the response may be integrable.
The suffix conditional expectation is formed in the joint law of
the suffix label and the array sampled from that label. -/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {m n : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Regression

/-- Full graph label and all observed planes, indexed by prefix and observed word. -/
def observed (m : ℕ) (J : Set (Fin n → Slots ι)) (x : State ι K (m+n)) :
    Label ι K (m+n) × ((Fin m → Slots ι) → J → K) :=
  (x.1,fun i w => x.2 (cat i n w.val))

/-- The suffix graph label and the observed entries of its sampled array. -/
def observedRow (J : Set (Fin n → Slots ι)) (x : State ι K n) :
    Label ι K n × (J → K) := (x.1,fun w => x.2 w.val)

def row (z : Fin (m+n) → Slots ι) : State ι K (m+n) → State ι K n :=
  Prod.map ((Mask.suffix m n).project z) ((Mask.suffix m n).restrict z)

omit [CompactSpace K] [MetrizableSpace K] in
theorem observed_cont (m : ℕ) (J : Set (Fin n → Slots ι)) :
    Continuous (observed (K := K) m J) :=
  continuous_fst.prodMk (continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_apply _).comp continuous_snd)

omit [CompactSpace K] [MetrizableSpace K] in
theorem observedRow_cont (J : Set (Fin n → Slots ι)) :
    Continuous (observedRow (K := K) J) :=
  continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

omit [CompactSpace K] [MetrizableSpace K] in
theorem row_cont (z : Fin (m+n) → Slots ι) :
    Continuous (row (K := K) (m := m) (n := n) z) :=
  ((Mask.suffix m n).project_cont z).prodMap ((Mask.suffix m n).restrict_cont z)

omit [CompactSpace K] [MetrizableSpace K] in
theorem row_meas (z : Fin (m+n) → Slots ι) (J : Set (Fin n → Slots ι)) :
    Measurable[MeasurableSpace.comap (observed (K := K) m J) inferInstance,
      MeasurableSpace.comap (observedRow J) inferInstance] (row z) := by
  let pick : Label ι K (m+n) × ((Fin m → Slots ι) → J → K) → Label ι K n × (J → K) :=
    fun y => ((Mask.suffix m n).project z y.1, y.2 ((Mask.prefix m n).select z))
  have hc : Continuous pick := (((Mask.suffix m n).project_cont z).comp continuous_fst).prodMk
    ((continuous_apply _).comp continuous_snd)
  have he : observedRow (K := K) J ∘ row (m := m) z = pick ∘ observed m J := by
    funext x
    simp only [Function.comp_apply,row,observedRow,observed,pick,Prod.map,
      Mask.restrict,suffix_insert]
  rw [measurable_iff_comap_le,MeasurableSpace.comap_comp,he,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hc.measurable.comap_le

namespace Action
variable (T : Action U code)

omit [CompactSpace K] [MetrizableSpace K] [MeasurableSpace X] in
theorem right (z : Fin (m+n) → Slots ι) (a : Fin m → PairTimes ι) (x : State ι K n) :
    row (m := m) z (T.sectionMap ((Mask.prefix m n).select z) a x) = x := by
  apply Prod.ext
  · apply ProbabilityMeasure.toMeasure_injective
    change ((x.1 : Measure (Cube ι K n)).map (T.delta a ((Mask.prefix m n).select z))).map
      ((Mask.suffix m n).restrict z) = _
    rw [Measure.map_map ((Mask.suffix m n).restrict_cont z).measurable
      (T.delta_cont _ _).measurable, show ((Mask.suffix m n).restrict z) ∘
        T.delta a ((Mask.prefix m n).select z) = (id : Cube ι K n → Cube ι K n)
          from funext (T.restrict_delta a z),Measure.map_id]
  · exact T.restrict_delta a z x.2

omit [CompactSpace K] [MetrizableSpace K] [MeasurableSpace X] in
theorem local_obs (J : Set (Fin n → Slots ι)) (c : Fin m → Slots ι) (a : Fin m → PairTimes ι) :
    Measurable[MeasurableSpace.comap (observedRow J) inferInstance]
      (observed m J ∘ T.sectionMap c a) := by
  let extend : Label ι K n × (J → K) → Label ι K (m+n) × ((Fin m → Slots ι) → J → K) :=
    fun y => (T.label a c y.1, fun i w => T.act
      (wordMove U a i * (wordMove U a c)⁻¹) (y.2 w))
  have hc : Continuous extend := ((T.label_cont a c).comp continuous_fst).prodMk
    (continuous_pi fun _ => continuous_pi fun _ =>
      (T.cont _).comp ((continuous_apply _).comp continuous_snd))
  have he : observed m J ∘ T.sectionMap c a = extend ∘ observedRow J := by
    funext x
    simp only [Function.comp_apply,sectionMap,observedRow,observed,extend,Prod.map,
      delta,prefix_cat,suffix_cat]
  rw [he]
  exact hc.measurable.comp (Measurable.of_comap_le le_rfl)

end Action
end Regression

open Regression

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (m+n))} {τ : Measure (Label ι K n)}

/-- Regression for arbitrary observed planes of an ordered law, in any
compact coding with continuous translates. The response can also depend
on the suffix label. The frozen word z selects the prefix row. -/
theorem Dist.suffix_regression (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j)) (T : Action U code)
    (z : Fin (m+n) → Slots ι) (J : Set (Fin n → Slots ι)) {F : State ι K n → ℂ}
    (hF : Integrable F (initial τ)) :
    (initial σ)[F ∘ Regression.row (m := m) z|MeasurableSpace.comap (Regression.observed (K := K) m J) inferInstance] =ᵐ[initial σ]
      ((initial τ)[F|MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance]) ∘ Regression.row (m := m) z := by
  haveI := hσ.1
  haveI := hτ.1
  have d : Sections (mB := MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance)
      (initial σ) (initial τ) (Regression.row (m := m) z) (Regression.observed (K := K) m J)
      (T.sectionMap ((Mask.prefix m n).select z)) :=
    ⟨(observedRow_cont J).measurable.comap_le,hσ.face hτ hl co (Mask.suffix m n) z,
      row_cont z,observed_cont m J,row_meas z J,T.right z,T.local_obs J _,
      T.states_bound hσ hτ hl co z⟩
  exact d.complex hF

/-- Equation (S) in kernel form. A single measurable function of the
suffix label and observed entries works for every prefix length, prefix
layout limit, and row. The word used for the suffix label can be
chosen independently of the selected row. -/
theorem Dist.regression_kernel (hτ : Dist hu hc ρ u τ)
    (hl : ∀ k, Law (ρ k)) (co : ∀ i j, Commute (U i) (U j)) (T : Action U code)
    (J : Set (Fin n → Slots ι)) {F : Cube ι K n → ℂ} (hF : BM F) :
    ∃ Ψ : Label ι K n × (J → K) → ℂ, Measurable Ψ ∧
      (initial τ)[F ∘ Prod.snd|MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance] =
        Ψ ∘ Regression.observedRow (K := K) J ∧
      ∀ (p : ℕ) (σ' : Measure (Label ι K (p+n))), Dist hu hc ρ u σ' →
        ∀ (z : Fin (p+n) → Slots ι) (c : Fin p → Slots ι),
        (initial σ')[fun x => F (fun w => x.2 (cat c n w))|
          MeasurableSpace.comap (Regression.observed (K := K) p J) inferInstance] =ᵐ[initial σ']
          fun x => Ψ ((Mask.suffix p n).project z x.1,
                        fun w => x.2 (cat c n w.val)) := by
  haveI := hτ.1
  have hsm : StronglyMeasurable[MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance]
      ((initial τ)[F ∘ Prod.snd|MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance]) :=
    stronglyMeasurable_condExp
  obtain ⟨Ψ,hΨ,e⟩ := hsm.exists_eq_measurable_comp
  refine ⟨Ψ,hΨ.measurable,e,?_⟩
  intro p σ' hσ' z c
  haveI := hσ'.1
  let w₀ := (Mask.suffix p n).select z
  have hi : Integrable (F ∘ Prod.snd) (initial τ) := by
    obtain ⟨hf,C,hC,hb⟩ := hF
    exact BM.int ⟨hf.comp measurable_snd,C,hC,fun x => hb x.2⟩
  have h := hσ'.suffix_regression hτ hl co T (cat c n w₀) J hi
  rw [e] at h
  have restrict_eq (y : Cube ι K (p+n)) :
      (Mask.suffix p n).restrict (cat c n w₀) y = fun w => y (cat c n w) := by
    funext w
    simp only [Mask.restrict,suffix_insert,prefix_cat]
  simp only [Function.comp_def,Regression.row,Prod.map,Regression.observedRow,restrict_eq] at h
  have hp : MeasurePreserving Prod.fst (initial σ') σ' :=
    ⟨measurable_fst,Measure.fst_compProd σ' draw⟩
  have he := hσ'.on_atoms ((Mask.suffix p n).project_cont (cat c n w₀))
    ((Mask.suffix p n).project_cont z) (fun _ => by
      rw [Mask.project_atom co,Mask.project_atom co])
  filter_upwards [h,he.comp_tendsto hp.quasiMeasurePreserving.tendsto_ae] with x hx hy
  simp only [Function.comp_apply] at hy
  rw [hx,hy]

/-- Every test-family coding already used for the compact model has
the required translates. -/
def Regression.shiftAction {R : ℝ} {f : Tests ι X} (hb : ∀ j x, ‖f j x‖ ≤ R)
    (U : ι → Equiv.Perm X) : Action U (encode U hb) where
  act := shift
  cont := shift_cont
  one := by intro y; funext i h; simp [shift]
  equiv := enc_shift hb

end Dynamics.JointRotation.Join.Ordered
end
