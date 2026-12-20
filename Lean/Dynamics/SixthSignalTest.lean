import Dynamics.SixthDiagonalSpan

/-! # Measurable span tests for a dictionary varying with the full parameter

The approximation and density lemmas adapt the private tools of FourthLines.
Here the comparison basis can vary with q. This allows the response to be
proved before choosing the earlier base or the local names. -/
open Filter TopologicalSpace MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.SignalTest
open Plane Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {I J B K Y U Q : Type} [Fintype I] [MeasurableSpace Y]
  {ρ : Measure (I → Y)} {η : Measure Y} {i : I}
variable [MeasurableSpace Q] {ξ : Kernel Q (I → Y)} {σ : Measure Q}
  {χ : J → Y → ℂ} {P : J → Set B} {b : B}
section Coding

/-! A countable family of tests for membership in a closed span. This
allows passage from iterated almost-everywhere statements to the mixture
without any measurability assertion about the witnesses on a square. -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def approxSum (f : J → H) (l : List (J × ℕ)) : H :=
  (l.map (fun p => denseSeq ℂ p.2 • f p.1)).sum

private theorem closure_approxSum [CompleteSpace H] (f : J → H) :
    closure (Set.range (approxSum f)) = (lineSpan (Set.range f) : Set H) := by
  let S := Set.range (approxSum f)
  let V := Submodule.span ℂ (Set.range f)
  rw [lineSpan,Submodule.orthogonal_orthogonal_eq_closure]
  have incl : S ⊆ (V : Set H) := by
    rintro _ ⟨l,rfl⟩
    induction l with
    | nil => exact V.zero_mem
    | cons a l ih =>
      simp only [approxSum,List.map_cons,List.sum_cons]
      exact V.add_mem (V.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)) ih
  refine Set.Subset.antisymm (closure_mono incl) (closure_minimal ?_ isClosed_closure)
  have add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro _ ⟨l,rfl⟩ _ ⟨k,rfl⟩
    exact ⟨l ++ k,by simp [approxSum]⟩
  intro x hx
  have claim : ∀ c : ℂ, c • x ∈ closure S := by
    change x ∈ Submodule.span ℂ (Set.range f) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      intro c
      obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℂ c)
      refine isClosed_closure.mem_of_tendsto (hlim.smul (tendsto_const_nhds (x := f j)))
        (Eventually.of_forall fun n => subset_closure ?_)
      obtain ⟨k,hk⟩ := ha n
      exact ⟨[(j,k)],by simp [approxSum,hk]⟩
    | zero =>
      intro c
      rw [smul_zero]
      exact subset_closure ⟨[],rfl⟩
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add]
      exact map_mem_closure₂ (f := (· + ·)) continuous_add (hx c) (hy c) add
    | smul c x _ hx =>
      intro d
      rw [smul_smul]
      exact hx _
  simpa only [one_smul] using claim 1

private def approxFun (g : J → Y → ℂ) (l : List (J × ℕ)) (y : Y) : ℂ :=
  approxSum (fun j => g j y) l

private theorem approxFun_meas (hg : ∀ j, Measurable (χ j)) (l : List (J × ℕ)) :
    Measurable (approxFun χ l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_const.mul (hg a.1)).add ih

private theorem approxSum_coe {f : J → Lp ℂ 2 η} (hf : ∀ j, ⇑(f j) =ᵐ[η] χ j)
    (l : List (J × ℕ)) : ⇑(approxSum f l) =ᵐ[η] approxFun χ l := by
  induction l with
  | nil => exact Lp.coeFn_zero ℂ 2 η
  | cons a l ih =>
    have add := Lp.coeFn_add (denseSeq ℂ a.2 • f a.1) (approxSum f l)
    filter_upwards [add,Lp.coeFn_smul (denseSeq ℂ a.2) (f a.1),hf a.1,ih] with y h e e' e''
    change (denseSeq ℂ a.2 • f a.1 + approxSum f l : Lp ℂ 2 η) y = _
    rw [h,Pi.add_apply,e,Pi.smul_apply,e',e'']
    rfl

private def spanTest (η : Measure Y) (g : J → Y → ℂ) (R : Y → ℂ) : Prop :=
  ∀ n : ℕ, ∃ l : List (J × ℕ),
    ‖∫ y, ⟪R y - approxFun g l y, R y - approxFun g l y⟫_ℂ ∂η‖ < (1 / (n + 1 : ℝ)) ^ 2

private theorem spanTest_iff {f : J → Lp ℂ 2 η} {r : Lp ℂ 2 η} {R : Y → ℂ}
    (hf : ∀ j, ⇑(f j) =ᵐ[η] χ j) (hr : ⇑r =ᵐ[η] R) :
    spanTest η χ R ↔ r ∈ lineSpan (Set.range f) := by
  have dist_sq (l : List (J × ℕ)) : ‖∫ y, ⟪R y - approxFun χ l y,
      R y - approxFun χ l y⟫_ℂ ∂η‖ = dist r (approxSum f l) ^ 2 := by
    trans ‖⟪r - approxSum f l, r - approxSum f l⟫_ℂ‖
    · rw [L2.inner_def]
      apply congrArg norm
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub r (approxSum f l),hr,approxSum_coe hf l] with y h e e'
      rw [h,Pi.sub_apply,e,e']
    rw [dist_eq_norm,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  change spanTest η χ R ↔ r ∈ (lineSpan (Set.range f) : Set _)
  rw [← closure_approxSum,Metric.mem_closure_iff]
  unfold spanTest
  simp_rw [dist_sq]
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨l,hl⟩ := h n
    exact ⟨_,⟨l,rfl⟩,lt_of_pow_lt_pow_left₀ 2 hε.le (hl.trans
      (pow_lt_pow_left₀ hn (by positivity) (by norm_num)))⟩
  · intro h n
    obtain ⟨_,⟨l,rfl⟩,hl⟩ := h (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨l,pow_lt_pow_left₀ hl dist_nonneg (by norm_num)⟩

private theorem measurable_spanTest [Countable J] (m : Kernel Q Y) [IsFiniteKernel m]
    {G : J → Q × Y → ℂ} (hg : ∀ j, Measurable (G j)) {R : Q × Y → ℂ} (hR : Measurable R) :
    MeasurableSet {q | spanTest (m q) (fun j y => G j (q,y)) (fun y => R (q,y))} := by
  unfold spanTest
  simp only [Set.setOf_forall,Set.setOf_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun l => ?_
  let F (p : Q × Y) := R p - approxFun G l p
  have hm : Measurable F := hR.sub (approxFun_meas hg l)
  have hi : Measurable fun p => ⟪F p,F p⟫_ℂ := by
    simp only [RCLike.inner_apply]
    exact hm.mul (Complex.conjCLE.continuous.measurable.comp hm)
  exact measurableSet_lt (hi.stronglyMeasurable.integral_kernel_prod_right'
    (κ := m)).measurable.norm measurable_const

end Coding
private def namedVector [IsProbabilityMeasure η] (hχ : ∀ j, BM (χ j)) (j : J) :
    Lp ℂ 2 η := (bounded_memLp_two (hχ j)).toLp (χ j)

private theorem namedVector_coe [IsProbabilityMeasure η] (hχ : ∀ j, BM (χ j)) (j : J) :
    ⇑(namedVector (η := η) hχ j) =ᵐ[η] χ j :=
  (bounded_memLp_two (ρ := η) (hχ j)).coeFn_toLp
open MeasurableSpace

/-- Indicator tests from one countable algebra suffice simultaneously
for every probability law of the complementary coordinates. -/
private theorem closed_of_algebra {Z H : Type} [m : MeasurableSpace Z]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {δ : Measure Z} [IsProbabilityMeasure δ]
    {D : Set (Set Z)} (alg : IsSetAlgebra D) (gen : m = MeasurableSpace.generateFrom D)
    (A : Lp ℂ 2 δ →L[ℂ] H) (V : Submodule ℂ H) (closed : IsClosed (V : Set H))
    (test : ∀ t ∈ D, ∀ w : Lp ℂ 2 δ,
      ⇑w =ᵐ[δ] t.indicator (fun _ => (1 : ℂ)) → A w ∈ V) :
    ∀ w, A w ∈ V := by
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite δ alg gen
  have cl : IsClosed {w | A w ∈ V} := closed.preimage A.continuous
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  intro w
  refine Lp.induction (p := 2) (μ := δ) (E := ℂ) (by norm_num)
    (fun x => A x ∈ V) ?_ ?_ cl w
  · intro c t ht hδ
    change A (indicatorConstLp 2 ht hδ.ne c) ∈ V
    apply closure_minimal _ cl (hd.indicatorConstLp_subset_closure 2 c ⟨t,ht,hδ.ne,rfl⟩)
    rintro _ ⟨s,hs,hμ,rfl⟩
    let z := indicatorConstLp 2 (hd.measurable s hs) hμ (1 : ℂ)
    have e : indicatorConstLp 2 (hd.measurable s hs) hμ c = c • z := by
      apply Lp.ext
      have hc : ⇑(indicatorConstLp 2 (hd.measurable s hs) hμ c) =ᵐ[δ]
          s.indicator (fun _ => c) := indicatorConstLp_coeFn
      have hz : ⇑z =ᵐ[δ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
      filter_upwards [hc,hz,Lp.coeFn_smul c z] with x h₁ h₂ h₃
      rw [h₁,h₃,Pi.smul_apply,h₂]
      by_cases h : x ∈ s <;> simp [h]
    change A _ ∈ V
    rw [e,map_smul]
    exact V.smul_mem c (test s hs z indicatorConstLp_coeFn)
  · intro x y _ _ _ hx hy
    rw [map_add]
    exact V.add_mem hx hy

variable [IsMarkovKernel ξ] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace U] [Countable J] {π : Measure Q} {ν : Measure U}

omit [Fintype I] [StandardBorelSpace Y] [Nonempty Y] [Countable J] in
def CompleteTests (ρ : Measure (I → Y)) (m : Measure Y) (i : I) (g : J → Y → ℂ)
    [IsProbabilityMeasure m] (hg : ∀ j, BM (g j)) : Prop :=
  ∃ h : MeasurePreserving (fun y : I → Y => y i) ρ m,
    ∀ (w : Lp ℂ 2 ρ) (H : (I → Y) → ℂ), BM H → ⇑w =ᵐ[ρ] H →
      (∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) →
      ((pull h)†) w ∈ lineSpan (Set.range (namedVector (η := m) hg))

theorem assemble
    (G : Q → J → Y → ℂ) (hG : ∀ j, Measurable (fun p : Q × Y => G p.1 j p.2))
    (hg : ∀ q j, BM (G q j)) {r : Kernel U Q} (mix : π = r ∘ₘ ν)
    {m : Kernel Q Y} [IsMarkovKernel m]
    (marg : ∀ᵐ q ∂π, MeasurePreserving (fun y : I → Y => y i) (ξ q) (m q))
    (lists : ∀ᵐ t ∂ν, ∀ᵐ q ∂r t, CompleteTests (ξ q) (m q) i (G q) (hg q)) :
    ∀ᵐ q ∂π, CompleteTests (ξ q) (m q) i (G q) (hg q) := by
  let D := generateSetAlgebra (countableGeneratingSet (I → Y))
  have gen : inferInstanceAs (MeasurableSpace (I → Y)) = MeasurableSpace.generateFrom D := by
    unfold D
    rw [generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
  letI : Countable D :=
    (countable_generateSetAlgebra (countable_countableGeneratingSet (α := I → Y))).to_subtype
  let eraseAt := fun y : I → Y => Function.update y i (Classical.arbitrary Y)
  have me : Measurable eraseAt := measurable_update_left
  let H (a : D) (y : I → Y) := a.val.indicator (fun _ => (1 : ℂ)) (eraseAt y)
  have hH (a : D) : BM (H a) := by
    have ma : MeasurableSet a.val := (le_of_eq gen.symm) a.val
      (measurableSet_generateFrom a.property)
    refine ⟨(measurable_const.indicator ma).comp me,1,zero_le_one,fun y => ?_⟩
    by_cases h : eraseAt y ∈ a.val <;> simp [H,h]
  let V (q) := lineSpan (Set.range (namedVector (η := m q) (hg q)))
  have tests (a : D) : ∀ᵐ q ∂π,
      ∀ h : MeasurePreserving (fun y : I → Y => y i) (ξ q) (m q),
        ((pull h)†) ((bounded_memLp_two (ρ := ξ q) (hH a)).toLp _) ∈ V q := by
    obtain ⟨R,hR,rep⟩ := measurable_slot_regression ξ i (hH a)
    have good : ∀ᵐ q ∂π, spanTest (m q) (G q) (fun y => R (q,y)) := by
      rw [mix,Measure.comp_eq_comp_const_apply]
      apply Kernel.ae_comp_of_ae_ae (measurable_spanTest m (G := fun j p => G p.1 j p.2) hG hR)
      change ∀ᵐ t ∂ν, ∀ᵐ q ∂r t, spanTest (m q) (G q) (fun y => R (q,y))
      filter_upwards [lists,fibre_transfer mix marg] with t hl hm
      filter_upwards [hl,hm] with q hq h
      apply (spanTest_iff (namedVector_coe (η := m q) (hg q)) (rep q _ h)).mpr
      obtain ⟨_,full⟩ := hq
      refine full _ (H a) (hH a) (bounded_memLp_two (ρ := ξ q) (hH a)).coeFn_toLp ?_
      intro y z eq
      have ee : eraseAt y = eraseAt z := by
        funext j
        by_cases h' : j = i
        · simp [eraseAt,h']
        · simp [eraseAt,Function.update_of_ne h',eq j h']
      unfold H
      rw [ee]
    filter_upwards [good] with q hq
    intro h
    exact (spanTest_iff (namedVector_coe (hg q)) (rep q _ h)).mp hq
  filter_upwards [ae_all_iff.mpr tests,marg] with q ht h
  let δ := (ξ q).map eraseAt
  haveI : IsProbabilityMeasure δ := isProbabilityMeasure_map me.aemeasurable
  have he : MeasurePreserving eraseAt (ξ q) δ := ⟨me,rfl⟩
  have all : ∀ w, ((pull h)†) (pull he w) ∈ V q := by
    apply closed_of_algebra isSetAlgebra_generateSetAlgebra gen
      (((pull h)†) ∘L pull he) (V q) (Submodule.isClosed_orthogonal _)
    intro a ha w ew
    let t : D := ⟨a,ha⟩
    have ep : pull he w = (bounded_memLp_two (ρ := ξ q) (hH t)).toLp _ := by
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving w he).trans
        ((he.quasiMeasurePreserving.ae_eq_comp ew).trans
          (bounded_memLp_two (ρ := ξ q) (hH t)).coeFn_toLp.symm)
    rw [comp_apply,ep]
    exact ht t h
  refine ⟨h,?_⟩
  intro w F hF ew ind
  let v := (bounded_memLp_two (ρ := δ) hF).toLp F
  have ev : ⇑v =ᵐ[δ] F := (bounded_memLp_two (ρ := δ) hF).coeFn_toLp
  have ep : pull he v = w := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v he).trans
      ((he.quasiMeasurePreserving.ae_eq_comp ev).trans (EventuallyEq.trans ?_ ew.symm))
    exact ae_of_all _ fun y => ind _ _ fun j hj => Function.update_of_ne hj _ _
  rw [← ep]
  exact all v

end Dynamics.JointRotation.Join.SignalTest
