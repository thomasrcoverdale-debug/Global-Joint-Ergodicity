import Dynamics.AdvanceExactGrouped
import Dynamics.NextProjection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# From exact tuples on conditional squares to fibre responses

The projection at a slot is defined from the regressions of functions
of the complement of that slot. The lines here are actual products
of unimodular partners, with no preferred phase.
-/

open Filter TopologicalSpace MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open scoped Classical InnerProduct InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {I J B K Y U Q : Type} [Fintype I] [MeasurableSpace Y]
  {ρ : Measure (I → Y)} {η : Measure Y} {i : I}

/-- Generators of the active space, before taking closed linear span. -/
def slotRegressions (h : MeasurePreserving (fun y : I → Y => y i) ρ η) :
    Set (Lp ℂ 2 η) :=
  {r | ∃ (w : Lp ℂ 2 ρ) (H : (I → Y) → ℂ), ⇑w =ᵐ[ρ] H ∧
    (∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) ∧ ((pull h)†) w = r}

/-- The off-marginal case only makes the operator field total. -/
def slotActive (ρ : Measure (I → Y)) (η : Measure Y) (i : I) :
    Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η :=
  if h : MeasurePreserving (fun y : I → Y => y i) ρ η then
    lineProj (slotRegressions h)
  else 0

/-- Each generator at the selected slot is a phase times a product of
one unimodular function on each remaining slot, almost surely. -/
def slotExact (ρ : Measure (I → Y)) (η : Measure Y) (i : I) : Set (Lp ℂ 2 η) :=
  {v | ∃ f : Y → ℂ, ⇑v =ᵐ[η] f ∧ Measurable f ∧ (∀ t, ‖f t‖ = 1) ∧
    FullTuple (X := fun _ : {j : I // j ≠ i} => Y) ρ
      (fun y j => y j.val) (fun y => f (y i))}

omit [Fintype I] in
theorem slotActive_projection (h : MeasurePreserving (fun y : I → Y => y i) ρ η) :
    (slotActive ρ η i)† = slotActive ρ η i ∧
    slotActive ρ η i ∘L slotActive ρ η i = slotActive ρ η i := by
  rw [slotActive, dif_pos h]
  constructor
  · simp only [lineProj, adjoint_comp, Submodule.adjoint_orthogonalProjection,
      Submodule.adjoint_subtypeL]
  · exact ContinuousLinearMap.ext fun u => lineProj_fixes _ (lineProj_range _ u)

omit [Fintype I] in
theorem slotActive_regression (h : MeasurePreserving (fun y : I → Y => y i) ρ η)
    (w : Lp ℂ 2 ρ) (hw : ∃ H : (I → Y) → ℂ, ⇑w =ᵐ[ρ] H ∧
      ∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) :
    slotActive ρ η i (((pull h)†) w) = ((pull h)†) w := by
  obtain ⟨H,eq,ind⟩ := hw
  rw [slotActive, dif_pos h]
  exact lineProj_fixes _ ((Submodule.span ℂ (slotRegressions h)).le_orthogonal_orthogonal
    (Submodule.subset_span ⟨w,H,eq,ind,rfl⟩))

/-- Exactness lets us recover the selected generator from the other
coordinates. Its regression is the original vector by isometry. -/
theorem slotActive_exact (h : MeasurePreserving (fun y : I → Y => y i) ρ η)
    (v : Lp ℂ 2 η) (hv : v ∈ slotExact ρ η i) : slotActive ρ η i v = v := by
  obtain ⟨f,ev,_,_,a,c,_,_,_,eq⟩ := hv
  have inv : ((pull h)†) (pull h v) = v := by
    apply ext_inner_right ℂ
    intro z
    rw [adjoint_inner_left]
    exact (Lp.compMeasurePreservingₗᵢ ℂ _ h).inner_map_map v z
  have reg := slotActive_regression h (pull h v)
    ⟨fun y => c * ∏ j, a j (y j.val), (Lp.coeFn_compMeasurePreserving v h).trans
      ((h.quasiMeasurePreserving.ae_eq_comp ev).trans eq), by
        intro y z e
        exact congrArg (c * ·) (prod_congr rfl (fun j _ => congrArg (a j) (e j.val j.property)))⟩
  rwa [inv] at reg

variable [MeasurableSpace Q] {ξ : Kernel Q (I → Y)} {σ : Measure Q}
  {χ : J → Y → ℂ} {P : J → Set B} {b : B}

/-- The comparison is between two independent parameters with the same
local law. Only the grouped spans on the pair and names for the actual
exact products are needed. No regression or fixed-space assumption
is imposed on the one-parameter laws. -/
theorem listedFibre_of_grouped [SecondCountableTopology (Lp ℂ 2 η)] {d : Q → B}
    (marg : ∀ᵐ q ∂σ, MeasurePreserving (fun y : I → Y => y i) (ξ q) η)
    (square : ∀ᵐ q ∂σ, ∀ᵐ r ∂σ, GroupedCommon
      (Set.range fun v => slotActive (ξ q) η i (slotActive (ξ r) η i v))
      (slotExact (ξ q) η i) (slotExact (ξ r) η i))
    (names : ∀ᵐ q ∂σ, ∀ v ∈ slotExact (ξ q) η i,
      ∃ j, d q ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[η] fun y => c * χ j y) :
    ∀ᵐ q ∂σ, ListedFibre (ξ q) η i χ P (d q) := by
  have full := grouped_full_lists (fun q => slotActive (ξ q) η i)
    (fun q => slotExact (ξ q) η i) (marg.mono fun _ h => slotActive_projection h)
    (marg.mono fun _ h => slotActive_exact h) square
  filter_upwards [marg,full,names] with q h hf hn
  exact ⟨h,_,_,slotActive_regression h,hf,hn⟩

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

section MeasurableRegression

variable [IsMarkovKernel ξ] [StandardBorelSpace Y] [Nonempty Y]

/-- Obtain a single Borel representative for the regression of a bounded
observable under every parameter. The construction uses disintegration
of the kernel with its selected coordinate adjoined. -/
theorem measurable_slot_regression (ξ : Kernel Q (I → Y)) [IsMarkovKernel ξ]
    (i : I) {H : (I → Y) → ℂ} (hH : BM H) :
    ∃ R : Q × Y → ℂ, Measurable R ∧
      ∀ (q : Q) (η : Measure Y) (h : MeasurePreserving (fun y : I → Y => y i) (ξ q) η),
        ⇑(((pull h)†) ((bounded_memLp_two (ρ := ξ q) hH).toLp H)) =ᵐ[η] fun y => R (q,y) := by
  let Z := fun y : I → Y => (y i,y)
  have hZ : Measurable Z := (measurable_pi_apply i).prodMk measurable_id
  let M := ξ.map Z
  let k := M.condKernel
  have dis : M.fst ⊗ₖ k = M := Kernel.disintegrate M M.condKernel
  let R := fun p => ∫ y, H y ∂k p
  have mR : Measurable R := (hH.1.stronglyMeasurable.integral_kernel (κ := k)).measurable
  refine ⟨R,mR,?_⟩
  intro q η h
  have marg : M.fst q = η := by
    unfold M Z
    rw [Kernel.fst_map_prod ξ (show Measurable (fun y : I → Y => y) from measurable_id),
      Kernel.map_apply ξ h.measurable,h.map_eq]
  haveI : IsProbabilityMeasure η := by rw [← h.map_eq]; exact isProbabilityMeasure_map h.aemeasurable
  have bR : BM (fun y => R (q,y)) := by
    obtain ⟨_,C,hC,bd⟩ := hH
    refine ⟨mR.comp (measurable_const.prodMk measurable_id),C,hC,fun y => ?_⟩
    simpa [R] using
      norm_integral_le_of_norm_le_const (μ := k (q,y)) (ae_of_all _ bd)
  let h₂ := bounded_memLp_two (ρ := ξ q) hH
  let r₂ := bounded_memLp_two (ρ := η) bR
  have eq : ((pull h)†) (h₂.toLp H) = r₂.toLp _ := by
    apply ext_inner_left ℂ
    intro v
    let F (p : Y × (I → Y)) := ⟪v p.1,H p.2⟫_ℂ
    have mF : Measurable F := by
      simp only [F,RCLike.inner_apply]
      exact (hH.1.comp measurable_snd).mul (Complex.conjCLE.continuous.measurable.comp
        ((Lp.stronglyMeasurable v).measurable.comp measurable_fst))
    have coe : (fun y => ⟪pull h v y,h₂.toLp H y⟫_ℂ) =ᵐ[ξ q] F ∘ Z := by
      filter_upwards [Lp.coeFn_compMeasurePreserving v h,h₂.coeFn_toLp] with y hv hy
      exact congrArg₂ (inner (𝕜 := ℂ)) hv hy
    have intF : Integrable F ((M.fst ⊗ₖ k) q) := by
      rw [dis,show M q = (ξ q).map Z from Kernel.map_apply ξ hZ q,
        integrable_map_measure mF.aestronglyMeasurable hZ.aemeasurable]
      exact (L2.integrable_inner (𝕜 := ℂ) (pull h v) (h₂.toLp H)).congr coe
    rw [adjoint_inner_right,L2.inner_def,L2.inner_def,integral_congr_ae coe]
    have first := integral_map (μ := ξ q) hZ.aemeasurable mF.aestronglyMeasurable
    rw [← show M q = (ξ q).map Z from Kernel.map_apply ξ hZ q,← dis] at first
    rw [Function.comp_def,← first, ProbabilityTheory.integral_compProd intF,marg]
    apply integral_congr_ae
    filter_upwards [r₂.coeFn_toLp] with y hy
    rw [hy]
    exact integral_inner (hH.int (μ := k (q,y))) (v y)
  rw [eq]
  exact r₂.coeFn_toLp

end MeasurableRegression

section Mixture

private def namedVector [IsProbabilityMeasure η] (hχ : ∀ j, BM (χ j)) (j : J) :
    Lp ℂ 2 η := (bounded_memLp_two (hχ j)).toLp (χ j)

private theorem namedVector_coe [IsProbabilityMeasure η] (hχ : ∀ j, BM (χ j)) (j : J) :
    ⇑(namedVector (η := η) hχ j) =ᵐ[η] χ j :=
  (bounded_memLp_two (ρ := η) (hχ j)).coeFn_toLp

private def offered (χ : J → Y → ℂ) (P : J → Set B) (b : B) (j : J) : Y → ℂ :=
  if b ∈ P j then χ j else fun _ => 0

private theorem bm_offered (hχ : ∀ j, BM (χ j)) (j : J) : BM (offered χ P b j) := by
  unfold offered
  split
  · exact hχ _
  · exact ⟨measurable_const,0,le_rfl,fun _ => by simp⟩

omit [Fintype I] in
private theorem ListedFibre.spanTest_of_regression [IsProbabilityMeasure η]
    (hl : ListedFibre ρ η i χ P b)
    (hχ : ∀ j, BM (χ j)) {R : Y → ℂ} {w : Lp ℂ 2 ρ}
    (ind : ∃ H : (I → Y) → ℂ, ⇑w =ᵐ[ρ] H ∧
      ∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z)
    (rep : ∀ h : MeasurePreserving (fun y : I → Y => y i) ρ η,
      ⇑(((pull h)†) w) =ᵐ[η] R) : spanTest η (offered χ P b) R := by
  obtain ⟨h,A,L,fix,full,names⟩ := hl
  let hc := bm_offered (P := P) (b := b) hχ
  let f := namedVector (η := η) hc
  apply (spanTest_iff (f := f) (namedVector_coe hc) (rep h)).mpr
  have le : Submodule.span ℂ L ≤ Submodule.span ℂ (Set.range f) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨j,hj,c,ec⟩ := names v hv
    have eq : v = c • f j := by
      apply Lp.ext
      have ef : ⇑(f j) =ᵐ[η] χ j := by
        simpa only [offered,if_pos hj] using namedVector_coe (η := η) hc j
      filter_upwards [ec,Lp.coeFn_smul c (f j),ef] with y e h' e'
      rw [e,h',Pi.smul_apply,smul_eq_mul,e']
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  exact Submodule.orthogonal_orthogonal_monotone le ((full _).mp (fix w ind))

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
  [MeasurableSpace U] [MeasurableSpace K] [Countable J]
  {κ : Kernel U Y} [IsMarkovKernel κ] {ν : Measure U} {π : Measure Q}
  {s : I → Kernel U Q} {e : I → Q → U} {x : Y → K} {g : I → J → Y → ℂ}
  {d : Q → B}

private def SlotTest (ρ : Measure (I → Y)) (i : I) (κ : Kernel U Y) (u : U)
    (χ : J → Y → ℂ) (P : J → Set B) (b : B) : Prop :=
  ∀ H : (I → Y) → ℂ, BM H →
    (∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) →
    ∀ v : Y → ℂ, MemLp v 2 (κ u) →
      (∀ j, b ∈ P j → lineCoefficient κ (χ j) v u = 0) →
      (∫ y, conj (H y) * v (y i) ∂ρ) = 0

omit [StandardBorelSpace Y] [Nonempty Y] [Countable J] [Fintype I] in
private theorem slotTest_of_span [IsProbabilityMeasure ρ] {u : U}
    (h : MeasurePreserving (fun y : I → Y => y i) ρ (κ u))
    (hg : ∀ j, BM (χ j))
    (full : ∀ (w : Lp ℂ 2 ρ) (H : (I → Y) → ℂ), BM H → ⇑w =ᵐ[ρ] H →
      (∀ y z, (∀ j, j ≠ i → y j = z j) → H y = H z) →
      ((pull h)†) w ∈ lineSpan (Set.range
        (namedVector (η := κ u) (bm_offered (P := P) (b := b) hg)))) :
    SlotTest ρ i κ u χ P b := by
  intro H hH ind v hv zero
  let f := namedVector (η := κ u) (bm_offered (P := P) (b := b) hg)
  let w := (bounded_memLp_two (ρ := ρ) hH).toLp H
  have ew : ⇑w =ᵐ[ρ] H := (bounded_memLp_two (ρ := ρ) hH).coeFn_toLp
  let r := ((pull h)†) w
  have hr : r ∈ lineSpan (Set.range f) := full w H hH ew ind
  let z := hv.toLp v
  have hz : z ∈ (Submodule.span ℂ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro l hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨j,rfl⟩ := hl
      rw [L2.inner_def]
      trans ∫ y, ⟪offered χ P b j y,v y⟫_ℂ ∂κ u
      · apply integral_congr_ae
        filter_upwards [namedVector_coe (η := κ u) (bm_offered (P := P) (b := b) hg) j,
          hv.coeFn_toLp] with y a a'
        exact congrArg₂ (inner (𝕜 := ℂ)) a a'
      by_cases hj : b ∈ P j
      · simpa only [offered,if_pos hj] using (show lineCoefficient κ (χ j) v u = 0 from zero j hj)
      · simp [offered,hj]
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,zero_add]
    | smul _ _ _ he => rw [inner_smul_left,he,mul_zero]
  have e0 : ⟪r,z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hr z hz)
  refine Eq.trans ?_ e0
  unfold r
  rw [adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  have ez : ⇑(pull h z) =ᵐ[ρ] fun y : I → Y => v (y i) := (hv.comp_measurePreserving h).coeFn_toLp
  filter_upwards [ew,ez] with y e₁ e₂
  simp only [e₁,e₂,RCLike.inner_apply,mul_comm]

/-- Take a single exceptional set for every bounded test of the
complement. This is needed before selecting a global label. -/
private theorem ae_slotTest
    (hg : ∀ j, BM (χ j)) (profiles : ∀ j, MeasurableSet {q | d q ∈ P j})
    {r : Kernel U Q} (mix : π = r ∘ₘ ν)
    (marg : ∀ᵐ q ∂π, MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ (e i q)))
    (lists : ∀ᵐ t ∂ν, ∀ᵐ q ∂r t, ListedFibre (ξ q) (κ (e i q)) i χ P (d q)) :
    ∀ᵐ q ∂π, SlotTest (ξ q) i κ (e i q) χ P (d q) := by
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
  let G (j : J) (p : Q × Y) := offered χ P (d p.1) j p.2
  have hG (j : J) : Measurable (G j) := by
    have eq : G j = fun p => if d p.1 ∈ P j then χ j p.2 else 0 := by
      funext p
      by_cases h : d p.1 ∈ P j <;> simp [G,offered,h]
    rw [eq]
    exact Measurable.ite (measurable_fst (profiles j)) ((hg j).1.comp measurable_snd) measurable_const
  let m := ξ.map (fun y => y i)
  let V (q) := lineSpan (Set.range (namedVector (η := κ (e i q))
    (bm_offered (P := P) (b := d q) hg)))
  have tests (a : D) : ∀ᵐ q ∂π,
      ∀ h : MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ (e i q)),
        ((pull h)†) ((bounded_memLp_two (ρ := ξ q) (hH a)).toLp _) ∈ V q := by
    obtain ⟨R,hR,rep⟩ := measurable_slot_regression ξ i (hH a)
    have good : ∀ᵐ q ∂π, spanTest (m q) (offered χ P (d q)) (fun y => R (q,y)) := by
      rw [mix,Measure.comp_eq_comp_const_apply]
      apply Kernel.ae_comp_of_ae_ae (measurable_spanTest m hG hR)
      change ∀ᵐ t ∂ν, ∀ᵐ q ∂r t, spanTest (m q) (offered χ P (d q)) (fun y => R (q,y))
      filter_upwards [lists,fibre_transfer mix marg] with t hl hm
      filter_upwards [hl,hm] with q hq h
      rw [show m q = κ (e i q) by unfold m; rw [Kernel.map_apply ξ h.measurable,h.map_eq]]
      apply hq.spanTest_of_regression hg _ (rep q (κ (e i q)))
      refine ⟨H a,(bounded_memLp_two (ρ := ξ q) (hH a)).coeFn_toLp,?_⟩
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
    rw [show m q = κ (e i q) by unfold m; rw [Kernel.map_apply ξ h.measurable,h.map_eq]] at hq
    exact (spanTest_iff (namedVector_coe (bm_offered (P := P) (b := d q) hg))
      (rep q _ h)).mp hq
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
  apply slotTest_of_span h hg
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

/- Once the common conull set is available the tensor test can depend
on the selected global. -/
omit [StandardBorelSpace Y] [Nonempty Y] [Countable J] [IsMarkovKernel κ] [IsMarkovKernel ξ] in
private theorem response_of_slotTests (hx : Measurable x)
    (ht : ∀ i, ∀ᵐ q ∂π, SlotTest (ξ q) i κ (e i q) (g i) P b) :
    FibreResponse π ξ e κ x g P b := by
  intro i F hF
  let H (y : I → Y) := conj (∏ j ∈ univ.erase i, F j (x (y j)))
  have hH : BM H := by
    choose C hc hb using fun j => (hF j).2
    refine ⟨Complex.conjCLE.continuous.measurable.comp ((univ.erase i).measurable_prod
      fun j _ => (hF j).1.comp (hx.comp (measurable_pi_apply j))), ∏ j ∈ univ.erase i, C j,
      prod_nonneg (fun j _ => hc j),fun y => ?_⟩
    unfold H
    rw [RCLike.norm_conj,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j _)
  have ind (y z : I → Y) (eq : ∀ j, j ≠ i → y j = z j) : H y = H z := by
    apply congrArg (conj : ℂ → ℂ)
    exact prod_congr rfl fun j hj => by rw [eq j (mem_erase.mp hj).1]
  filter_upwards [ht i] with q hq
  simpa only [H,starRingEnd_self_apply] using hq H hH ind

private theorem tests_of_grouped_squares
    (hg : ∀ i j, BM (g i j)) (profiles : ∀ j, MeasurableSet {q | d q ∈ P j})
    (mix : ∀ i, π = s i ∘ₘ ν)
    (read : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, e i q = t)
    (marg : ∀ i, ∀ᵐ q ∂π, MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ (e i q)))
    (square : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, ∀ᵐ r ∂s i t, GroupedCommon
      (Set.range fun v => slotActive (ξ q) (κ t) i (slotActive (ξ r) (κ t) i v))
      (slotExact (ξ q) (κ t) i) (slotExact (ξ r) (κ t) i))
    (names : ∀ i, ∀ᵐ q ∂π, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      ∃ j, d q ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun y => c * g i j y) :
    ∀ i, ∀ᵐ q ∂π, SlotTest (ξ q) i κ (e i q) (g i) P (d q) := by
  intro i
  apply ae_slotTest (hg i) profiles (mix i) (marg i)
  filter_upwards [read i,fibre_transfer (mix i) (marg i),square i,
    fibre_transfer (mix i) (names i)] with t hr hm hs hn
  have m : ∀ᵐ q ∂s i t, MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ t) := by
    filter_upwards [hr,hm] with q r h
    rwa [r] at h
  have n : ∀ᵐ q ∂s i t, ∀ v ∈ slotExact (ξ q) (κ t) i,
      ∃ j, d q ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[κ t] fun y => c * g i j y := by
    filter_upwards [hr,hn] with q r h
    rwa [r] at h
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  filter_upwards [hr,listedFibre_of_grouped (d := d) m hs n] with q r h
  rwa [r]

/-- Conditional squares of independently redrawn parameters suffice for
the fibre hypothesis used by the retained-coordinate argument. -/
theorem fibreResponse_of_grouped_squares
    (hx : Measurable x) (hg : ∀ i j, BM (g i j))
    (mix : ∀ i, π = s i ∘ₘ ν)
    (read : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, e i q = t)
    (marg : ∀ i, ∀ᵐ q ∂π, MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ (e i q)))
    (square : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, ∀ᵐ r ∂s i t, GroupedCommon
      (Set.range fun v => slotActive (ξ q) (κ t) i (slotActive (ξ r) (κ t) i v))
      (slotExact (ξ q) (κ t) i) (slotExact (ξ r) (κ t) i))
    (names : ∀ i, ∀ᵐ q ∂π, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      ∃ j, b ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun y => c * g i j y) :
    FibreResponse π ξ e κ x g P b := by
  apply response_of_slotTests hx
  exact tests_of_grouped_squares (d := fun _ => b) hg
    (fun j => by by_cases h : b ∈ P j <;> simp [h]) mix read marg square names

/-- The comparisons are taken under the full mixed parameter law.
A single conull set of global labels works for every tensor test.
In particular, two independently redrawn parameters never have to
share their global label. -/
theorem fibreResponse_of_mixed_squares [MeasurableSpace B]
    {β : Measure B} {p : Kernel B Q}
    (tag : ∀ᵐ b ∂β, ∀ᵐ q ∂p b, d q = b)
    (hd : Measurable d) (hP : ∀ j, MeasurableSet (P j))
    (hx : Measurable x) (hg : ∀ i j, BM (g i j))
    (mix : ∀ i, p ∘ₘ β = s i ∘ₘ ν)
    (read : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, e i q = t)
    (marg : ∀ i, ∀ᵐ q ∂p ∘ₘ β, MeasurePreserving (fun y : I → Y => y i) (ξ q) (κ (e i q)))
    (square : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ q ∂s i t, ∀ᵐ r ∂s i t, GroupedCommon
      (Set.range fun v => slotActive (ξ q) (κ t) i (slotActive (ξ r) (κ t) i v))
      (slotExact (ξ q) (κ t) i) (slotExact (ξ r) (κ t) i))
    (names : ∀ i, ∀ᵐ q ∂p ∘ₘ β, ∀ v ∈ slotExact (ξ q) (κ (e i q)) i,
      ∃ j, d q ∈ P j ∧ ∃ c : ℂ, ⇑v =ᵐ[κ (e i q)] fun y => c * g i j y) :
    ∀ᵐ b ∂β, FibreResponse (p b) ξ e κ x g P b := by
  have ht := tests_of_grouped_squares (P := P) (d := d) hg
    (fun j => hd (hP j)) mix read marg square names
  filter_upwards [tag,ae_all_iff.mpr (fun i => fibre_transfer rfl (ht i))] with b hb h
  apply response_of_slotTests hx
  intro i
  filter_upwards [h i,hb] with q hq eq
  rwa [eq] at hq

end Mixture
end Dynamics.JointRotation.Join
