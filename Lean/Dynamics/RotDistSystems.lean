import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Dynamics.JRotationBM
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod

-- Source module Dynamics.RotDistSlices
section
/-! # Compactness of the projected orbit of a relative module
Let A_b be projection onto the centred second-coordinate functions
after multiplication by a uniformly bounded first-coordinate function b.
Product on the coefficient factor and the second coordinate makes
A_b A_c* scalar. This alone forces compactness for every fixed vector.
The Hilbert spaces need no countable bases. -/
open Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal
variable {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

variable {B : Type}

omit [InnerProductSpace ℂ Y] [CompleteSpace Y] in
theorem approx_range {f : B → Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : B → Y, TotallyBounded (Set.range g) ∧
      ∀ b, dist (f b) (g b) < ε) :
    TotallyBounded (Set.range f) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨g,hg,hg'⟩ := h (ε/2) (half_pos he)
  obtain ⟨t,ht,hsub⟩ := Metric.totallyBounded_iff.mp hg (ε/2) (half_pos he)
  refine ⟨t,ht,?_⟩
  rintro _ ⟨b,rfl⟩
  obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (hsub (Set.mem_range_self b))
  refine Set.mem_iUnion₂.mpr ⟨z,hz,?_⟩
  exact (dist_triangle (f b) (g b) z).trans_lt
    ((add_lt_add (hg' b) (Metric.mem_ball.mp hd)).trans_eq (add_halves ε))

omit [InnerProductSpace ℂ Y] in
theorem compact_add {f g : B → Y} (hf : TotallyBounded (Set.range f))
    (hg : TotallyBounded (Set.range g)) :
    TotallyBounded (Set.range (fun b => f b + g b)) := by
  have cf := isCompact_of_totallyBounded_isClosed hf.closure isClosed_closure
  have cg := isCompact_of_totallyBounded_isClosed hg.closure isClosed_closure
  have cc := (cf.prod cg).image (f := fun v : Y × Y => v.1 + v.2) (continuous_fst.add continuous_snd)
  apply cc.totallyBounded.subset
  rintro _ ⟨b,rfl⟩
  exact ⟨(f b,g b),⟨subset_closure (Set.mem_range_self _),subset_closure (Set.mem_range_self _)⟩,rfl⟩

omit [InnerProductSpace ℂ Y] in
theorem compact_sum {I : Type} (f : I → B → Y) (s : Finset I)
    (h : ∀ i, TotallyBounded (Set.range (f i))) :
    TotallyBounded (Set.range (fun b => ∑ i ∈ s, f i b)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Set.finite_singleton 0).totallyBounded.subset (Set.range_subset_iff.mpr fun _ => Set.mem_singleton _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact compact_add (h i) ih

/-- A testable form of product independence on the multiplicative
coefficients. Only pair products of the coefficients are used. -/
def ScalarPairs (A : B → H →L[ℂ] Y) : Prop :=
  ∀ b c, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y, A b (adjoint (A c) y) = z • y

theorem compact_slices (A : B → H →L[ℂ] Y) (ha : ∀ b, ‖A b‖ ≤ 1)
    (hp : ScalarPairs A) (x : H) :
    TotallyBounded (Set.range fun b => A b x) := by
  let G := {v : H | ∃ c y, adjoint (A c) y = v}
  let S := Submodule.span ℂ G
  have span (v : H) (hv : v ∈ S) : TotallyBounded (Set.range fun b => A b v) := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c,y,rfl⟩ := hv
      have cc := (isCompact_closedBall (0:ℂ) 1).image
        (f := fun z => z • y) (continuous_id.smul continuous_const)
      apply cc.totallyBounded.subset
      rintro _ ⟨b,rfl⟩
      obtain ⟨z,hz,he⟩ := hp b c
      exact ⟨z,by simpa [Metric.mem_closedBall] using hz,(he y).symm⟩
    | zero =>
      simp only [map_zero]
      exact (Set.finite_singleton 0).totallyBounded.subset (Set.range_subset_iff.mpr fun _ => Set.mem_singleton _)
    | add v w _ _ h k =>
      simp only [map_add]
      exact compact_add h k
    | smul a v _ h =>
      simp only [map_smul]
      have c := isCompact_of_totallyBounded_isClosed h.closure isClosed_closure
      apply (c.image (f := fun y => a • y) (continuous_const.smul continuous_id)).totallyBounded.subset
      rintro _ ⟨b,rfl⟩
      exact ⟨A b v,subset_closure (Set.mem_range_self _),rfl⟩
  let M := S.topologicalClosure
  letI : CompleteSpace M := S.isClosed_topologicalClosure.completeSpace_coe
  let p : M := M.orthogonalProjection x
  have eq (b : B) : A b x = A b p := by
    have hs : x - p.val ∈ Mᗮ := Submodule.sub_orthogonalProjection_mem_orthogonal x
    have hv : adjoint (A b) (A b (x - p.val)) ∈ M :=
      S.le_topologicalClosure (Submodule.subset_span ⟨b,_,rfl⟩)
    have h := (Submodule.mem_orthogonal _ _).mp hs _ hv
    rw [adjoint_inner_left,inner_self_eq_zero] at h
    simpa only [map_sub,sub_eq_zero] using h
  apply approx_range
  intro ε he
  have hp' : p.val ∈ closure (S : Set H) := p.property
  obtain ⟨v,hv,hε⟩ := Metric.mem_closure_iff.mp hp' ε he
  refine ⟨_,span v hv,fun b => ?_⟩
  rw [eq,dist_eq_norm,← map_sub]
  have h := (A b).le_of_opNorm_le (ha b) (p.val - v)
  rw [one_mul,← dist_eq_norm] at h
  exact h.trans_lt hε
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistProduct
section
/-! # Relative compactness transfers through a joining
Use the centred second-coordinate space Y. The intertwiner Q is the
projection of first-coordinate observables to Y. Only the product test
on the two compact parts is used below. No ergodicity of Y is required. -/
open Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal
variable {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

variable {U : ℤ → H ≃ₗᵢ[ℂ] H} {V : ℤ → Y ≃ₗᵢ[ℂ] Y} {Q : H →L[ℂ] Y}

def CompactOrbit (U : ℤ → H ≃ₗᵢ[ℂ] H) (x : H) : Prop :=
  TotallyBounded (Set.range fun n => U n x)

def Intertwines (U : ℤ → H ≃ₗᵢ[ℂ] H) (V : ℤ → Y ≃ₗᵢ[ℂ] Y) (Q : H →L[ℂ] Y) : Prop :=
  ∀ n x, Q (U n x) = V n (Q x)

def ProductOnCompact (U : ℤ → H ≃ₗᵢ[ℂ] H) (V : ℤ → Y ≃ₗᵢ[ℂ] Y)
    (Q : H →L[ℂ] Y) : Prop :=
  ∀ x y, CompactOrbit U x → CompactOrbit V y → ⟪Q x,y⟫_ℂ = 0

omit [CompleteSpace H] [CompleteSpace Y] in
theorem Intertwines.maps (h : Intertwines U V Q) {x : H} (hx : CompactOrbit U x) :
    CompactOrbit V (Q x) := by
  unfold CompactOrbit at *
  unfold Intertwines at h
  simp_rw [← h]
  rw [show (fun n => Q (U n x)) = Q ∘ (fun n => U n x) from rfl, Set.range_comp]
  exact hx.image Q.uniformContinuous

theorem Intertwines.reverse (h : Intertwines U V Q) : Intertwines V U (adjoint Q) := by
  intro n y
  apply ext_inner_right ℂ
  intro x
  obtain ⟨w,rfl⟩ := (U n).surjective x
  rw [adjoint_inner_left,h,(U n).inner_map_map,(V n).inner_map_map,adjoint_inner_left]

theorem compact_image_zero (h : Intertwines U V Q) (hp : ProductOnCompact U V Q)
    {x : H} (hx : CompactOrbit V (Q x)) : Q x = 0 := by
  have hz := hp _ _ (h.reverse.maps hx) hx
  rw [← adjoint_inner_right,inner_self_eq_zero] at hz
  have he : ⟪Q x,Q x⟫_ℂ = 0 := by rw [← adjoint_inner_right,hz,inner_zero_right]
  exact inner_self_eq_zero.mp he

variable {B W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Row coefficients on the lower factor. For the usual multiplier
model, p b c is the product of the two coefficients with conjugation,
a b c its mean, and w the centred product of second-coordinate tests.
The test space may be restricted to a dense bounded subspace. -/
def Coefficients (Q : H →L[ℂ] Y) (A : B → W →L[ℂ] Y) (p : B → B → H) : Prop :=
  ∃ (D : Set Y) (a : B → B → ℂ), Dense D ∧ (∀ b c, ‖a b c‖ ≤ 1) ∧
    ∀ y ∈ D, ∀ z ∈ D, ∃ w : Y, ∀ b c,
      ⟪adjoint (A b) y, adjoint (A c) z⟫_ℂ =
        ⟪w,Q (p b c)⟫_ℂ + a b c * ⟪y,z⟫_ℂ

omit [CompleteSpace H] in
theorem scalar_of_coefficients {A : B → W →L[ℂ] Y} {p : B → B → H}
    (h : Coefficients Q A p) (hp : ∀ b c, Q (p b c) = 0) : ScalarPairs A := by
  obtain ⟨D,a,hd,ha,hh⟩ := h
  intro b c
  refine ⟨a b c,ha b c,fun z => ?_⟩
  have eq : D ⊆ {v | A b (adjoint (A c) v) = a b c • v} := by
    intro v hv
    apply ext_inner_left ℂ
    intro u
    have he : D ⊆ {t | ⟪t,A b (adjoint (A c) v)⟫_ℂ = ⟪t,a b c • v⟫_ℂ} := by
      intro t ht
      obtain ⟨w,hw⟩ := hh t ht v hv
      simpa only [hp,inner_zero_right,zero_add,adjoint_inner_left,inner_smul_right] using hw b c
    exact closure_minimal he (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (hd u)
  exact closure_minimal eq (isClosed_eq ((A b).continuous.comp (adjoint (A c)).continuous)
    (continuous_const.smul continuous_id)) (hd z)
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistTower
section
/-! # Disjointness up an arbitrary tower of relative finite modules
The base consists of compact-orbit vectors. A successor adds a finite
module whose coefficients are in the preceding factor. A limit takes
the closed linear span of any family of earlier vectors. -/
open Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal
variable {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

variable {U : ℤ → H ≃ₗᵢ[ℂ] H} {V : ℤ → Y ≃ₗᵢ[ℂ] Y} {Q : H →L[ℂ] Y}
  {B W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace H] in
/-- Transfer of a single finite module with arbitrarily varying
bounded coefficients. -/
theorem module_compact {A : B → W →L[ℂ] Y} {p : B → B → H}
    (h : Coefficients Q A p) (hp : ∀ b c, Q (p b c) = 0) (bound : ∀ b, ‖A b‖ ≤ 1)
    {m : ℕ} (v : Fin m → W) (b : ℤ → Fin m → B) :
    TotallyBounded (Set.range fun n => ∑ i, A (b n i) (v i)) := by
  apply compact_sum (fun i n => A (b n i) (v i)) Finset.univ
  intro i
  apply (compact_slices A bound (scalar_of_coefficients h hp) (v i)).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨b n i,rfl⟩

/-- A Hilbert-space tower. The coefficient identity records the
multiplication of observables on the two sides of the joining. -/
inductive Tower (U : ℤ → H ≃ₗᵢ[ℂ] H) (Q : H →L[ℂ] Y) : H → Prop
  | compact {x} (hx : CompactOrbit U x) : Tower U Q x
  | limit {S : Set H} (hs : ∀ y ∈ S, Tower U Q y) {x}
      (hx : x ∈ (Submodule.span ℂ S).topologicalClosure) : Tower U Q x
  | next {B W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
      {p : B → B → H} (lower : ∀ b c, Tower U Q (p b c))
      (A : B → W →L[ℂ] Y) (bound : ∀ b, ‖A b‖ ≤ 1)
      (prod : Coefficients Q A p)
      {x} (rep : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (v : Fin m → W) (b : ℤ → Fin m → B),
        ∀ n, dist (Q (U n x)) (∑ i, A (b n i) (v i)) < ε) : Tower U Q x

theorem disjoint (h : Intertwines U V Q) (hp : ProductOnCompact U V Q)
    {x : H} (hx : Tower U Q x) : Q x = 0 := by
  induction hx with
  | compact hx => exact compact_image_zero h hp (h.maps hx)
  | @limit S hs x hx ih =>
    have hs' : Submodule.span ℂ S ≤ LinearMap.ker Q.toLinearMap :=
      Submodule.span_le.mpr fun y hy => ih y hy
    exact closure_minimal (SetLike.coe_subset_coe.mpr hs') (isClosed_ker Q)
      (show x ∈ closure (Submodule.span ℂ S : Set H) from hx)
  | next _ A bound prod rep ih =>
    apply compact_image_zero h hp
    unfold CompactOrbit
    apply approx_range
    intro ε he
    obtain ⟨m,v,b,hb⟩ := rep ε he
    refine ⟨_,module_compact prod ih bound v b,fun n => ?_⟩
    rw [← h n]
    exact hb n
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistInsert
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

/-- Multiplication by a measurable function in the pointwise unit ball. -/
theorem multiplier {a : Ω → ℂ} (ha : Measurable a) (hb : ∀ x, ‖a x‖ ≤ 1) :
    ∃ M : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ, ‖M‖ ≤ 1 ∧
      ∀ g : Lp ℂ 2 ρ, M g =ᵐ[ρ] (fun x => a x * g x) := by
  have hb' (g : Lp ℂ 2 ρ) (x : Ω) : ‖a x * g x‖ ≤ ‖g x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have mem (g : Lp ℂ 2 ρ) : MemLp (fun x => a x * g x) 2 ρ :=
    (Lp.memLp g).mono (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (ae_of_all _ (hb' g))
  let m (g : Lp ℂ 2 ρ) := (mem g).toLp _
  have hm (g : Lp ℂ 2 ρ) : m g =ᵐ[ρ] (fun x => a x * g x) := (mem g).coeFn_toLp
  let T : Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 2 ρ := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hm (u+v),Lp.coeFn_add (m u) (m v),hm u,hm v,Lp.coeFn_add u v]
        with x h₁ h₂ h₃ h₄ h₅
      rw [h₁,h₂,Pi.add_apply,h₃,h₄,h₅,Pi.add_apply,mul_add]
    map_smul' := by
      intro c u
      change m (c • u) = c • m u
      apply Lp.ext
      filter_upwards [hm (c • u),Lp.coeFn_smul c (m u),hm u,Lp.coeFn_smul c u]
        with x h₁ h₂ h₃ h₄
      rw [h₁,h₂,Pi.smul_apply,h₃,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  have hle (g) : ‖T g‖ ≤ 1 * ‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x ∂ρ, ‖m g x‖ ≤ 1 * ‖g x‖
    filter_upwards [hm g] with x hx
    rw [hx,one_mul]
    exact hb' g x
  exact ⟨T.mkContinuous 1 hle,opNorm_le_bound _ zero_le_one hle,hm⟩

/-- Riesz operators for the conditional products. Their adjoints insert
a second-coordinate observable and one conjugate coefficient. -/
theorem insert_slices {y : Ω → Y} (hy : MeasurePreserving y ρ ν)
    {b : B → Ω → ℂ} (hm : ∀ i, Measurable (b i)) (hb : ∀ i x, ‖b i x‖ ≤ 1) :
    ∃ A : B → Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν, (∀ i, ‖A i‖ ≤ 1) ∧
      ∀ i (z : Lp ℂ 2 ν), adjoint (A i) z =ᵐ[ρ] (fun x => conj (b i x) * z (y x)) := by
  let I : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ y hy
  choose M hM he using fun i => multiplier (ρ := ρ)
    (a := fun x => conj (b i x)) (Complex.conjCLE.continuous.measurable.comp (hm i))
    (fun x => by simpa using hb i x)
  refine ⟨fun i => adjoint ((M i).comp I.toContinuousLinearMap),?_,?_⟩
  · intro i
    rw [adjoint.norm_map]
    apply opNorm_le_bound _ zero_le_one
    intro z
    simpa only [comp_apply,LinearIsometry.coe_toContinuousLinearMap,I.norm_map] using
      (M i).le_of_opNorm_le (hM i) (I z)
  · intro i z
    rw [adjoint_adjoint,comp_apply]
    have hi : I z =ᵐ[ρ] z ∘ y := Lp.coeFn_compMeasurePreserving z hy
    filter_upwards [he i (I z),hi] with x hx hx'
    exact hx.trans (congrArg (conj (b i x) * ·) hx')
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistMeasure
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {r : Ω → X} {t : Ω → Y} {b : B → X → ℂ}

omit [IsProbabilityMeasure ρ] in
/-- Joint product law on the lower factor and second system suffices
for compactness. The coefficients range over an arbitrary family. -/
theorem product_slices (hr : Measurable r) (ht : MeasurePreserving t ρ ν)
    (prod : ρ.map (fun ω => (r ω,t ω)) = μ.prod ν)
    (hm : ∀ i, Measurable (b i)) (hb : ∀ i x, ‖b i x‖ ≤ 1) :
    ∃ A : B → Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν,
      (∀ i (z : Lp ℂ 2 ν), adjoint (A i) z =ᵐ[ρ]
        (fun ω => conj (b i (r ω)) * z (t ω))) ∧
      ∀ f, TotallyBounded (Set.range fun i => A i f) := by
  obtain ⟨A,ha,he⟩ := insert_slices ht (b := fun i ω => b i (r ω))
    (fun i => (hm i).comp hr) (fun i ω => hb i _)
  refine ⟨A,he,compact_slices A ha ?_⟩
  intro i j
  let a (x : X) := b i x * conj (b j x)
  have ma : Measurable a := (hm i).mul (Complex.conjCLE.continuous.measurable.comp (hm j))
  refine ⟨∫ x, a x ∂μ,?_,?_⟩
  · have h : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := ae_of_all _ fun x => by
      unfold a
      rw [norm_mul]
      exact mul_le_one₀ (hb i x) (norm_nonneg _) (by simpa using hb j x)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) h
  · intro z
    apply ext_inner_left ℂ
    intro y
    let c (v : Y) := z v * conj (y v)
    have mc : Measurable c := (Lp.stronglyMeasurable z).measurable.mul
      (Complex.conjCLE.continuous.measurable.comp (Lp.stronglyMeasurable y).measurable)
    have me : Measurable (fun p : X × Y => a p.1 * c p.2) :=
      (ma.comp measurable_fst).mul (mc.comp measurable_snd)
    have e : (∫ ω, a (r ω) * c (t ω) ∂ρ) = (∫ x, a x ∂μ) * (∫ v, c v ∂ν) := by
      rw [← integral_prod_mul,← prod]
      exact (integral_map (hr.prodMk ht.measurable).aemeasurable me.aestronglyMeasurable).symm
    rw [← adjoint_inner_left,inner_smul_right,L2.inner_def,L2.inner_def]
    simp only [RCLike.inner_apply]
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards [he i y,he j z] with ω h₁ h₂
    simp only [h₁,h₂,map_mul,starRingEnd_self_apply,a,c]
    ring
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistStep
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

/-- The centred operator associated with a joining, specified by its scalar
products. The two coordinate maps are p and t. -/
def Covariance (ρ : Measure Ω) (p : Ω → Z) (t : Ω → Y) (Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ f g, ⟪g,Q f⟫_ℂ = ∫ ω, (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω)) ∂ρ

/-- A finite relative module over a lower factor independent of the
second system contributes zero covariance. The lower-factor coefficient
functions may vary freely with time, subject to the unit bound. -/
theorem successor (hr : Measurable r) (ht : MeasurePreserving t ρ ν)
    (prod : ρ.map (fun ω => (r ω,t ω)) = μ.prod ν)
    (cov : Covariance ρ p t Q) (h : Intertwines U V Q) (hp : ProductOnCompact U V Q)
    {f : Lp ℂ 2 η} {m : ℕ} (F : Fin m → Lp ℂ 2 ρ)
    (b : ℤ → Fin m → X → ℂ)
    (hm : ∀ n i, Measurable (b n i)) (hb : ∀ n i x, ‖b n i x‖ ≤ 1)
    (rep : ∀ n, ∀ᵐ ω ∂ρ,
      U n f (p ω) - (∫ z, U n f z ∂η) = ∑ i, b n i (r ω) * F i ω) :
    Q f = 0 := by
  obtain ⟨A,he,ha⟩ := product_slices hr ht prod (b := fun v : ℤ × Fin m => b v.1 v.2)
    (fun v => hm _ _) (fun v => hb _ _)
  have eq (n : ℤ) : V n (Q f) = ∑ i, A (n,i) (F i) := by
    rw [← h n]
    apply ext_inner_left ℂ
    intro g
    rw [cov (U n f) g,inner_sum]
    simp_rw [← adjoint_inner_left,L2.inner_def]
    rw [← integral_finset_sum _ (fun i _ => L2.integrable_inner (𝕜 := ℂ)
      (adjoint (A (n,i)) g) (F i))]
    apply integral_congr_ae
    filter_upwards [rep n,ae_all_iff.mpr (fun i => he (n,i) g)] with ω hx hω
    rw [hx,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply,hω i,map_mul,starRingEnd_self_apply]
    ring
  apply compact_image_zero h hp
  unfold CompactOrbit
  simp_rw [eq]
  apply compact_sum (fun i n => A (n,i) (F i)) Finset.univ
  intro i
  apply (ha (F i)).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨(n,i),rfl⟩
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistFactor
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

def indic (η : Measure Z) [IsProbabilityMeasure η] {s : Set Z} (hs : MeasurableSet s) :
    Lp ℂ 2 η := ((memLp_const (1:ℂ)).indicator hs).toLp _

theorem indic_ae {s : Set Z} (hs : MeasurableSet s) :
    indic η hs =ᵐ[η] s.indicator (fun _ => (1:ℂ)) :=
  MemLp.coeFn_toLp _

theorem independent_rectangle (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (cov : Covariance ρ p t Q) {s : Set Z} (hs : MeasurableSet s)
    (zero : Q (indic η hs) = 0) {w : Set Y} (hw : MeasurableSet w) :
    ρ ((p ⁻¹' s) ∩ (t ⁻¹' w)) = η s * ν w := by
  let R := (p ⁻¹' s) ∩ (t ⁻¹' w)
  let T := t ⁻¹' w
  have hR : MeasurableSet R := (hp.measurable hs).inter (ht.measurable hw)
  have hT : MeasurableSet T := ht.measurable hw
  have hm : (∫ z, indic η hs z ∂η) = (η.real s : ℂ) := by
    rw [integral_congr_ae (indic_ae hs),integral_indicator_const _ hs,Complex.real_smul,mul_one]
  have he := cov (indic η hs) (indic ν hw)
  rw [zero,inner_zero_right,hm] at he
  have ee : (0:ℂ) = ∫ ω, R.indicator (fun _ => (1:ℂ)) ω -
      T.indicator (fun _ => (η.real s : ℂ)) ω ∂ρ := by
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [hp.quasiMeasurePreserving.ae_eq (indic_ae hs),
      ht.quasiMeasurePreserving.ae_eq (indic_ae hw)] with ω h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁,h₂]
    by_cases a : p ω ∈ s <;> by_cases b : t ω ∈ w <;>
      simp [R,T,Set.indicator,a,b]
  rw [integral_sub ((integrable_const _).indicator hR) ((integrable_const _).indicator hT),
    integral_indicator_const _ hR,integral_indicator_const _ hT,Complex.real_smul,
    Complex.real_smul,mul_one] at ee
  have hr := Complex.ofReal_injective (show (ρ.real R : ℂ) = ((ρ.real T * η.real s : ℝ) : ℂ)
    from by rw [Complex.ofReal_mul]; exact sub_eq_zero.mp ee.symm)
  have ht' : ρ T = ν w := ht.measure_preimage hw.nullMeasurableSet
  change ρ R = _
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul]
  change (ρ R).toReal = (ρ T).toReal * (η s).toReal at hr
  rw [hr,ht',mul_comm]

theorem independent_factor (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (cov : Covariance ρ p t Q) {r : Z → X} (hr : Measurable r)
    (zero : ∀ s, ∀ hs : MeasurableSet s, Q (indic η (hr hs)) = 0) :
    ρ.map (fun ω => (r (p ω),t ω)) = (η.map r).prod ν := by
  symm
  apply Measure.prod_eq
  intro s w hs hw
  have me : Measurable (fun ω => (r (p ω),t ω)) := (hr.comp hp.measurable).prodMk ht.measurable
  rw [Measure.map_apply me (hs.prod hw),
    Measure.map_apply hr hs]
  exact independent_rectangle hp ht cov (hr hs) (zero s hs) hw
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDist
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

/-- A Hilbert-space version of the distal tower on a measured system.
A level may use any measurable lower factor whose indicators occur at
earlier stages. The module expansion is an identity on the first space,
independent of the joining and its other factor. -/
inductive Measured (U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η) : Lp ℂ 2 η → Prop
  | compact {x} (hx : CompactOrbit U x) : Measured U x
  | limit {S : Set (Lp ℂ 2 η)} (hs : ∀ y ∈ S, Measured U y) {x}
      (hx : x ∈ (Submodule.span ℂ S).topologicalClosure) : Measured U x
  | next {X : Type} [MeasurableSpace X] (r : Z → X) (hr : Measurable r)
      (lower : ∀ s, ∀ hs : MeasurableSet s, Measured U (indic η (hr hs)))
      {f : Lp ℂ 2 η} {m : ℕ} (F : Fin m → Lp ℂ 2 η)
      (b : ℤ → Fin m → X → ℂ) (hm : ∀ n i, Measurable (b n i)) (hb : ∀ n i x, ‖b n i x‖ ≤ 1)
      (rep : ∀ n, ∀ᵐ x ∂η, U n f x - (∫ z, U n f z ∂η) = ∑ i, b n i (r x) * F i x) :
      Measured U f

theorem measured_zero (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (cov : Covariance ρ p t Q) (h : Intertwines U V Q) (kh : ProductOnCompact U V Q)
    {f : Lp ℂ 2 η} (hf : Measured U f) : Q f = 0 := by
  induction hf with
  | compact hx => exact compact_image_zero h kh (h.maps hx)
  | @limit S hs x hx ih =>
    have hs' : Submodule.span ℂ S ≤ LinearMap.ker Q.toLinearMap :=
      Submodule.span_le.mpr fun y hy => ih y hy
    exact closure_minimal (SetLike.coe_subset_coe.mpr hs') (isClosed_ker Q)
      (show x ∈ closure (Submodule.span ℂ S : Set (Lp ℂ 2 η)) from hx)
  | next r hr _ F b hm hb rep ih =>
    have prod := independent_factor hp ht cov hr ih
    letI : IsProbabilityMeasure (η.map r) := ⟨by rw [Measure.map_apply hr MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    let I := Lp.compMeasurePreserving p hp (E := ℂ) (p := 2)
    refine successor (hr.comp hp.measurable) ht prod cov h kh (fun i => I (F i)) b hm hb ?_
    intro n
    have ee (i) : I (F i) =ᵐ[ρ] F i ∘ p := Lp.coeFn_compMeasurePreserving _ hp
    filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually (rep n),ae_all_iff.mpr ee] with ω hω he
    refine hω.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [he i]
    rfl

theorem distal_product (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (cov : Covariance ρ p t Q) (h : Intertwines U V Q) (kh : ProductOnCompact U V Q)
    {r : Z → X} (hr : Measurable r)
    (factor : ∀ s, ∀ hs : MeasurableSet s, Measured U (indic η (hr hs))) :
    ρ.map (fun ω => (r (p ω),t ω)) = (η.map r).prod ν :=
  independent_factor hp ht cov hr (fun s hs => measured_zero hp ht cov h kh (factor s hs))
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistJoining
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
/-- Existence of the centred operator for every joining. -/
theorem covariance_exists (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν) :
    ∃ Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν, Covariance ρ p t Q := by
  let e := indic η MeasurableSet.univ
  have he : e =ᵐ[η] fun _ => (1:ℂ) := by simpa only [Set.indicator_univ] using
    (indic_ae (η := η) MeasurableSet.univ)
  let C : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 η :=
    ContinuousLinearMap.id ℂ _ - (innerSL ℂ e).smulRight e
  let I : Lp ℂ 2 η →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ p hp
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ρ := Lp.compMeasurePreservingₗᵢ ℂ t ht
  refine ⟨(adjoint T.toContinuousLinearMap).comp (I.toContinuousLinearMap.comp C),?_⟩
  intro f g
  have m : ⟪e,f⟫_ℂ = (∫ z, f z ∂η) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    simp [hz,RCLike.inner_apply]
  have hc : C f =ᵐ[η] fun x => f x - ∫ z, f z ∂η := by
    change (f - ⟪e,f⟫_ℂ • e : Lp ℂ 2 η) =ᵐ[η] _
    rw [m]
    filter_upwards [Lp.coeFn_sub f ((∫ z, f z ∂η) • e),Lp.coeFn_smul (∫ z, f z ∂η) e,
      he] with z h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,mul_one]
  have hI : I (C f) =ᵐ[ρ] _ := (Lp.coeFn_compMeasurePreserving (C f) hp).trans
    (hp.quasiMeasurePreserving.ae_eq hc)
  have hT : T g =ᵐ[ρ] g ∘ t := Lp.coeFn_compMeasurePreserving g ht
  rw [comp_apply,comp_apply,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hI,hT] with ω hi ht'
  change ⟪T g ω,I (C f) ω⟫_ℂ = _
  rw [RCLike.inner_apply,hi,ht']
  rfl

/-- A joining stationary under the diagonal operators and independent
on the compact parts is independent on every measured tower factor of
the first system against the full second system. -/
theorem stationary_disjoint (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (stat : ∀ n (f : Lp ℂ 2 η) (g : Lp ℂ 2 ν),
      (∫ ω, (U n f (p ω) - ∫ z, U n f z ∂η) * conj (V n g (t ω)) ∂ρ) =
        ∫ ω, (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω)) ∂ρ)
    (kr : ∀ f g, CompactOrbit U f → CompactOrbit V g →
      (∫ ω, (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω)) ∂ρ) = 0)
    {r : Z → X} (hr : Measurable r)
    (factor : ∀ s, ∀ hs : MeasurableSet s, Measured U (indic η (hr hs))) :
    ρ.map (fun ω => (r (p ω),t ω)) = (η.map r).prod ν := by
  obtain ⟨Q,cov⟩ := covariance_exists hp ht
  refine distal_product hp ht cov (U := U) (V := V) ?_ ?_ hr factor
  · intro n f
    apply ext_inner_left ℂ
    intro g
    obtain ⟨w,rfl⟩ := (V n).surjective g
    rw [(V n).inner_map_map,cov,cov,stat]
  · intro f g hf hg
    rw [← inner_conj_symm,cov,kr _ _ hf hg,map_zero]
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistFinal
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

omit [IsProbabilityMeasure ρ] in
theorem integral_pullback {p : Ω → X} (hp : MeasurePreserving p ρ μ)
    {f : X → ℂ} (hf : Measurable f) :
    (∫ ω, f (p ω) ∂ρ) = ∫ x, f x ∂μ := by
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]

/-- Distal disjointness for a diagonal joining. The input on the two
compact parts is a scalar independence test. The conclusion is equality
of measures for every factor in the relative finite-module tower. -/
theorem distal_disjoint (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (R : ℤ → Ω → Ω) (hrho : ∀ n, MeasurePreserving (R n) ρ ρ)
    (act : ∀ n (f : Lp ℂ 2 η), ∀ᵐ ω ∂ρ, U n f (p ω) = f (p (R n ω)))
    (act' : ∀ n (g : Lp ℂ 2 ν), ∀ᵐ ω ∂ρ, V n g (t ω) = g (t (R n ω)))
    (kr : ∀ f g, CompactOrbit U f → CompactOrbit V g →
      (∫ ω, (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω)) ∂ρ) = 0)
    {r : Z → X} (hr : Measurable r)
    (factor : ∀ s, ∀ hs : MeasurableSet s, Measured U (indic η (hr hs))) :
    ρ.map (fun ω => (r (p ω),t ω)) = (η.map r).prod ν := by
  refine stationary_disjoint hp ht ?_ kr hr factor
  intro n f g
  have mf : Measurable (fun ω => f (p ω)) :=
    (Lp.stronglyMeasurable f).measurable.comp hp.measurable
  have mg : Measurable (fun ω => g (t ω)) :=
    (Lp.stronglyMeasurable g).measurable.comp ht.measurable
  have mm : (∫ z, U n f z ∂η) = (∫ z, f z ∂η) := by
    rw [← integral_pullback hp (Lp.stronglyMeasurable (U n f)).measurable,
      ← integral_pullback hp (Lp.stronglyMeasurable f).measurable,
      ← integral_pullback (hrho n) mf]
    exact integral_congr_ae (act n f)
  have me : Measurable (fun ω => (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω))) :=
    (mf.sub measurable_const).mul (Complex.conjCLE.continuous.measurable.comp mg)
  refine Eq.trans ?_ (integral_pullback (hrho n) me)
  apply integral_congr_ae
  filter_upwards [act n f,act' n g] with ω h₁ h₂
  rw [h₁,h₂,mm]
end Dynamics.JointRotation.Distal
end
end

-- Source module Dynamics.RotDistSystems
section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Classical InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Distal

variable {Ω X Y B : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {ρ : Measure Ω} {μ : Measure X} {ν : Measure Y}

variable {Z : Type} [MeasurableSpace Z] {η : Measure Z}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  {U : ℤ → Lp ℂ 2 η ≃ₗᵢ[ℂ] Lp ℂ 2 η} {V : ℤ → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν}
  {Q : Lp ℂ 2 η →L[ℂ] Lp ℂ 2 ν}
  {p : Ω → Z} {r : Ω → X} {t : Ω → Y}

def koopman {A : Equiv.Perm X} (ha : Pres μ A) (n : ℤ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ _ (ha n)) (by
    intro f
    let g := Lp.compMeasurePreserving _ (ha (-n)) f
    refine ⟨g,Lp.ext ?_⟩
    refine (Lp.coeFn_compMeasurePreserving g (ha n)).trans ?_
    have h : g =ᵐ[μ] f ∘ ⇑(A ^ (-n)) := Lp.coeFn_compMeasurePreserving f (ha (-n))
    refine ((ha n).quasiMeasurePreserving.ae_eq h).trans ?_
    exact ae_of_all _ fun x => by simp [Function.comp_apply,zpow_neg])

omit [IsProbabilityMeasure ρ] in
theorem koopman_act {A : Equiv.Perm X} (ha : Pres μ A) {p : Ω → X}
    (hp : MeasurePreserving p ρ μ) {R : ℤ → Ω → Ω}
    (comm : ∀ n ω, p (R n ω) = (A ^ n) (p ω)) (n : ℤ) (f : Lp ℂ 2 μ) :
    ∀ᵐ ω ∂ρ, koopman ha n f (p ω) = f (p (R n ω)) := by
  have h : koopman ha n f =ᵐ[μ] f ∘ ⇑(A ^ n) := Lp.coeFn_compMeasurePreserving f (ha n)
  filter_upwards [hp.quasiMeasurePreserving.ae_eq h] with ω hω
  rw [comm]
  exact hω

/-- The measurable distal disjointness implication for actual systems. -/
theorem systems {A : Equiv.Perm Z} {B : Equiv.Perm Y} (ha : Pres η A) (hb : Pres ν B)
    (hp : MeasurePreserving p ρ η) (ht : MeasurePreserving t ρ ν)
    (R : ℤ → Ω → Ω) (hrho : ∀ n, MeasurePreserving (R n) ρ ρ)
    (left : ∀ n ω, p (R n ω) = (A ^ n) (p ω))
    (right : ∀ n ω, t (R n ω) = (B ^ n) (t ω))
    (kr : ∀ f g, CompactOrbit (koopman ha) f → CompactOrbit (koopman hb) g →
      (∫ ω, (f (p ω) - ∫ z, f z ∂η) * conj (g (t ω)) ∂ρ) = 0)
    {r : Z → X} (hr : Measurable r)
    (factor : ∀ s, ∀ hs : MeasurableSet s, Measured (koopman ha) (indic η (hr hs))) :
    ρ.map (fun ω => (r (p ω),t ω)) = (η.map r).prod ν :=
  distal_disjoint hp ht R hrho (koopman_act ha hp left) (koopman_act hb ht right) kr hr factor
end Dynamics.JointRotation.Distal
end
end
