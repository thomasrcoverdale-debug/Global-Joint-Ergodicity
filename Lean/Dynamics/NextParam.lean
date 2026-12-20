import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Group.Integral
import Dynamics.NextParamBasis
import Dynamics.AdvanceLabelsArithmetic

/-! On the finite torus an orbit is dense if every nonconstant Fourier
mode detects the generator. Average polynomials on the orbit closure
and its translates and separate disjoint translates by Urysohn. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus TopologicalSpace
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Param

variable {I : Type} [Fintype I]

theorem mode_add (n : I → ℤ) (x y : UnitAddTorus I) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,zsmul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem mode_value (n : I → ℤ) (x : UnitAddTorus I) :
    mFourier n x = ((AddCircle.toCircle (∑ i, n i • x i)) : ℂ) := by
  have e (s : Finset I) : (∏ i ∈ s, fourier (n i) (x i)) =
      ((AddCircle.toCircle (∑ i ∈ s, n i • x i)) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty,sum_empty,AddCircle.toCircle_zero,Circle.coe_one]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,AddCircle.toCircle_add,Circle.coe_mul,ih,fourier_apply]
  exact e univ

variable {H : AddSubgroup (UnitAddTorus I)} [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant]

omit [CompactSpace H] [IsProbabilityMeasure μ] in
private theorem mode_zero (μ : Measure H) [μ.IsAddLeftInvariant]
    (z : H) (n : I → ℤ) (hne : mFourier n z.val ≠ 1) :
    (∫ h : H, mFourier n h.val ∂μ) = 0 := by
  have e := integral_add_left_eq_self (μ := μ) (fun h : H => mFourier n h.val) z
  simp only [AddSubgroup.coe_add,mode_add,integral_const_mul] at e
  by_contra nz
  exact hne (mul_right_cancel₀ nz (e.trans (one_mul _).symm))

omit [μ.IsAddLeftInvariant] in
private theorem shift_int (f : C(UnitAddTorus I,ℂ)) (x : UnitAddTorus I) :
    Integrable (fun h : H => f (x + h.val)) μ :=
  (f.continuous.comp (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem poly_shift (z : H) (test : ∀ n : I → ℤ, n ≠ 0 → mFourier n z.val ≠ 1)
    (x : UnitAddTorus I) {f : C(UnitAddTorus I,ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    (∫ h : H, f (x+h.val) ∂μ) = (∫ h : H, f (0+h.val) ∂μ) := by
  refine Submodule.span_induction (s := Set.range mFourier) (p := fun g _ =>
    (∫ h : H, g (x+h.val) ∂μ) = (∫ h : H, g (0+h.val) ∂μ)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · simp [hn,mFourier_zero]
    simp only [mode_add,integral_const_mul,mode_zero μ z n (test n hn),mul_zero]
  · simp
  · intro g k _ _ hg hk
    simp only [ContinuousMap.add_apply,integral_add (shift_int g x) (shift_int k x),
      integral_add (shift_int g 0) (shift_int k 0),hg,hk]
  · intro c g _ h
    simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,h]

omit [μ.IsAddLeftInvariant] in
private theorem avg_bound {f g : C(UnitAddTorus I,ℂ)} (x : UnitAddTorus I)
    (h : ‖f - g‖ < 1/3) :
    ‖(∫ u : H, f (x+u.val) ∂μ) - (∫ u : H, g (x+u.val) ∂μ)‖ ≤ 1/3 := by
  rw [← integral_sub (shift_int f x) (shift_int g x)]
  have hb (u : H) : ‖f (x+u.val) - g (x+u.val)‖ ≤ 1/3 :=
    ((f-g).norm_coe_le_norm _).trans h.le
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun u : H => f (x+u.val)-g (x+u.val)) (ae_of_all _ hb)

private theorem incompatible {a : ℂ} (ha : ‖a‖ ≤ 1/3) (hb : ‖1-a‖ ≤ 1/3) : False := by
  have l := (norm_sub_le_norm_sub_add_norm_sub (1:ℂ) a 0).trans
    (add_le_add hb (by simpa only [sub_zero] using ha))
  norm_num at l

set_option maxHeartbeats 500000 in
private theorem orbit_full (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (z : H) (test : ∀ n : I → ℤ, n ≠ 0 → mFourier n z.val ≠ 1) (x : UnitAddTorus I) :
    x ∈ H := by
  by_contra hx
  let F := Set.range (fun h : H => x + h.val)
  have hF : IsClosed F := (isCompact_range (continuous_const.add
    (continuous_subtype_val (p := fun h => h ∈ H)))).isClosed
  have d : Disjoint (H : Set (UnitAddTorus I)) F := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h ⟨u,rfl⟩
    exact hx (by simpa using H.sub_mem h u.property)
  obtain ⟨u,hu,hv,_⟩ := exists_continuous_zero_one_of_isClosed
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace H)).isClosed hF d
  let f : C(UnitAddTorus I,ℂ) := ⟨fun y => u y, Complex.continuous_ofReal.comp u.continuous⟩
  have cl : f ∈ closure ↑(Submodule.span ℂ (Set.range (mFourier (d := I)))) := by
    rw [← Submodule.topologicalClosure_coe,span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,he⟩ := Metric.mem_closure_iff.mp cl (1/3) (by norm_num)
  rw [dist_eq_norm] at he
  have a := avg_bound (μ := μ) 0 he
  have b := avg_bound (μ := μ) x he
  have fz (h : H) : f (0+h.val) = 0 := by
    have hz : u h.val = 0 := hu h.property
    simp [f,hz]
  have fx (h : H) : f (x+h.val) = 1 := by
    have hz : u (x+h.val) = 1 := hv ⟨h,rfl⟩
    simp [f,hz]
  simp only [fz,integral_zero,zero_sub,norm_neg] at a
  rw [poly_shift (μ := μ) z test x hg] at b
  simp only [fx,integral_const,measureReal_univ_eq_one,one_smul] at b
  exact incompatible a b

theorem dense_orbit (z : UnitAddTorus I)
    (test : ∀ n : I → ℤ, n ≠ 0 → mFourier n z ≠ 1) :
    DenseRange (fun k : ℤ => k • z) := by
  let H := (AddSubgroup.zmultiples z).topologicalClosure
  haveI : CompactSpace H :=
    isCompact_iff_compactSpace.mp (AddSubgroup.zmultiples z).isClosed_topologicalClosure.isCompact
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let m : Measure H := Measure.addHaarMeasure ⊤
  haveI : IsProbabilityMeasure m := by
    constructor
    simpa only [PositiveCompacts.coe_top] using
      (Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts H)))
  let a : H := ⟨z,subset_closure (AddSubgroup.mem_zmultiples z)⟩
  intro x
  rw [← AddSubgroup.coe_zmultiples]
  exact orbit_full m a test x

end Dynamics.Joint.Strip.Labels.Param
end

/-! Lift density modulo one to the full strip map. An integer matrix
then sends its image to the prescribed frequencies along a progression. -/
noncomputable section
open Finset UnitAddTorus
open scoped Classical
namespace Dynamics.Joint.Strip.Labels.Param

variable {A I : Type} [Fintype A] [Fintype I]

def modOne : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))

def reduce (θ : I → ℝ) : UnitAddTorus I := fun i => modOne (θ i)

theorem dense_mod_one {θ : I → ℝ} (h : Nonresonant θ) :
    DenseRange (fun k : ℤ => k • reduce θ) := by
  apply dense_orbit
  intro n hn he
  rw [mode_value,Circle.coe_eq_one] at he
  have eq : modOne (∑ i, n i • θ i) = 0 := by
    rw [map_sum]
    simp only [map_zsmul]
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact he
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp eq
  exact hn (h n k hk.symm)

theorem dense_strip {θ : I → ℝ} (h : Nonresonant θ) :
    DenseRange (stripMap θ) := by
  have op : IsOpenMap (reduce (I:=I)) :=
    IsOpenMap.piMap (π := fun _ : I => ℝ) (Y := fun _ : I => UnitAddCircle)
      (f := fun _ : I => modOne) (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hd : Dense (Set.range fun k : ℤ => k • reduce θ) := dense_mod_one h
  refine Dense.mono ?_ (hd.preimage op)
  rintro y ⟨n,e⟩
  have diff (i) : modOne (n • θ i - y i) = 0 := by
    rw [map_sub,map_zsmul,sub_eq_zero]
    exact congrFun e i
  choose m hm using fun i => (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (diff i)
  refine ⟨(n,m),funext fun i => ?_⟩
  have eq := hm i
  simp only [zsmul_eq_mul,mul_one] at eq
  change (n:ℝ)*θ i - (m i :ℝ) = y i
  rw [eq,sub_sub_cancel]

def circle : ℝ →+ Additive Circle where
  toFun x := Additive.ofMul (AddCircle.toCircle (modOne x))
  map_zero' := by rw [map_zero, AddCircle.toCircle_zero, ofMul_one]
  map_add' x y := by rw [map_add, AddCircle.toCircle_add,ofMul_mul]

theorem continuous_circle : Continuous circle :=
  continuous_ofMul.comp (AddCircle.continuous_toCircle.comp (AddCircle.continuous_mk' (1:ℝ)))

theorem circle_one : circle 1 = 0 := by
  change Additive.ofMul (AddCircle.toCircle ((1:ℝ) : UnitAddCircle)) = 0
  rw [AddCircle.coe_period (1:ℝ),AddCircle.toCircle_zero,ofMul_one]

theorem circle_surjective : Function.Surjective circle := by
  intro y
  obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).surjective y.toMul
  rw [AddCircle.homeomorphCircle_apply] at hx
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨u,?_⟩
  change Additive.ofMul (AddCircle.toCircle ((u:ℝ) : UnitAddCircle)) = y
  rw [hu,hx,ofMul_toMul]

omit [Fintype A] in
def matrix (n : A → I → ℤ) : (I → ℝ) →+ (A → Additive Circle) where
  toFun x a := ∑ i, n a i • circle (x i)
  map_zero' := by ext a; simp
  map_add' x y := by
    funext a
    simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]

omit [Fintype A] in
theorem continuous_matrix (n : A → I → ℤ) : Continuous (matrix n) :=
  continuous_pi fun _ => continuous_finset_sum _ fun i _ =>
    (continuous_circle.comp (continuous_apply i)).const_smul _

omit [Fintype A] in
theorem matrix_strip (x : A → Additive Circle) (u : A → ℝ) (hu : ∀ a, circle (u a) = x a)
    (θ : I → ℝ) (q : ℤ) (k : A → ℤ) (n : A → I → ℤ)
    (eq : ∀ a, q • u a = k a • (1:ℝ) + ∑ i, n a i • θ i) (v : Lattice I) :
    matrix n (stripMap θ v) = (q * v.1) • x := by
  funext a
  have e := congrArg circle (eq a)
  rw [map_zsmul,map_add,map_zsmul,circle_one,smul_zero,zero_add,map_sum] at e
  simp only [map_zsmul,hu] at e
  have c (i) : circle (stripMap θ v i) = v.1 • circle (θ i) := by
    change circle ((v.1:ℝ)*θ i-(v.2 i:ℝ)) = _
    rw [← zsmul_eq_mul,show (v.2 i:ℝ) = v.2 i • (1:ℝ) by rw [zsmul_eq_mul,mul_one],
      map_sub,map_zsmul,map_zsmul,circle_one,smul_zero,sub_zero]
  rw [Pi.smul_apply,mul_comm q,mul_smul,e,Finset.smul_sum]
  change (∑ i, n a i • circle (stripMap θ v i)) = _
  exact sum_congr rfl fun i _ => by rw [c,smul_comm]

end Dynamics.Joint.Strip.Labels.Param
end

/-! # Unconditional finite parametrization for strip choice

Clear denominators for real representatives of the finite list.
Fourier separation gives a dense strip for the remaining independent
coordinates. Reduction modulo one then gives the requested homomorphism. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

theorem finite_parametrization : FiniteParametrization := by
  intro A fin x
  choose u hu using fun a => Param.circle_surjective (x a)
  obtain ⟨I,f,θ,q,k,n,hq,hθ,eq⟩ := Param.integer_coordinates u
  exact ⟨I,f,θ,q,Param.matrix n,hq,Param.dense_strip hθ,Param.continuous_matrix n,
    Param.matrix_strip x u hu θ q k n eq⟩

namespace Setting
variable {J U : Type} [Fintype J] [MeasurableSpace U] (D : Setting J U)
    [SecondCountableTopology D.H] {μ : Measure U}
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {Γ : Type} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ] [IsProbabilityMeasure μ]

theorem choose_geometry_of_representative
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (pos : 0 < μ {u | ∃ p : D.Q, Carries (D.name u) w p})
    (test : ∀ q, NullMeasurableSet (D.closeTo w q) μ) :
    ∃ (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
      (D.adjust C r hr hs D.R).LocalGeometry μ := by
  exact D.choose_geometry w finite_parametrization B acts T pres ident commute coord shift pos test

end Setting
end Dynamics.Joint.Strip.Labels
end
