import Dynamics.JRotationEquiv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Dynamics.JAffineCoeff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Dynamics.JASpan
import Dynamics.JRotationTorus
import Dynamics.JALimit
import Dynamics.JRotationEigen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

-- Source module Dynamics.JRotationProject
section
open Filter MeasureTheory Topology MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def proj (μ : Measure X) (V : Equiv.Perm X) (g : X → ℂ) : X → ℂ :=
  μ[g|invariants V]

variable {V : Equiv.Perm X} {g : X → ℂ}

theorem linear_project (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, |L (proj μ V g x)| ≤ μ[fun x => ‖g x‖|invariants V] x := by
  let u := fun x => L (g x)
  have hi : Integrable u μ := L.integrable_comp hg
  have he : (fun x => L (proj μ V g x)) =ᵐ[μ] μ[u|invariants V] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le V) hi
      (fun _ _ _ => (L.integrable_comp integrable_condExp).integrableOn) ?_ ?_
    · intro s hs _
      unfold u proj
      rw [L.integral_comp_comm integrable_condExp.integrableOn,
        L.integral_comp_comm hg.integrableOn,setIntegral_condExp (invariants_le V) hg hs]
    · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
  have up := condExp_mono (m := invariants V) hi hg.norm
    (ae_of_all μ (fun x => (le_abs_self _).trans (hL (g x))))
  have lo := condExp_mono (m := invariants V) hi.neg hg.norm
    (ae_of_all μ (fun x => (neg_le_abs _).trans (hL (g x))))
  filter_upwards [he,up,lo,condExp_neg (μ := μ) u (invariants V)] with x hx h₁ h₂ h₃
  rw [hx]
  rw [h₃,Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem project_bound (V : Equiv.Perm X) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ‖proj μ V g x‖ ≤ 2 * μ[fun x => ‖g x‖|invariants V] x := by
  filter_upwards [linear_project (V := V) Complex.reCLM Complex.abs_re_le_norm hg,
    linear_project (V := V) Complex.imCLM Complex.abs_im_le_norm hg] with x hx hy
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

theorem project_max (V : Equiv.Perm X) (hg : BM g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    ∀ᵐ x ∂μ, ‖proj μ V g x‖ ≤ 2 * B := by
  have h := condExp_mono (m := invariants V) (hg.int (μ := μ)).norm
    (integrable_const B) (ae_of_all μ hb)
  rw [condExp_const (invariants_le V)] at h
  filter_upwards [project_bound V hg.int,h] with x hx hy
  exact hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))

theorem project_integral (V : Equiv.Perm X) (hg : Integrable g μ) :
    (∫ x, ‖proj μ V g x‖ ∂μ) ≤ 2 * ∫ x, ‖g x‖ ∂μ := by
  refine (integral_mono_of_nonneg (ae_of_all μ (fun _ => norm_nonneg _))
    ((integrable_condExp (m := invariants V)).const_mul (2:ℝ)) (project_bound V hg)).trans ?_
  rw [integral_const_mul,integral_condExp (invariants_le V)]

theorem project_fixed (hv : Pres μ V) (hg : BM g)
    (hz : ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V ^ n) x) = g x) : g =ᵐ[μ] proj μ V g := by
  let s := {x | ∀ n : ℤ, g ((V ^ n) x) = g x}
  have hs : MeasurableSet s := by
    simpa only [s,Set.setOf_forall] using MeasurableSet.iInter
      (fun n => measurableSet_eq_fun (hg.1.comp (hv n).measurable) hg.1)
  have hstep (x : X) (n : ℤ) : (V ^ n) (V x) = (V ^ (n+1)) x := by
    rw [zpow_add, zpow_one]
    rfl
  have hh (x) : V x ∈ s ↔ x ∈ s := by
    constructor
    · intro hx n
      have h := hx (n-1)
      rw [hstep,sub_add_cancel] at h
      have h₀ := hx (-1)
      rw [hstep] at h₀
      simpa using h.trans h₀.symm
    · intro hx n
      rw [hstep,hx]
      simpa using (hx 1).symm
  have he : g =ᵐ[μ] s.indicator g := by
    filter_upwards [ae_all_iff.mpr hz] with x hx
    exact (Set.indicator_of_mem (s := s) hx g).symm
  have hm : Measurable[invariants V] (s.indicator g) := by
    apply measurable_invariants_dom.mpr
    refine ⟨hg.1.indicator hs,?_⟩
    have key : s.indicator g ∘ V = s.indicator g := by
      funext x
      by_cases h : x ∈ s
      · simp only [Function.comp_apply,Set.indicator_of_mem ((hh x).mpr h),Set.indicator_of_mem h]
        simpa using h 1
      · simp [Set.indicator,h,hh]
    intro t _
    rw [key]
  unfold proj
  exact he.trans ((condExp_of_stronglyMeasurable (invariants_le V) hm.stronglyMeasurable
    (hg.int.congr he)).symm ▸ (condExp_congr_ae (m := invariants V) he.symm))

theorem project_zero (hv : Pres μ V) (hg : BM g) {z : Circle} (hn : z ≠ 1)
    (hz : ∀ n : ℤ, ∀ᵐ x ∂μ, g ((V ^ n) x) = (z : ℂ)^n * g x) :
    (fun _ => (0 : ℂ)) =ᵐ[μ] proj μ V g := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le V) hg.int
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  obtain ⟨hm,hi⟩ := measurableSet_invariants.mp hs
  have hi' (n : ℤ) (x : X) : (V ^ n) x ∈ s ↔ x ∈ s := by
    have k (x) : V x ∈ s ↔ x ∈ s := Set.ext_iff.mp hi x
    induction n using Int.induction_on with
    | hz => simp
    | hp n ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,k]; exact ih
    | hn n ih =>
      have j : (V ^ (1:ℤ) * V ^ (-(n:ℤ)-1)) x ∈ s ↔ (V ^ (-(n:ℤ)-1)) x ∈ s := by
        rw [zpow_one]
        exact k _
      rw [← zpow_add] at j
      rw [← j, show (1:ℤ) + (-(n:ℤ)-1) = -n by omega]
      exact ih
  rw [integral_zero, ← integral_indicator hm]
  symm
  apply Eigen.zero_mean hv hn
  intro n
  filter_upwards [hz n] with x hx
  by_cases h : x ∈ s <;> simp [Set.indicator,h,hi',hx]
end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAZero
section
open Filter MeasureTheory Topology MeasurableSpace
open scoped BigOperators ComplexConjugate Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation
variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M]
/-- Bessel's inequality applied to the indicator of a measurable set. -/
theorem affine_bessel
    (μ : Measure K) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    (hf : ∀ v, Measurable (fun x => (χ v x : ℂ))) {s : Set K} (hs : MeasurableSet s) :
    Summable (fun v => ‖∫ x in s, (χ v x : ℂ) ∂μ‖ ^ 2) := by
  have hv (v) : MemLp (fun x => (χ v x : ℂ)) 2 μ :=
    MemLp.of_bound (hf v).aestronglyMeasurable 1 (ae_of_all μ (fun _ => (Circle.norm_coe _).le))
  let F := fun v => (hv v).toLp _
  have hF (v) : F v =ᵐ[μ] (fun x => (χ v x : ℂ)) := (hv v).coeFn_toLp
  have ho : Orthonormal ℂ F := by
    rw [orthonormal_iff_ite]
    intro m n
    have eq : ⟪F m,F n⟫_ℂ = ∫ x, (χ n x : ℂ) * conj (χ m x : ℂ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF m,hF n] with x hm hn
      rw [RCLike.inner_apply,hm,hn]
    rw [eq]
    by_cases he : m = n
    · subst n
      simp [Complex.mul_conj,Circle.normSq_coe]
    · rw [if_neg he,← affine_character_zero μ value sep (sub_ne_zero.mpr (Ne.symm he))]
      refine integral_congr_ae (ae_of_all μ fun x => ?_)
      change (χ n x : ℂ) * conj (χ m x : ℂ) = (χ (n-m) x : ℂ)
      rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
      exact congrArg (fun z : Circle => (z : ℂ))
        (by rw [show χ n x = χ (n-m) x * χ m x by rw [← label,sub_add_cancel],mul_inv_cancel_right])
  have hi : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 μ := (memLp_const 1).indicator hs
  refine (ho.inner_products_summable (hi.toLp _)).congr (fun v => ?_)
  have eq : ⟪hi.toLp _, F v⟫_ℂ = ∫ x in s, (χ v x : ℂ) ∂μ := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hF v,hi.coeFn_toLp] with x h₁ h₂
    rw [RCLike.inner_apply,h₁,h₂]
    by_cases hx : x ∈ s <;> simp [Set.indicator,hx]
  rw [norm_inner_symm,eq]

/-- An infinite dual orbit has zero conditional expectation on the
invariant sigma algebra, even for nonergodic affine transformations. -/
theorem infinite_project_zero
    (μ : Measure K) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : Equiv.Perm K} {L : K ≃+ K} {b : K} {a : G}
    (aff : ∀ x, U x = b + L x)
    (dual : ∀ v y, χ v (L y) = χ (a • v) y)
    (hu : Pres μ U) (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : M) (inf : (Set.range fun n : ℤ => (a ^ n) • u).Infinite) (c : ℂ) :
    (fun _ => (0 : ℂ)) =ᵐ[μ] proj μ U (fun x => c * (χ u x : ℂ)) := by
  have hg : BM (fun x => c * (χ u x : ℂ)) := by
    refine ⟨measurable_const.mul (hf u), ‖c‖,norm_nonneg _,fun x => ?_⟩
    simp
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le U) hg.int
    (fun _ _ _ => (integrable_const _).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  obtain ⟨hm,hi⟩ := measurableSet_invariants.mp hs
  have hi' (n : ℤ) (x : K) : (U ^ n) x ∈ s ↔ x ∈ s := by
    have k (x) : U x ∈ s ↔ x ∈ s := Set.ext_iff.mp hi x
    induction n using Int.induction_on with
    | hz => simp
    | hp n ih => rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,k]; exact ih
    | hn n ih =>
      have j : (U ^ (1:ℤ) * U ^ (-(n:ℤ)-1)) x ∈ s ↔ (U ^ (-(n:ℤ)-1)) x ∈ s := by
        rw [zpow_one]
        exact k _
      rw [← zpow_add] at j
      rw [← j, show (1:ℤ) + (-(n:ℤ)-1) = -n by omega]
      exact ih
  let A := fun v => ∫ x in s, (χ v x : ℂ) ∂μ
  have orbit (n : ℤ) : ‖A u‖ = ‖A ((a ^ n) • u)‖ := by
    let e : K ≃ᵐ K := ⟨U ^ n,(hu n).measurable, by
      change Measurable ⇑(U ^ n)⁻¹
      rw [← zpow_neg]
      exact (hu _).measurable⟩
    have hA : A u = (χ u ((U ^ n) 0) : ℂ) * A ((a ^ n) • u) := by
      unfold A
      rw [← integral_indicator hm, ← (hu n).integral_comp e.measurableEmbedding,
        ← integral_const_mul, ← integral_indicator hm]
      refine integral_congr_ae (ae_of_all μ fun x => ?_)
      by_cases h : x ∈ s <;> simp [Set.indicator,hi',h]
      exact affine_pullback value aff dual n u x
    rw [hA,norm_mul,Circle.norm_coe,one_mul]
  have hz : A u = 0 := by
    refine Classical.byContradiction ?_
    intro hn
    have ht : Tendsto (fun v => ‖A v‖ ^ 2) cofinite (𝓝 0) :=
      (affine_bessel μ value label sep hf hm).tendsto_cofinite_zero
    have hp : 0 < ‖A u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
    have hfin := eventually_cofinite.mp (ht.eventually (gt_mem_nhds hp))
    apply inf
    refine hfin.subset ?_
    rintro _ ⟨n,rfl⟩
    exact not_lt.mpr (by rw [orbit n])
  rw [integral_zero,integral_const_mul,show (∫ x in s, (χ u x : ℂ) ∂μ) = 0 from hz,mul_zero]

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAGood
section
open Filter MeasureTheory Topology Function
noncomputable section
namespace Dynamics.JointRotation
variable {ι K M : Type} [Fintype ι] [MeasurableSpace K]
variable {μ : Measure K} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm K}
variable {f : ι → K → ℂ} {ρ : ℕ → (ι → ℤ) → ℝ}

private theorem Lin.bm_of_meas {χ : M → K → Circle} {g}
    (h : Lin χ g) (hc : ∀ v, Measurable (fun x => (χ v x : ℂ))) : BM g := by
  induction h with
  | atom v c =>
    exact ⟨measurable_const.mul (hc v), ‖c‖, norm_nonneg _, fun x => by simp [norm_mul]⟩
  | add _ _ i j => exact i.add j

/-- Extend the limit in one coordinate from unit-modulus functions with
arbitrary complex coefficients to bounded functions in their L¹ closure. -/
private theorem good_lin_slot [DecidableEq ι] {χ : M → K → Circle}
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hc : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : ApproxLin χ μ (f i))
    (hstep : ∀ v c, Good μ ρ U (update f i (fun x => c * (χ v x : ℂ)))) :
    Good μ ρ U f := by
  have hpoly : ∀ g, Lin χ g → Good μ ρ U (update f i g) := by
    intro g p
    induction p with
    | atom v c => exact hstep v c
    | add h k p q =>
      unfold Good at p q ⊢
      refine squeeze_zero (fun n => err_ge _ _ _ _)
        (fun n => (hl n).err_add hu hf i (h.bm_of_meas hc) (k.bm_of_meas hc)) ?_
      simpa only [add_zero] using p.add q
  choose B hb hB using fun j => (hf j).2
  let D := (∏ j ∈ Finset.univ.erase i, B j) * 2
  have hd : 0 ≤ D := mul_nonneg (Finset.prod_nonneg (fun j _ => hb j)) (by norm_num)
  have hd' : 0 < D + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw,hclose⟩ := hi.2 (ε / 2 / (D + 1)) (by positivity)
  have hsmall : D * (∫ x, ‖f i x - w x‖ ∂μ) < ε / 2 := by
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
    have hq := (lt_div_iff₀ hd').mp hclose
    linarith
  have hs := Metric.tendsto_nhds.mp (hpoly w hw) (ε / 2) (by positivity)
  have hw' := hw.bm_of_meas hc
  filter_upwards [hs] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (err_ge _ _ _ _)] at hn ⊢
  have htri := (hl n).err_add hu hf i hw' ((hf i).sub hw')
  rw [add_sub_cancel, update_eq_self] at htri
  have hbound := (hl n).err_bound hu B hb hB i ((hf i).sub hw')
  exact htri.trans_lt ((add_lt_add hn (hbound.trans_lt hsmall)).trans_eq (add_halves ε))

/-- Coordinatewise L¹ density suffices. This reduction to character inputs
does not require any character to be an eigenfunction of the transformations. -/
theorem good_lin {χ : M → K → Circle}
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hc : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (hf : ∀ i, ApproxLin χ μ (f i))
    (step : ∀ v : ι → M, ∀ c : ι → ℂ,
      Good μ ρ U (fun i x => c i * (χ (v i) x : ℂ))) :
    Good μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → K → ℂ,
      (∀ i, ApproxLin χ μ (y i)) →
      (∀ i ∉ S, ∃ v, ∃ c : ℂ, y i = fun x => c * (χ v x : ℂ)) → Good μ ρ U y by
    exact hh Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose v c h using fun i => hy i (by simp)
    rw [funext h]
    exact step v c
  | @insert i S _ ih =>
    intro y hy ha
    apply good_lin_slot hl hu hc (fun j => (hy j).1) i (hy i)
    intro v c
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h, update_self]
        have hlin := Lin.atom (χ := χ) v c
        exact ⟨hlin.bm_of_meas hc, fun ε he => ⟨_, hlin, by simpa⟩⟩
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h, update_self]
        exact ⟨v, c, rfl⟩
      · rw [update_of_ne h]
        exact ha j (by simp [hj, h])

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAApprox
section
open Filter MeasureTheory Topology
noncomputable section
namespace Dynamics.JointRotation

variable {K M : Type} [AddGroup M] {χ : M → K → Circle}

private theorem lin_zero (label : ∀ m n x, χ (m+n) x = χ m x * χ n x) (x : K) :
    χ 0 x = 1 := by
  apply mul_left_cancel (a := χ 0 x)
  rw [← label,add_zero,mul_one]

private theorem lin_const (label : ∀ m n x, χ (m+n) x = χ m x * χ n x) (c : ℂ) :
    Lin χ (fun _ => c) := by
  simpa only [lin_zero label,Circle.coe_one,mul_one] using Lin.atom (χ := χ) 0 c

private theorem lin_mul (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    {g k : K → ℂ} (h : Lin χ g) (h' : Lin χ k) : Lin χ (g*k) := by
  induction h with
  | atom v c =>
    induction h' with
    | atom w d =>
      convert Lin.atom (χ := χ) (v+w) (c*d) using 1
      funext x
      rw [Pi.mul_apply, label, Circle.coe_mul]
      ring
    | add _ _ i j => rw [mul_add]; exact .add i j
  | add _ _ i j => rw [add_mul]; exact .add i j

private theorem lin_conj (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    {g : K → ℂ} (h : Lin χ g) : Lin χ (star g) := by
  induction h with
  | atom v c =>
    convert Lin.atom (χ := χ) (-v) (starRingEnd ℂ c) using 1
    funext x
    have he : χ (-v) x = (χ v x)⁻¹ := by
      apply mul_right_cancel (b := χ v x)
      rw [← label, neg_add_cancel,lin_zero label,inv_mul_cancel]
    change starRingEnd ℂ (c * (χ v x : ℂ)) = _
    rw [he,map_mul,Circle.coe_inv_eq_conj]
  | add _ _ i j => rw [star_add]; exact .add i j

variable [TopologicalSpace K]

private def linAlg (label : ∀ m n x, χ (m+n) x = χ m x * χ n x) :
    StarSubalgebra ℂ C(K,ℂ) where
  carrier := {g | Lin χ g}
  mul_mem' hg hk := lin_mul label hg hk
  add_mem' hg hk := Lin.add hg hk
  algebraMap_mem' c := lin_const label c
  star_mem' hg := lin_conj label hg

/-- Finite character combinations approximate every bounded measurable observable
in L¹. The label map needs no injectivity or duality hypothesis. -/
theorem approx_lin [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.WeaklyRegular] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (cont : ∀ v, Continuous (fun x => (χ v x : ℂ)))
    (sep : ∀ x y, x ≠ y → ∃ m, χ m x ≠ χ m y)
    {f : K → ℂ} (hf : BM f) : ApproxLin χ μ f := by
  have hs : (linAlg label).SeparatesPoints := by
    intro x y hxy
    obtain ⟨m,hm⟩ := sep x y hxy
    let g : C(K,ℂ) := ⟨fun t => (χ m t : ℂ),cont m⟩
    have h : Lin χ g := by
      simpa only [one_mul] using Lin.atom (χ := χ) m 1
    exact ⟨_,⟨g,h,rfl⟩,Circle.coe_injective.ne hm⟩
  refine ⟨hf, fun ε hε => ?_⟩
  obtain ⟨w,hw,hi⟩ := (hf.int (μ := μ)).exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 2 by positivity)
  let G : C(K,ℂ) := ⟨w,w.continuous⟩
  have hd : G ∈ closure (linAlg label : Set C(K,ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    exact trivial
  obtain ⟨P,hP,hδ⟩ := Metric.mem_closure_iff.mp hd (ε / 2) (by positivity)
  refine ⟨P,hP,?_⟩
  have hbound (x : K) : ‖f x - P x‖ ≤ ‖f x - w x‖ + dist G P := by
    have hdist : ‖w x - P x‖ ≤ dist G P := by
      simpa [dist_eq_norm, G] using (ContinuousMap.dist_apply_le_dist (f := G) (g := P) x)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl hdist)
  have hint : Integrable (fun x => ‖f x - w x‖) μ := ((hf.int (μ := μ)).sub hi).norm
  have hq := integral_mono_of_nonneg (μ := μ) (f := fun x => ‖f x - P x‖)
    (ae_of_all μ (fun _ => norm_nonneg _))
    (hint.add (integrable_const (dist G P))) (ae_of_all μ hbound)
  simp only [Pi.add_apply,Pi.sub_apply] at hq
  rw [integral_add hint (integrable_const _)] at hq
  simp [integral_const] at hq
  exact hq.trans_lt ((add_lt_add_of_le_of_lt hw hδ).trans_eq (add_halves ε))

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JRotationPBound
section
open Filter MeasureTheory Topology MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {ι : Type} [Fintype ι]
variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
variable {ρ : ℕ → (ι → ℤ) → ℝ}
open Function

def pTarget (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (x : X) :=
  ∏ i, proj μ (U i) (f i) x

def pErr (μ : Measure X) (r : (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) : ℝ :=
  ∫ x, ‖average r U f x - pTarget μ U f x‖ ∂μ

def pGood (μ : Measure X) (ρ : ℕ → (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) : Prop :=
  Tendsto (fun n => pErr μ (ρ n) U f) atTop (𝓝 0)

theorem pErr_ge (μ : Measure X) (r : (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) :
    0 ≤ pErr μ r U f := integral_nonneg fun _ => norm_nonneg _

theorem pTarget_max (U : ι → Equiv.Perm X) (hf : ∀ j, BM (f j))
    (B : ι → ℝ) (hB : ∀ j x, ‖f j x‖ ≤ B j) :
    ∀ᵐ x ∂μ, ‖pTarget μ U f x‖ ≤ ∏ i, 2 * B i := by
  filter_upwards [ae_all_iff.mpr (fun i => project_max (μ := μ) (U i) (hf i) (hB i))]
    with x hx
  unfold pTarget
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)

theorem Law.pint (h : Law r) (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i)) :
    Integrable (fun x => ‖average r U f x - pTarget μ U f x‖) μ := by
  choose B _ hb using fun i => (hf i).2
  have hm : Measurable (pTarget μ U f) :=
    Finset.univ.measurable_prod fun i _ =>
      (stronglyMeasurable_condExp.mono (invariants_le (U i))).measurable
  have ht : Integrable (pTarget μ U f) μ :=
    (integrable_const _).mono' hm.aestronglyMeasurable (pTarget_max U hf B hb)
  exact ((h.bm hu hf).int.sub ht).norm
variable [DecidableEq ι]

theorem Law.pErr_bound (h : Law r) (hu : ∀ j, Pres μ (U j)) (hf : ∀ j, BM (f j)) (B : ι → ℝ)
    (hb : ∀ j, 0 ≤ B j) (hB : ∀ j x, ‖f j x‖ ≤ B j) (i : ι)
    {g : X → ℂ} (hg : BM g) :
    pErr μ r U (update f i g) ≤ (∏ j ∈ Finset.univ.erase i, 2 * B j) * 3 * ∫ x, ‖g x‖ ∂μ := by
  let C := ∏ j ∈ Finset.univ.erase i, 2 * B j
  have hc : 0 ≤ C := Finset.prod_nonneg (fun j _ => mul_nonneg (by norm_num) (hb j))
  let H := fun x => ∑' m : ι → ℤ, r m * ‖g ((U i ^ m i) x)‖
  have hT : ∀ᵐ x ∂μ, ‖pTarget μ U (update f i g) x‖ ≤ C * ‖proj μ (U i) g x‖ := by
    filter_upwards [ae_all_iff.mpr (fun j => project_max (μ := μ) (U j) (hf j) (hB j))]
      with x hx
    unfold pTarget
    rw [factor_update f i g (fun j v => proj μ (U j) v x), norm_mul,norm_prod]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hx j)) (norm_nonneg _)
  have hA (x : X) : ‖average r U (update f i g) x‖ ≤ C * H x := by
    obtain ⟨D,_,hD⟩ := hg.2
    have hsum : Summable (fun m : ι → ℤ => r m * ‖g ((U i ^ m i) x)‖) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (h.1 m) (norm_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left (hD _) (h.1 m)) (h.2.summable.mul_right D)
    let W := fun m : ι → ℤ => (r m : ℂ) * ∏ j, update f i g j ((U j ^ m j) x)
    have hw (m) : ‖W m‖ ≤ C * (r m * ‖g ((U i ^ m i) x)‖) := by
      unfold W
      rw [factor_update f i g (fun j v => v ((U j ^ m j) x)), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (h.1 m), norm_mul, norm_prod, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j _ => (hB j _).trans (by linarith [hb j] : B j ≤ 2 * B j))) (norm_nonneg _)) (h.1 _)
    have ht : Summable (fun m => ‖W m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hw (hsum.mul_left C)
    refine (norm_tsum_le_tsum_norm ht).trans ?_
    unfold H
    rw [← tsum_mul_left]
    exact ht.tsum_le_tsum hw (hsum.mul_left C)
  obtain ⟨hI,hJ⟩ := h.single_int i (hu i) hg

  have hj : Integrable (proj μ (U i) g) μ := integrable_condExp
  have hmc : Integrable (fun x => C * H x + C * ‖proj μ (U i) g x‖) μ :=
    (hI.const_mul C).add (hj.norm.const_mul C)
  refine (integral_mono_of_nonneg (ae_of_all μ (fun _ => norm_nonneg _)) hmc
    (hT.mono fun x hx => (norm_sub_le _ _).trans (add_le_add (hA x) hx))).trans ?_
  rw [integral_add (hI.const_mul C) (hj.norm.const_mul C),integral_const_mul,hJ,integral_const_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (project_integral (U i) hg.int) hc)).trans ?_
  dsimp only [C]
  exact le_of_eq (by ring)

theorem Law.pErr_add (h : Law r) (hu : ∀ i, Pres μ (U i)) (hf : ∀ j, BM (f j))
    (i : ι) {g w : X → ℂ} (hg : BM g) (hw : BM w) :
    pErr μ r U (update f i (g + w)) ≤
    pErr μ r U (update f i g) + pErr μ r U (update f i w) := by
  have hg' := bm_update hf i hg
  have hw' := bm_update hf i hw
  have ha (x) : average r U (update f i (g + w)) x =
      average r U (update f i g) x + average r U (update f i w) x := by
    unfold average
    rw [← (h.summable hg' U x).tsum_add (h.summable hw' U x)]
    refine tsum_congr fun m => ?_
    simp only [factor_update f i _ (fun j v => v ((U j ^ m j) x)),Pi.add_apply,mul_add]
  unfold pErr
  rw [← integral_add (h.pint hu hg') (h.pint hu hw')]
  refine integral_mono_ae (h.pint hu (bm_update hf i (hg.add hw)))
    ((h.pint hu hg').add (h.pint hu hw')) ?_
  filter_upwards [condExp_add (hg.int (μ := μ)) hw.int (invariants (U i))] with x hx
  have ht : pTarget μ U (update f i (g + w)) x =
      pTarget μ U (update f i g) x + pTarget μ U (update f i w) x := by
    simp only [pTarget,factor_update f i _ (fun j v => proj μ (U j) v x)]
    unfold proj
    rw [hx,Pi.add_apply,mul_add]
  rw [ha,ht,add_sub_add_comm]
  exact norm_add_le _ _
end Dynamics.JointRotation
end
end

-- Source module Dynamics.JRotationPConvergence
section
open Filter MeasureTheory Topology MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {ι : Type} [Fintype ι]
variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
variable {ρ : ℕ → (ι → ℤ) → ℝ}
open Function
theorem pGood_eigen (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, Eigen μ (U i) (f i)) : pGood μ ρ U f := by
  choose θ hθ using fun i => (hf i).2
  have ha : ∀ᵐ x ∂μ, ∀ i (k : ℤ), f i ((U i ^ k) x) = (θ i : ℂ)^k * f i x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hθ i)
  have fac : ∀ᵐ x ∂μ, ∀ n, average (ρ n) U f x = fourier (ρ n) θ * ∏ i, f i x := by
    filter_upwards [ha] with x hx
    intro n
    unfold average fourier
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    simp only [hx, Finset.prod_mul_distrib,mul_assoc]
  by_cases h : θ = 1
  · subst θ
    have hm : ∀ᵐ x ∂μ, ∀ i, f i x = proj μ (U i) (f i) x :=
      ae_all_iff.mpr fun i => project_fixed (hu i) (hf i).1 (by simpa using hθ i)
    have hz (n) : pErr μ (ρ n) U f = 0 := by
      unfold pErr
      apply integral_eq_zero_of_ae
      filter_upwards [fac,hm] with x hx hxm
      simp only [hx n,(hl n).fourier_one,one_mul,hxm,pTarget,sub_self,norm_zero,Pi.zero_apply]
    unfold pGood
    simp_rw [hz]
    exact tendsto_const_nhds
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    have ht : ∀ᵐ x ∂μ, pTarget μ U f x = 0 := by
      filter_upwards [project_zero (hu j) (hf j).1 hj (hθ j)] with x hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) hx.symm
    choose B _ hb using fun i => (hf i).1.2
    have hb' n : pErr μ (ρ n) U f ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
      unfold pErr
      have hd : ∀ᵐ x ∂μ, ‖average (ρ n) U f x - pTarget μ U f x‖ ≤ ‖fourier (ρ n) θ‖ * ∏ i, B i := by
        filter_upwards [fac,ht] with x hx hz
        rw [hz,sub_zero,hx,norm_mul,norm_prod]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => hb i _)) (norm_nonneg _)
      have hq := integral_mono_of_nonneg (μ := μ)
        (f := fun x => ‖average (ρ n) U f x - pTarget μ U f x‖) (ae_of_all μ (fun _ => norm_nonneg _))
        (integrable_const _) hd
      simpa using hq
    refine squeeze_zero (fun n => pErr_ge μ _ U f) hb' ?_
    simpa using (hF θ h).norm.mul_const (∏ i, B i)
/-- Extend a limit in a single coordinate to its bounded L¹ closure. -/
theorem pGood_slot [DecidableEq ι] (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : Approx μ (U i) (f i))
    (hstep : ∀ g, Eigen μ (U i) g → pGood μ ρ U (update f i g)) : pGood μ ρ U f := by
  have hpoly : ∀ g, Poly μ (U i) g → pGood μ ρ U (update f i g) := by
    intro g p
    induction p with
    | atom h => exact hstep _ h
    | add h k p q =>
      unfold pGood at p q ⊢
      refine squeeze_zero (fun n => pErr_ge _ _ _ _)
        (fun n => (hl n).pErr_add hu hf i h.bm k.bm) ?_
      simpa only [add_zero] using p.add q
  choose B hb hB using fun j => (hf j).2
  let D := (∏ j ∈ Finset.univ.erase i, 2 * B j) * 3
  have hd : 0 ≤ D := mul_nonneg (Finset.prod_nonneg (fun j _ => mul_nonneg (by norm_num) (hb j))) (by norm_num)
  have hd' : 0 < D + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw,hclose⟩ := hi.2 (ε / 2 / (D + 1)) (by positivity)
  have hsmall : D * (∫ x, ‖f i x - w x‖ ∂μ) < ε / 2 := by
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
    have hq := (lt_div_iff₀ hd').mp hclose
    linarith
  have hs := Metric.tendsto_nhds.mp (hpoly w hw) (ε / 2) (by positivity)
  filter_upwards [hs] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pErr_ge _ _ _ _)] at hn ⊢
  have htri := (hl n).pErr_add hu hf i hw.bm ((hf i).sub hw.bm)
  rw [add_sub_cancel,update_eq_self] at htri
  have hbound := (hl n).pErr_bound hu hf B hb hB i ((hf i).sub hw.bm)
  exact htri.trans_lt ((add_lt_add hn (hbound.trans_lt hsmall)).trans_eq (add_halves ε))

/-- The proof uses a separate eigenfunction approximation for each input, with
no joint eigenspace, common rotation or commutation hypothesis. -/
theorem pGood_approx (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, Approx μ (U i) (f i)) : pGood μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → X → ℂ,
      (∀ i, Approx μ (U i) (y i)) → (∀ i ∉ S, Eigen μ (U i) (y i)) → pGood μ ρ U y by
    exact hh Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    exact pGood_eigen hl hF hu (fun i => hy i (by simp))
  | @insert i S _ ih =>
    intro y hy ha
    apply pGood_slot hl hu (fun j => (hy j).1) i (hy i)
    intro g hg
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h,update_self]
        exact (Poly.atom hg).approx
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h,update_self]
        exact hg
      · rw [update_of_ne h]
        exact ha j (by simp [hj,h])
end Dynamics.JointRotation
end
end

-- Source module Dynamics.JRotationInvariant
section
open Filter MeasureTheory Topology MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {ι : Type} [Fintype ι]
variable {r : (ι → ℤ) → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
variable {ρ : ℕ → (ι → ℤ) → ℝ}
open Function

/-- The Fourier criterion gives the product of the individual invariant projections
without ergodicity or commutation, when all inputs are individually approximable
in L¹ by finite sums of bounded eigenfunctions. -/
theorem invariant_limit (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0))
    (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, Approx μ (U i) (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := pGood_approx hl hF hu hf
  have hb i := (hf i).1
  choose B _ hB using fun i => (hb i).2
  let C := (∏ i, B i) + (∏ i, 2 * B i)
  have hd (n) : (∫ x, ‖average (ρ n) U f x - pTarget μ U f x‖ ^ 2 ∂μ) ≤ C * pErr μ (ρ n) U f := by
    unfold pErr
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all μ fun x => sq_nonneg _)
      (((hl n).pint hu hb).const_mul C) ?_
    filter_upwards [pTarget_max (μ := μ) U hb B hB] with x hx
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add ((hl n).sum_bound hB U x).2 hx))
      (norm_nonneg _)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hd ?_
  unfold pGood at h
  simpa using h.const_mul C

/-- All translations of compact subgroups of products of circles. No assumption
that generators are dense. The target consists of actual conditional expectations. -/
theorem torus_invariant_limit {κ : Type} [Countable κ] (K : Subgroup (κ → Circle))
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K)
    [IsProbabilityMeasure ν] [ν.WeaklyRegular] [ν.IsMulLeftInvariant]
    (a : ι → K) (g : ι → K → ℂ) (hg : ∀ i, BM (g i))
    (hl : ∀ n, Law (ρ n))
    (hF : ∀ θ : ι → Circle, θ ≠ 1 → Tendsto (fun n => fourier (ρ n) θ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) (fun i => MulAction.toPermHom K K (a i)) g x -
      ∏ i, ν[g i|invariants (fun y => a i * y)] x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  refine invariant_limit hl hF ?_ (fun i => torus_approx K ν (a i) (hg i))
  intro i n
  rw [← map_zpow]
  exact measurePreserving_mul_left ν _
end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAMoving
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]
    {ρ : ℕ → Times ι → ℝ}

theorem moving_good (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (μ : Measure K) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {L : ι → K ≃+ K} {b : ι → K} {a : ι → G}
    (aff : ∀ i x, U i x = b i + L i x)
    (dual : ∀ i v y, χ v (L i y) = χ ((a i) • v) y)
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : ι → M) (i : ι) (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite) :
    Good μ ρ U (fun j x => (χ (u j) x : ℂ)) ∧
      target μ (fun j x => (χ (u j) x : ℂ)) = 0 := by
  have hn : u i ≠ 0 := by
    intro hz
    apply inf
    simp [hz]
  have hz : target μ (fun j x => (χ (u j) x : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (affine_character_zero μ value sep hn)
  have hp (j) : Measurable ⇑(U j) := by simpa using (hu j 1).measurable
  have hm (j) : Measurable ⇑(U j)⁻¹ := by simpa using (hu j (-1)).measurable
  refine ⟨good_of_square h hu (fun j => ⟨hf (u j),1,zero_le_one,
    fun x => (Circle.norm_coe _).le⟩) hz ?_,hz⟩
  intro ε hε
  exact (weighted_affine h hc μ value label sep aff dual hp hm hf u i inf ε hε).mono
    fun _ l => l (fun _ => 1) (by simp)

omit [AddCommGroup K] [MeasurableAdd K] in
theorem Poly.scalar_approx {μ : Measure K} {V : Equiv.Perm K} {g : K → ℂ}
    (p : Poly μ V g) (c : ℂ) : Approx μ V (fun x => c * g x) := by
  have h : Poly μ V (fun x => c * g x) := (Poly.atom (Eigen.const μ V c)).mul p
  exact ⟨h.bm, fun ε hε => ⟨_,h, by simpa⟩⟩

omit [AddCommGroup K] [MeasurableAdd K] in
theorem Good.project_of_zero {μ : Measure K} {U : ι → Equiv.Perm K} {f : ι → K → ℂ}
    (h : Good μ ρ U f) (hz : target μ f = 0) (c : ι → ℂ)
    (i : ι) (z : (fun _ => (0 : ℂ)) =ᵐ[μ] proj μ (U i) (fun x => c i * f i x)) :
    pGood μ ρ U (fun j x => c j * f j x) := by
  let F : ι → K → ℂ := fun j x => c j * f j x
  have ht : target μ F = 0 := by
    unfold target F
    simp only [integral_const_mul,Finset.prod_mul_distrib]
    rw [show (∏ i, ∫ x, f i x ∂μ) = 0 from hz, mul_zero]
  have e : ∀ r, pErr μ r U F = err μ r U F := by
    intro r
    unfold pErr err
    apply integral_congr_ae
    filter_upwards [z] with x hx
    rw [ht,show pTarget μ U F x = 0 from Finset.prod_eq_zero (Finset.mem_univ i) hx.symm]
  unfold pGood
  change Tendsto (fun n => pErr μ (ρ n) U F) _ _
  simp only [e]
  exact h.scale_slots c

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAOrbit
section
/-! A finite orbit on the dual gives a twisted return of the character.
Finite Fourier projection resolves that return into bounded eigenfunctions. -/

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation

private theorem cyclic_return {M G : Type} [CommGroup G] [AddCommGroup M]
    [DistribMulAction G M] (a : G) (u : M)
    (fin : (Set.range fun n : ℤ => (a ^ n) • u).Finite) :
    ∃ n : ℕ, 0 < n ∧ (a ^ n) • u = u := by
  letI := fin.fintype
  let f : ℕ → Set.range (fun n : ℤ => (a ^ n) • u) :=
    fun n => ⟨(a ^ n) • u, n, by simp only [zpow_natCast]⟩
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have step (s t : ℕ) (hst : s < t) (he : f s = f t) :
      ∃ n : ℕ, 0 < n ∧ (a ^ n) • u = u := by
    refine ⟨t-s,Nat.sub_pos_of_lt hst,?_⟩
    have hh : (a ^ t) • u = (a ^ s) • u := congrArg Subtype.val he.symm
    rw [show t = s + (t-s) by omega,pow_add,mul_smul] at hh
    exact MulAction.injective (a^s) hh
  rcases lt_or_gt_of_ne hij with h|h
  · exact step i j h e
  · exact step j i h e.symm

private theorem phases {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ q : ℕ → Circle, (∀ j, (q j : ℂ) ^ n * (z : ℂ) = 1) ∧
      (∀ k, 0 < k → k < n → ∑ j ∈ range n, (q j : ℂ) ^ k = 0) := by
  let r := Circle.exp (Complex.arg (↑z⁻¹ : ℂ) / n)
  let w := Circle.exp (2 * Real.pi / n)
  have hw : IsPrimitiveRoot (w : ℂ) n := by
    unfold w
    rw [Circle.coe_exp,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,div_mul_eq_mul_div]
    exact Complex.isPrimitiveRoot_exp n hn.ne'
  have hr : (r : ℂ) ^ n * (z : ℂ) = 1 := by
    have h : (r : ℂ) ^ n = (↑z⁻¹ : ℂ) := by
      unfold r
      rw [Circle.coe_exp,← Complex.exp_nat_mul,← Complex.ofReal_natCast,
        ← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (by positivity),
        ← Circle.coe_exp,Circle.exp_arg]
    rw [h,Circle.coe_inv,inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  refine ⟨fun j => r * w^j,?_,?_⟩
  · intro j
    have h : (↑(w^j) : ℂ) = (w : ℂ) ^ j := map_pow Circle.coeHom w j
    rw [Circle.coe_mul,h,mul_pow,← pow_mul,mul_comm j,pow_mul,hw.pow_eq_one,
      one_pow,mul_one,hr]
  · intro k hk hkn
    have he (j : ℕ) : (↑(r * w^j) : ℂ) ^ k = (r : ℂ) ^ k * ((w : ℂ) ^ k) ^ j := by
      have h : (↑(w^j) : ℂ) = (w : ℂ) ^ j := map_pow Circle.coeHom w j
      rw [Circle.coe_mul,h,mul_pow,← pow_mul,mul_comm j,pow_mul]
    simp_rw [he,← mul_sum]
    have h := geom_sum_mul ((w : ℂ) ^ k) n
    rw [← pow_mul,mul_comm k,pow_mul,hw.pow_eq_one,one_pow,sub_self] at h
    rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr
      (hw.pow_ne_one_of_pos_of_lt hk hkn)),mul_zero]

variable {X : Type} [MeasurableSpace X] {U : Equiv.Perm X} {f : X → ℂ}

private theorem eigen_step (μ : Measure X) (hf : BM f) (q : Circle)
    (h : ∀ x, (q : ℂ) * f (U x) = f x) : Eigen μ U f := by
  have hp : ∀ (n : ℕ) (x : X), f ((U^n) x) = (↑q⁻¹ : ℂ) ^ n * f x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ' U,Equiv.Perm.mul_apply,pow_succ',mul_assoc,← ih,Circle.coe_inv,
        eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero q)]
      exact h _
  refine ⟨hf,q⁻¹,fun n => ae_of_all μ fun x => ?_⟩
  cases n with
  | ofNat k => simpa using hp k x
  | negSucc k =>
    rw [zpow_negSucc,zpow_negSucc,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (Circle.coe_ne_zero _))]
    have he := hp (k+1) ((U^(k+1))⁻¹ x)
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at he
    exact he.symm

private theorem poly_sum (μ : Measure X) (s : Finset ℕ) (g : ℕ → X → ℂ)
    (h : ∀ j, Eigen μ U (g j)) : Poly μ U (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    apply Poly.atom
    refine ⟨⟨measurable_const,0,le_rfl,fun x => by simp⟩,1,fun n => ae_of_all μ ?_⟩
    intro x
    simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (Poly.atom (h i)).add ih

/-- Bounded measurable observables with a scalar unitary return have
a finite expansion in bounded eigenfunctions. This is a pointwise
identity and requires no invariance or finiteness of the measure. -/
theorem twisted_poly (μ : Measure X) (hu : Measurable ⇑U) (hf : BM f)
    {n : ℕ} (hn : 0 < n) (z : Circle)
    (per : ∀ x, f ((U^n) x) = (z : ℂ) * f x) : Poly μ U f := by
  obtain ⟨q,hq,hzero⟩ := phases hn z
  let F (j k : ℕ) (x : X) := (q j : ℂ)^k * f ((U^k) x)
  let g (j : ℕ) (x : X) := (∑ k ∈ range n, F j k x) / (n : ℂ)
  have bm (j : ℕ) : BM (g j) := by
    obtain ⟨hm,B,hB,hb⟩ := hf
    refine ⟨?_, (∑ _k ∈ range n, B) / ‖(n : ℂ)‖, by positivity, ?_⟩
    · refine Measurable.div ((range n).measurable_sum fun k _ =>
        measurable_const.mul (hm.comp ?_)) measurable_const
      rw [Equiv.Perm.coe_pow]
      exact hu.iterate k
    · intro x
      unfold g
      rw [norm_div]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
        (sum_le_sum fun k _ => ?_)) (norm_nonneg _)
      unfold F
      rw [norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
      exact hb _
  have eig (j : ℕ) : Eigen μ U (g j) := by
    apply eigen_step μ (bm j) (q j)
    intro x
    have hstep (k : ℕ) : (q j : ℂ) * F j k (U x) = F j (k+1) x := by
      unfold F
      rw [pow_succ' (q j : ℂ),pow_succ U,Equiv.Perm.mul_apply,mul_assoc]
    have hlast : F j n x = F j 0 x := by
      unfold F
      rw [per,← mul_assoc,hq,pow_zero,pow_zero,Equiv.Perm.one_apply]
    have heq := (sum_range_succ' (fun k => F j k x) n).symm.trans
      (sum_range_succ (fun k => F j k x) n)
    rw [hlast] at heq
    unfold g
    rw [← mul_div_assoc,mul_sum]
    simp_rw [hstep]
    rw [add_right_cancel heq]
  have recombine : (∑ j ∈ range n, g j) = f := by
    funext x
    rw [Finset.sum_apply]
    unfold g
    rw [← sum_div,sum_comm,sum_eq_single 0]
    · simp only [F,pow_zero,Equiv.Perm.one_apply,one_mul,sum_const,card_range,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
    · intro k hk hne
      unfold F
      rw [← sum_mul,hzero k (Nat.pos_of_ne_zero hne) (mem_range.mp hk),zero_mul]
    · exact fun h => False.elim (h (mem_range.mpr hn))
  exact recombine ▸ poly_sum μ (range n) g eig

variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [CommGroup G]
    [AddCommGroup M] [DistribMulAction G M]

/-- Finite-orbit characters of an affine map are finite eigenfunction sums. -/
theorem finite_affine_poly (μ : Measure K) {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    {U : Equiv.Perm K} {L : K ≃+ K} {b : K} {a : G}
    (aff : ∀ x, U x = b + L x)
    (dual : ∀ v y, χ v (L y) = χ (a • v) y)
    (hu : Measurable ⇑U) (hf : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (u : M) (fin : (Set.range fun n : ℤ => (a ^ n) • u).Finite) :
    Poly μ U (fun x => (χ u x : ℂ)) := by
  obtain ⟨n,hn,ret⟩ := cyclic_return a u fin
  apply twisted_poly μ hu _ hn (χ u ((U^n) 0))
  · intro x
    simpa only [zpow_natCast,ret] using affine_pullback value aff dual (n : ℤ) u x
  · exact ⟨hf u,1,zero_le_one,fun x => (Circle.norm_coe _).le⟩

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAPGood
section
open Filter MeasureTheory Topology Function MeasurableSpace
noncomputable section
namespace Dynamics.JointRotation
variable {ι K M : Type} [Fintype ι] [MeasurableSpace K]
variable {μ : Measure K} [IsProbabilityMeasure μ] {U : ι → Equiv.Perm K}
variable {f : ι → K → ℂ} {ρ : ℕ → (ι → ℤ) → ℝ}

private theorem Lin.pbm_of_meas {χ : M → K → Circle} {g}
    (h : Lin χ g) (hc : ∀ v, Measurable (fun x => (χ v x : ℂ))) : BM g := by
  induction h with
  | atom v c =>
    exact ⟨measurable_const.mul (hc v), ‖c‖, norm_nonneg _, fun x => by simp [norm_mul]⟩
  | add _ _ i j => exact i.add j

/-- Extend the limit in one coordinate from unit-modulus functions with
arbitrary complex coefficients to bounded functions in their L¹ closure. -/
private theorem pGood_lin_slot [DecidableEq ι] {χ : M → K → Circle}
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hc : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (hf : ∀ j, BM (f j)) (i : ι) (hi : ApproxLin χ μ (f i))
    (hstep : ∀ v c, pGood μ ρ U (update f i (fun x => c * (χ v x : ℂ)))) :
    pGood μ ρ U f := by
  have hpoly : ∀ g, Lin χ g → pGood μ ρ U (update f i g) := by
    intro g p
    induction p with
    | atom v c => exact hstep v c
    | add h k p q =>
      unfold pGood at p q ⊢
      refine squeeze_zero (fun n => pErr_ge _ _ _ _)
        (fun n => (hl n).pErr_add hu hf i (h.pbm_of_meas hc) (k.pbm_of_meas hc)) ?_
      simpa only [add_zero] using p.add q
  choose B hb hB using fun j => (hf j).2
  let D := (∏ j ∈ Finset.univ.erase i, 2 * B j) * 3
  have hd : 0 ≤ D := mul_nonneg (Finset.prod_nonneg (fun j _ => mul_nonneg (by norm_num) (hb j))) (by norm_num)
  have hd' : 0 < D + 1 := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨w,hw,hclose⟩ := hi.2 (ε / 2 / (D + 1)) (by positivity)
  have hsmall : D * (∫ x, ‖f i x - w x‖ ∂μ) < ε / 2 := by
    have hn : 0 ≤ (∫ x, ‖f i x - w x‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
    have hq := (lt_div_iff₀ hd').mp hclose
    linarith
  have hs := Metric.tendsto_nhds.mp (hpoly w hw) (ε / 2) (by positivity)
  have hw' := hw.pbm_of_meas hc
  filter_upwards [hs] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pErr_ge _ _ _ _)] at hn ⊢
  have htri := (hl n).pErr_add hu hf i hw' ((hf i).sub hw')
  rw [add_sub_cancel, update_eq_self] at htri
  have hbound := (hl n).pErr_bound hu hf B hb hB i ((hf i).sub hw')
  exact htri.trans_lt ((add_lt_add hn (hbound.trans_lt hsmall)).trans_eq (add_halves ε))

/-- Coordinatewise L¹ density suffices. This reduction to character inputs
does not require any character to be an eigenfunction of the transformations. -/
theorem pGood_lin {χ : M → K → Circle}
    (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (hc : ∀ v, Measurable (fun x => (χ v x : ℂ)))
    (hf : ∀ i, ApproxLin χ μ (f i))
    (step : ∀ v : ι → M, ∀ c : ι → ℂ,
      pGood μ ρ U (fun i x => c i * (χ (v i) x : ℂ))) :
    pGood μ ρ U f := by
  classical
  suffices hh : ∀ S : Finset ι, ∀ y : ι → K → ℂ,
      (∀ i, ApproxLin χ μ (y i)) →
      (∀ i ∉ S, ∃ v, ∃ c : ℂ, y i = fun x => c * (χ v x : ℂ)) → pGood μ ρ U y by
    exact hh Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose v c h using fun i => hy i (by simp)
    rw [funext h]
    exact step v c
  | @insert i S _ ih =>
    intro y hy ha
    apply pGood_lin_slot hl hu hc (fun j => (hy j).1) i (hy i)
    intro v c
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h, update_self]
        have hlin := Lin.atom (χ := χ) v c
        exact ⟨hlin.pbm_of_meas hc, fun ε he => ⟨_, hlin, by simpa⟩⟩
      · rw [update_of_ne h]
        exact hy j
    · intro j hj
      by_cases h : j = i
      · rw [h, update_self]
        exact ⟨v, c, rfl⟩
      · rw [update_of_ne h]
        exact ha j (by simp [hj, h])

/-- Boundedness upgrades convergence of the L¹ error to convergence in L².
The limit is the product of the individual invariant conditional expectations. -/
theorem pGood.sq (h : pGood μ ρ U f) (hl : ∀ n, Law (ρ n))
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  choose B _ hB using fun i => (hf i).2
  let C := (∏ i, B i) + (∏ i, 2 * B i)
  have hd (n) : (∫ x, ‖average (ρ n) U f x - pTarget μ U f x‖ ^ 2 ∂μ) ≤ C * pErr μ (ρ n) U f := by
    unfold pErr
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all μ fun x => sq_nonneg _)
      (((hl n).pint hu hf).const_mul C) ?_
    filter_upwards [pTarget_max (μ := μ) U hf B hB] with x hx
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add ((hl n).sum_bound hB U x).2 hx))
      (norm_nonneg _)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hd ?_
  unfold pGood at h
  simpa using h.const_mul C

end Dynamics.JointRotation
end
end

-- Source module Dynamics.JAInvariant
section
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {K G M : Type} [AddCommGroup K] [MeasurableSpace K] [MeasurableAdd K]
    [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]
    {ρ : ℕ → Times ι → ℝ}

variable [TopologicalSpace K] [CompactSpace K] [T2Space K] [BorelSpace K]
open MeasurableSpace

/-- Invariant-field limit for compact abelian affine systems with a faithful
commuting action on the separating characters, without individual ergodicity. -/
theorem affine_invariant_limit (h : ∀ n, Law (ρ n)) (hc : Cancels ρ)
    (μ : Measure K) [μ.WeaklyRegular] [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    {χ : M → K → Circle}
    (value : ∀ m x y, χ m (x+y) = χ m x * χ m y)
    (label : ∀ m n x, χ (m+n) x = χ m x * χ n x)
    (sep : ∀ m, m ≠ 0 → ∃ x, χ m x ≠ 1)
    {U : ι → Equiv.Perm K} {L : ι → K ≃+ K} {b : ι → K} {a : ι → G}
    (aff : ∀ i x, U i x = b i + L i x)
    (dual : ∀ i v y, χ v (L i y) = χ ((a i) • v) y)
    (cont : ∀ v, Continuous (fun x => (χ v x : ℂ)))
    (points : ∀ x y, x ≠ y → ∃ m, χ m x ≠ χ m y)
    (hu : ∀ i, Pres μ (U i))
    (f : ι → K → ℂ) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ i, μ[f i|invariants (U i)] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hm v := (cont v).measurable
  apply pGood.sq _ h hu hf
  apply pGood_lin h hu hm (fun i => approx_lin μ label cont points (hf i))
  intro u c
  by_cases fin : ∀ i, (Set.range fun n : ℤ => (a i ^ n) • u i).Finite
  · apply pGood_approx h hc hu
    intro i
    have hp : Measurable ⇑(U i) := by simpa using (hu i 1).measurable
    exact (finite_affine_poly μ value (aff i) (dual i) hp hm (u i) (fin i)).scalar_approx (c i)
  · obtain ⟨i,inf⟩ := not_forall.mp fin
    obtain ⟨good,hz⟩ := moving_good h hc μ value label sep aff dual hu hm u i inf
    exact good.project_of_zero hz c i
      (infinite_project_zero μ value label sep (aff i) (dual i) (hu i) hm (u i) inf (c i))

end Dynamics.JointRotation
end
end
