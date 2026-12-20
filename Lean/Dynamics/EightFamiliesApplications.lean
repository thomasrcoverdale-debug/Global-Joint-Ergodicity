import Dynamics.EightFamiliesWeights
import Dynamics.ThirdCenter
import Dynamics.EightFamiliesErgodic
import Dynamics.EightFamiliesStatements
import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The order-two vanishing consequence
For an ergodic map the recursive definition of the fourth power of the
order-two seminorm uses the mean square of scalar correlations. The
implication from this scalar criterion to orthogonality works for any
invertible measure-preserving transformation. -/
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1600
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℂ}

def CorrelationZero (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ range N, ‖corr2 μ T T g g (n,0)‖ ^ 2) / (N:ℝ)) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
theorem CorrelationZero.twist (h : CorrelationZero μ T g) (z : Circle) :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ range N,
      ((z:ℂ)⁻¹)^n * corr2 μ T T g g (n,0)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by simpa only [Real.sqrt_zero] using h.sqrt)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),inv_mul_eq_div]
  have le := Kuca.mean_norm N (fun n => ((z:ℂ)⁻¹)^n * corr2 μ T T g g (n,0))
  have hp : 0 ≤ ∑ n ∈ range N, ‖corr2 μ T T g g (n,0)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,norm_inv,
    Circle.norm_coe,inv_one,one_pow,one_mul] at le
  simpa only [Kuca.mean,norm_div,Complex.norm_natCast,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] using le

omit [IsProbabilityMeasure μ] in
theorem CorrelationZero.off (h : CorrelationZero μ T g) (ht : Pres μ T)
    (hf : MemLp g 2 μ) : OffKronecker μ T g := by
  intro z v hv
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  let F := hf.toLp g
  let S := Lp.compMeasurePreservingₗᵢ ℂ T hp (p := 2) (E := ℂ)
  let a := (z:ℂ)⁻¹
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := a • S.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro x
    change ‖a • S x‖ ≤ 1 * ‖x‖
    rw [norm_smul,show ‖a‖ = 1 by simp [a],S.norm_map]
  have happ (w : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, A w x = a * w (T x) := by
    change ∀ᵐ x ∂μ, (a • S w : Lp ℂ 2 μ) x = _
    filter_upwards [Lp.coeFn_smul a (S w),Lp.coeFn_compMeasurePreserving w hp] with x hx hy
    exact hx.trans (congrArg (a * ·) hy)
  have hiter (n : ℕ) : ∀ᵐ x ∂μ, A^[n] F x = a^n * g ((T ^ n) x) := by
    induction n with
    | zero => simpa using hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [happ (A^[n] F),hp.quasiMeasurePreserving.tendsto_ae.eventually ih]
        with x hx hy
      rw [hx,pow_succ',pow_succ T,Equiv.Perm.mul_apply,mul_assoc]
      exact congrArg (a * ·) hy
  have inner_eq (w : Lp ℂ 2 μ) : ⟪F,w⟫_ℂ = ∫ x, w x * conj (g x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [RCLike.inner_apply]
    exact congrArg (w x * ·) (congrArg conj hx)
  let K := LinearMap.eqLocus A 1
  let P := K.orthogonalProjection F
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection hn F
  have lim := (tendsto_const_nhds (x := F)).inner (𝕜 := ℂ) hav
  have hz : ⟪F,(P : Lp ℂ 2 μ)⟫_ℂ = 0 := by
    refine tendsto_nhds_unique (lim.congr fun N => ?_) (h.twist z)
    simp only [birkhoffAverage,birkhoffSum,id_eq,inner_smul_right,inner_sum]
    apply congrArg ((N:ℂ)⁻¹ * ·)
    refine sum_congr rfl fun n _ => ?_
    rw [inner_eq,corr2,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hiter n] with x hx
    simp only [hx,zpow_zero,zpow_natCast,Equiv.Perm.one_apply,mul_assoc,a]
  have hpz : (P : Lp ℂ 2 μ) = 0 := by
    have eq := K.orthogonalProjection_inner_eq_zero F _ P.property
    rw [inner_sub_left, hz, zero_sub, neg_eq_zero] at eq
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp eq
  have hfix : v ∈ K := by
    change A v = v
    apply Lp.ext
    filter_upwards [happ v,hv] with x hx hy
    rw [hx,hy,show a = (z:ℂ)⁻¹ from rfl,inv_mul_cancel_left₀ (Circle.coe_ne_zero z)]
  have eq := K.orthogonalProjection_inner_eq_zero F v hfix
  rw [hpz,sub_zero,inner_eq] at eq
  exact eq

end Dynamics.JointRotation.Sequences
end


/-! # A zero order-two seminorm forces uniform weighted vanishing
We use the recursion with positive shifts, conditioning the single
correlation on the invariant field before taking the squared norm. -/
open MeasureTheory MeasurableSpace Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1600
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℂ}

def ZeroU2 (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ range N, ∫ x,
    ‖μ[fun y => g ((T ^ (n+1)) y) * conj (g y)|invariants T] x‖ ^ 2 ∂μ) /
    (N:ℝ)) atTop (𝓝 0)

theorem ZeroU2.correlation (hz : ZeroU2 μ T g) (ht : Pres μ T) (hg : EssentialTest μ g) :
    CorrelationZero μ T g := by
  let u (n : ℕ) := ‖corr2 μ T T g g (n,0)‖ ^ 2
  have hh (n : ℕ) : u (n+1) ≤ ∫ x,
      ‖μ[fun y => g ((T ^ (n+1)) y) * conj (g y)|invariants T] x‖ ^ 2 ∂μ := by
    let v (x : X) := g ((T ^ (n+1)) x) * conj (g x)
    let p := μ[v|invariants T]
    have hn : MeasurePreserving ⇑(T ^ (n+1)) μ μ := by simpa using ht (n+1:ℕ)
    have mv : MemLp v 2 μ := by
      obtain ⟨mg,C,hC,bg⟩ := hg
      have a := mg.comp_quasiMeasurePreserving hn.quasiMeasurePreserving
      refine MemLp.of_bound (a.mul (Complex.continuous_conj.measurable.comp_aemeasurable mg)
        ).aestronglyMeasurable (C*C) ?_
      filter_upwards [bg,hn.quasiMeasurePreserving.ae bg] with x h₁ h₂
      change ‖g ((T ^ (n+1)) x) * conj (g x)‖ ≤ C*C
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul h₂ h₁ (norm_nonneg _) hC
    have mp : MemLp p 2 μ :=
      (memLp_congr_ae (mv.condExpL2_ae_eq_condExp (𝕜 := ℂ) (invariants_le T))).mp (Lp.memLp _)
    have ip : Integrable p μ := integrable_condExp
    have j := (convexOn_pow 2).map_integral_le (continuous_pow _).continuousOn
      isClosed_Ici (ae_of_all μ (fun x => norm_nonneg (p x))) ip.norm mp.norm.integrable_sq
    have eq : corr2 μ T T g g ((n+1:ℕ),0) = ∫ x, p x ∂μ := by
      unfold p
      rw [integral_condExp (invariants_le T)]
      simp only [v,corr2,zpow_natCast,zpow_zero,Equiv.Perm.one_apply]
    unfold u
    rw [eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm p) 2).trans j
  have h : Tendsto (fun N : ℕ => (∑ n ∈ range N, u (n+1)) / (N:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun N => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)) (fun N => div_le_div_of_nonneg_right
      (sum_le_sum (fun n _ => hh n)) (Nat.cast_nonneg _)) hz
  have first : Tendsto (fun N : ℕ => u 0 / ((N+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))
  unfold CorrelationZero
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (by simpa only [add_zero] using h.add first)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  change (∑ n ∈ range (N+1), u n) / ((N+1:ℕ):ℝ) ≤ _
  rw [sum_range_succ',add_div]
  refine add_le_add ?_ le_rfl
  exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    (by exact_mod_cast Nat.le_succ N)

theorem off_projection {ι : Type} {U : ι → Equiv.Perm X} {i : ι}
    (h : OffKronecker μ (U i) g) (he : ∀ i, Ergodic (U i) μ)
    (hi : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (hg : EssentialTest μ g) : μ[g|eigenField μ U] =ᵐ[μ] 0 := by
  obtain ⟨u,hu,eg⟩ := hg.represent
  obtain ⟨c,f,hc,mf,bf,e⟩ := normalize_bm hu
  rw [e] at eg
  have hf : OffKronecker μ (U i) f := by
    intro z v hv
    have eq : (∫ x, v x * conj (g x) ∂μ) =
        conj c * (∫ x, v x * conj (f x) ∂μ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (eg.mono fun x hx => by
        simp only [hx,Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm])
    exact (mul_eq_zero.mp (eq.symm.trans (h z v hv))).resolve_left (by simpa using hc)
  refine (condExp_congr_ae eg).trans ((condExp_smul c f (eigenField μ U)).trans ?_)
  filter_upwards [hf.condExp_eq_zero he hi co mf bf] with x hx
  simp [hx]

variable {ι : Type} [Fintype ι] {a : ι → ℕ → ℤ}
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

def Vanishes (a : ι → ℕ → ℤ) (μ : Measure X) (U : ι → Equiv.Perm X)
    (f : ι → X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
    Real.sqrt (∫ x, ‖sequenceAverage a N w U f x‖ ^ 2 ∂μ) < ε

omit [IsProbabilityMeasure μ] in
theorem Weighted.vanishes {p : ι → X → ℂ} (h : Weighted a μ U f p)
    (i : ι) (hi : Pres μ (U i)) (hz : p i =ᵐ[μ] 0) : Vanishes a μ U f := by
  intro ε hε
  filter_upwards [h ε hε] with N hN w hw
  refine lt_of_eq_of_lt (congrArg Real.sqrt (integral_congr_ae ?_)) (hN w hw)
  have ee : ∀ᵐ x ∂μ, ∀ n : ℕ, p i ((U i ^ a i (n+1)) x) = 0 :=
    ae_all_iff.mpr fun n => (hi _).quasiMeasurePreserving.ae hz
  filter_upwards [ee] with x hx
  have e (n : ℕ) : (∏ j, p j ((U j ^ a j (n+1)) x)) = 0 :=
    prod_eq_zero (mem_univ i) (hx n)
  simp [sequenceAverage,e]

theorem vanishes_of_zeroU2 (h : Fourier a)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, EssentialTest μ (f i))
    (i : ι) (hz : ZeroU2 μ (U i) (f i)) : Vanishes a μ U f := by
  have pr := Pres.of_ergodic (he i) (hi i)
  have mem : MemLp (f i) 2 μ := by
    obtain ⟨mf,C,_,bf⟩ := hf i
    exact MemLp.of_bound mf.aestronglyMeasurable C bf
  exact ((both_iff a).mpr h μ U he hi co f hf).2.vanishes i pr
    (off_projection ((hz.correlation pr (hf i)).off pr mem) he hi co (hf i))

theorem three_families {s : ℕ} {a : Fin s → ℕ → ℤ} {U : Fin s → Equiv.Perm X}
    {f : Fin s → X → ℂ} (h : FamilyRotationTests) (ha : Family a)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, EssentialTest μ (f i)) :
    InvariantLimit a μ U f ∧ Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]) ∧
      (∀ i, ZeroU2 μ (U i) (f i) → Vanishes a μ U f) := by
  have hc := cyclic_necessary (h s a ha)
  exact ⟨(individual_limits hc he hi co hf).1,(individual_limits hc he hi co hf).2,
    vanishes_of_zeroU2 hc he hi co hf⟩

end Dynamics.JointRotation.Sequences
end


/-! # Passing from ergodic fibers to the ambient probability law

The joint conditioning field need only be invariant under each map. If
each map is ergodic on almost every conditional law, the conditional mean
on that field gives the invariant projection for each individual map.
No measurable choices of eigenvectors or points of fibers are used. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1600
variable {X : Type} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {g : X → ℂ}

theorem integrate_laws {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : X → E} (hm : m ≤ m₀) (hv : Integrable v μ) :
    (∫ x, ∫ y, v y ∂condExpKernel μ m x ∂μ) = ∫ y, v y ∂μ :=
  (integral_congr_ae (condExp_ae_eq_integral_condExpKernel hm hv).symm).trans
    (integral_condExp hm)

variable (m) in
def localMean (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℂ) (x : X) : ℂ := ∫ y, g y ∂condExpKernel μ m x

variable (m) in
theorem localMean_bound (μ : Measure X) [IsProbabilityMeasure μ]
    {C : ℝ} (b : ∀ x, ‖g x‖ ≤ C) (x : X) : ‖localMean m μ g x‖ ≤ C := by
  simpa [localMean] using
    (norm_integral_le_of_norm_le_const (μ := condExpKernel μ m x) (ae_of_all _ b))

theorem localMean_bm (μ : Measure X) [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hg : BM g) :
    BM (localMean m μ g) := by
  obtain ⟨mg,C,hC,b⟩ := hg
  exact ⟨(mg.stronglyMeasurable.integral_condExpKernel.mono hm).measurable,C,hC,
    localMean_bound m μ b⟩

theorem localMean_constant (sub : m ≤ invariants T) (hg : BM g) :
    ∀ᵐ x ∂μ, Ergodic T (condExpKernel μ m x) →
      localMean m μ g =ᵐ[condExpKernel μ m x] fun _ => localMean m μ g x := by
  have hm := sub.trans (invariants_le T)
  let b := localMean m μ g
  have mb : StronglyMeasurable[m] b := hg.1.stronglyMeasurable.integral_condExpKernel
  have hb : BM b := localMean_bm μ hm hg
  have eq := condExp_ae_eq_integral_condExpKernel hm (hb.int (μ := μ))
  rw [condExp_of_stronglyMeasurable hm mb hb.int] at eq
  filter_upwards [eq] with x hx he
  have u := invariant_ae_mean he b
  rw [condExp_of_stronglyMeasurable (invariants_le T) (mb.mono sub) hb.int,← hx] at u
  exact u

theorem localMean_projection (sub : m ≤ invariants T)
    (erg : ∀ᵐ x ∂μ, Ergodic T (condExpKernel μ m x)) (hg : BM g) :
    localMean m μ g =ᵐ[μ] μ[g|invariants T] := by
  have hm := sub.trans (invariants_le T)
  let b := localMean m μ g
  have mb : StronglyMeasurable[m] b := hg.1.stronglyMeasurable.integral_condExpKernel
  have hb : BM b := localMean_bm μ hm hg
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hg.int
    (fun _ _ _ => hb.int.integrableOn) ?_ (mb.mono sub).aestronglyMeasurable
  intro s hs _
  have ms := invariants_le T s hs
  rw [← integral_indicator ms,← integral_indicator ms,
    ← integrate_laws hm (hb.int.indicator ms),← integrate_laws hm (hg.int.indicator ms)]
  refine integral_congr_ae ?_
  filter_upwards [erg,localMean_constant sub hg] with x he hc
  rw [integral_indicator ms,integral_indicator ms,
    ← setIntegral_condExp (invariants_le T) hg.int hs]
  exact integral_congr_ae (ae_restrict_of_ae ((hc he).trans (invariant_ae_mean he g).symm))

theorem lift_integrals (hm : m ≤ m₀) {F : ℕ → X → ℝ} (hf : ∀ n, Measurable (F n))
    {C : ℝ} (bound : ∀ n x, ‖F n x‖ ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => ∫ y, F n y ∂condExpKernel μ m x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 0) := by
  have hi (n) : Integrable (F n) μ := (integrable_const C).mono'
    (hf n).aestronglyMeasurable (ae_of_all μ (bound n))
  have t := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n x => ∫ y, F n y ∂condExpKernel μ m x) (f := fun _ => 0)
    (fun _ => C) (fun n => (hf n).aestronglyMeasurable.integral_condExpKernel)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      simpa using norm_integral_le_of_norm_le_const (μ := condExpKernel μ m x)
        (ae_of_all _ (bound n))) lim
  rw [integral_zero] at t
  exact t.congr fun n => integrate_laws hm (hi n)

end Dynamics.JointRotation.Sequences
end


/-! # Unweighted convergence on decomposed systems

For a common invariant field whose conditional laws are almost surely
ergodic for each transformation, pass to the ambient L² conclusion by
dominated convergence. The special case of a single repeated map does not
require ambient ergodicity. Ergodicity of the conditional laws is explicit. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1600
variable {X : Type} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem l2_err_iff {v : ℕ → X → ℂ} {g w : X → ℂ} (hv : ∀ n, BM (v n)) (hg : BM g)
    (eq : w =ᵐ[μ] g) :
    Tendsto (fun n => element μ (v n)) atTop (𝓝 (element μ w)) ↔
      Tendsto (fun n => ∫ x, ‖v n x - g x‖^2 ∂μ) atTop (𝓝 0) := by
  have ew : ⇑(element μ w) =ᵐ[μ] g := by
    obtain ⟨mg,C,_,b⟩ := hg
    have mw : MemLp w 2 μ := (memLp_congr_ae eq).mpr <|
      MemLp.of_bound mg.aestronglyMeasurable C (ae_of_all μ b)
    rw [element,dif_pos mw]
    exact mw.coeFn_toLp.trans eq
  have e (n : ℕ) : ‖element μ (v n) - element μ w‖^2 = ∫ x, ‖v n x - g x‖^2 ∂μ := by
    refine square_norm (g := fun x => v n x - g x) ?_
    filter_upwards [Lp.coeFn_sub (element μ (v n)) (element μ w),element_ae (hv n),ew]
      with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz]
  simp_rw [← e]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ⟨fun h => by simpa using h.pow 2,fun h => by simpa [Real.sqrt_sq] using h.sqrt⟩

variable {ι : Type} [Fintype ι] {a : ι → ℕ → ℤ} {f : ι → X → ℂ}
  {U : ι → Equiv.Perm X} {T : Equiv.Perm X}

def plain (a : ι → ℕ → ℤ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  (∑ n ∈ range N, tensor U f (rows a n) x) / (N:ℂ)

omit [MeasurableSpace X] in
theorem plain_bound (a : ι → ℕ → ℤ) (U : ι → Equiv.Perm X) {C : ι → ℝ}
    (hC : ∀ i, 0 ≤ C i) (b : ∀ i x, ‖f i x‖ ≤ C i) (N : ℕ) (x : X) :
    ‖plain a U f N x‖ ≤ ∏ i, C i := by
  have nn := prod_nonneg (s := univ) (fun i _ => hC i)
  by_cases hz : N = 0
  · simpa [plain,hz] using nn
  rw [plain,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range N, ∏ i, C i := sum_le_sum fun n _ => by
      rw [tensor,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => b i _)
    _ = _ := by simp [mul_comm]

variable [StandardBorelSpace X]

theorem component_limit (h : Fourier a) (hm : m ≤ m₀) (sub : ∀ i, m ≤ invariants (U i))
    (erg : ∀ᵐ x ∂μ, ∀ i, Ergodic (U i) (condExpKernel μ m x))
    (hu : ∀ i, Measurable ⇑(U i)) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) :
    InvariantLimit a μ U f := by
  choose C hC b using fun i => (hf i).2
  let B := ∏ i, C i
  let p (x : X) := ∏ i, localMean m μ (f i) x
  let v := plain a U f
  have nn : 0 ≤ B := prod_nonneg fun i _ => hC i
  have bp (x) : ‖p x‖ ≤ B := by
    unfold p
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => localMean_bound m μ (b i) x)
  have hp : BM p := ⟨Finset.measurable_prod _
    (fun i _ => (localMean_bm μ hm (hf i)).1),B,nn,bp⟩
  have hv (N) : BM (v N) := by
    refine ⟨?_,B,nn,plain_bound a U hC b N⟩
    exact (Finset.measurable_sum _ fun n _ => tensor_measurable hu hi
      (fun i => (hf i).1) (rows a n)).div_const _
  have eq : (fun x => ∏ i, μ[f i|invariants (U i)] x) =ᵐ[μ] p := by
    filter_upwards [ae_all_iff.mpr fun i =>
      localMean_projection (sub i) (erg.mono fun _ hx => hx i) (hf i)] with x hx
    exact prod_congr rfl fun i _ => (hx i).symm
  apply (l2_err_iff hv hp eq).mpr
  refine lift_integrals hm (fun n => ((hv n).1.sub hp.1).norm.pow_const 2)
    (C := (B+B)^2) ?_ ?_
  · intro n x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (plain_bound a U hC b n x) (bp x))) _
  filter_upwards [erg,ae_all_iff.mpr fun i => localMean_constant (sub i) (hf i)] with x he hc
  have ec : (fun _ => ∏ i, ∫ y, f i y ∂condExpKernel μ m x) =ᵐ[condExpKernel μ m x] p := by
    filter_upwards [ae_all_iff.mpr fun i => hc i (he i)] with y hy
    exact prod_congr rfl fun i _ => (hy i).symm
  exact (l2_err_iff hv hp ec).mp ((kuca_problem_one a).mpr h
    (condExpKernel μ m x) U he hi co f (fun i => (hf i).essential))

theorem repeated_limit (h : Fourier a) (ht : MeasurePreserving T μ μ) (hi : Measurable ⇑T⁻¹)
    (erg : ∀ᵐ x ∂μ, Ergodic T (condExpKernel μ (invariants T) x))
    (hf : ∀ i, BM (f i)) : InvariantLimit a μ (fun _ => T) f :=
  component_limit h (invariants_le T) (fun _ => le_rfl) (erg.mono fun _ he _ => he)
    (fun _ => ht.measurable) (fun _ => hi) (fun _ _ => Commute.refl _) hf

theorem three_families_components {s : ℕ} {a : Fin s → ℕ → ℤ} {U : Fin s → Equiv.Perm X}
    {f : Fin s → X → ℂ} (h : FamilyRotationTests) (ha : Family a)
    (hm : m ≤ m₀) (sub : ∀ i, m ≤ invariants (U i))
    (erg : ∀ᵐ x ∂μ, ∀ i, Ergodic (U i) (condExpKernel μ m x))
    (hu : ∀ i, Measurable ⇑(U i)) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hf : ∀ i, BM (f i)) :
    InvariantLimit a μ U f :=
  component_limit (cyclic_necessary (h s a ha)) hm sub erg hu hi co hf

end Dynamics.JointRotation.Sequences
end


/-! # Conditional laws for a single map

Use the countable generating family and finite intersections to work
simultaneously on a set of full measure. An almost invariant function is
constant on almost every conditional law, by testing its countably many
generating preimages. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences.Decomposition
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600
variable {X : Type} [m₀ : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Equiv.Perm X}

def cells (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (t : Finset ℕ) :=
  ⋂ i ∈ t, natGeneratingSequence X i

theorem cells_measurable (t : Finset ℕ) : MeasurableSet (cells X t) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_natGeneratingSequence i

theorem cells_generate : m₀ = generateFrom (Set.range (cells X)) := by
  apply le_antisymm
  · have h : Set.range (natGeneratingSequence X) ⊆ Set.range (cells X) := by
      rintro _ ⟨n,rfl⟩
      exact ⟨{n},by simp [cells]⟩
    exact (generateFrom_natGeneratingSequence X).symm.le.trans (generateFrom_mono h)
  refine generateFrom_le fun s hs => ?_
  obtain ⟨t,rfl⟩ := hs
  exact cells_measurable t

theorem cells_inter : IsPiSystem (Set.range (cells X)) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ _
  refine ⟨t ∪ u,?_⟩
  ext x
  simp [cells,or_imp,forall_and]

abbrev law (μ : Measure X) [IsProbabilityMeasure μ] (T : Equiv.Perm X) (x : X) :=
  condExpKernel μ (invariants T) x

theorem transfer {P : X → Prop} (T : Equiv.Perm X) (h : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ T x, P y := by
  apply ae_of_ae_trim (invariants_le T)
  refine Measure.ae_ae_of_ae_comp (κ := condExpKernel μ (invariants T)) ?_
  rw [condExpKernel_comp_trim (invariants_le T)]
  exact h

theorem fixed_set (ht : MeasurePreserving T μ μ) {s : Set X} (hs : MeasurableSet s)
    (eq : T ⁻¹' s =ᵐ[μ] s) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ T x, y ∈ s ↔ x ∈ s := by
  obtain ⟨u,hu,e,inv⟩ := ht.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae
    hs.nullMeasurableSet eq
  have mi : MeasurableSet[invariants T] u := ⟨hu,inv⟩
  have h := condExpKernel_ae_eq_condExp (μ := μ) (invariants_le T) hu
  have mh : StronglyMeasurable[invariants T] (u.indicator (fun _ => (1:ℝ))) :=
    stronglyMeasurable_const.indicator mi
  rw [condExp_of_stronglyMeasurable (invariants_le T) mh ((integrable_const _).indicator hu)] at h
  filter_upwards [h,e,transfer T e] with x hx hex he
  have a : ∀ᵐ y ∂law μ T x, y ∈ u ↔ x ∈ u := by
    by_cases hu' : x ∈ u
    · rw [Set.indicator_of_mem hu'] at hx
      have hz : (law μ T x) uᶜ = 0 := by
        apply (measureReal_eq_zero_iff).mp
        rw [measureReal_compl hu,measureReal_univ_eq_one,hx,sub_self]
      simpa [hu',ae_iff] using hz
    rw [Set.indicator_of_not_mem hu'] at hx
    have hz : (law μ T x) u = 0 := (measureReal_eq_zero_iff).mp hx
    simpa [hu',ae_iff] using hz
  filter_upwards [a,he] with y hy ey
  simpa only [Set.mem_setOf_eq,Set.mem_def,← ey,← hex] using hy

theorem fixed (ht : MeasurePreserving T μ μ) {g : X → ℝ} (mg : Measurable g)
    (eq : g ∘ T =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ T x, g y = g x := by
  have h (n : ℕ) := fixed_set ht (mg (measurableSet_natGeneratingSequence n))
    (eq.mono fun _ e => congrArg (natGeneratingSequence ℝ n) e)
  filter_upwards [ae_all_iff.mpr h] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  letI : @SeparatesPoints ℝ (generateFrom (Set.range (natGeneratingSequence ℝ))) := by
    rw [generateFrom_natGeneratingSequence]
    infer_instance
  refine separating_of_generateFrom (Set.range (natGeneratingSequence ℝ)) _ _ ?_
  rintro _ ⟨n,rfl⟩
  exact hy n

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem invariant_integral (ht : MeasurePreserving T μ μ) {s : Set X}
    (hs : MeasurableSet[invariants T] s) {g : X → ℝ} (hg : Measurable g) :
    (∫ y in s, g (T y) ∂μ) = ∫ y in s, g y ∂μ := by
  have eq := setIntegral_map (μ := μ) hs.1 hg.aestronglyMeasurable ht.measurable.aemeasurable
  rw [ht.map_eq,hs.2] at eq
  exact eq.symm

theorem preserve_one (ht : MeasurePreserving T μ μ) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, law μ T x (T ⁻¹' s) = law μ T x s := by
  let g := s.indicator (fun _ => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator hs
  have hg : Integrable g μ := (integrable_const _).indicator hs
  have hg' : Integrable (g ∘ T) μ := (ht.integrable_comp hg.aestronglyMeasurable).mpr hg
  have e : μ[g|invariants T] =ᵐ[μ] μ[g ∘ T|invariants T] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hg'
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro a ha _
    rw [setIntegral_condExp (invariants_le T) hg ha]
    exact (invariant_integral ht ha mg).symm
  filter_upwards [e,condExp_ae_eq_integral_condExpKernel (invariants_le T) hg,
    condExp_ae_eq_integral_condExpKernel (invariants_le T) hg'] with x ex hx hy
  have h := hy.symm.trans (ex.symm.trans hx)
  change (∫ y, (T ⁻¹' s).indicator (1 : X → ℝ) y ∂law μ T x) =
    ∫ y, s.indicator (1 : X → ℝ) y ∂law μ T x at h
  rw [integral_indicator_one (ht.measurable hs),integral_indicator_one hs] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem preserve (ht : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving T (law μ T x) (law μ T x) := by
  filter_upwards [ae_all_iff.mpr fun t => preserve_one ht (cells_measurable t)] with x hx
  refine ⟨ht.measurable,ext_of_generate_finite _ cells_generate cells_inter ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    rw [Measure.map_apply ht.measurable (cells_measurable _),hx]
  rw [Measure.map_apply ht.measurable MeasurableSet.univ,Set.preimage_univ]

end Dynamics.JointRotation.Sequences.Decomposition
end


/-! # Ergodic decomposition over the invariant field
Apply Hilbert-space mean convergence to indicators in a countable
generating π-system. The almost-everywhere subsequence may depend on the
indicator. On each conditional law, dominated convergence over an arbitrary
invariant set proves independence from every generating set. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences.Decomposition
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1600
variable {X : Type} [m₀ : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Equiv.Perm X} {g : X → ℝ}

def means (T : Equiv.Perm X) (g : X → ℝ) (N : ℕ) (x : X) :=
  (N:ℝ)⁻¹ * ∑ i ∈ range N, g (T^[i] x)

omit [IsProbabilityMeasure μ] in
theorem invariant_subsequence (ht : MeasurePreserving T μ μ) (hg : MemLp g 2 μ) :
    ∃ (r : ℕ → ℕ) (p : X → ℝ), StrictMono r ∧ Measurable p ∧ p ∘ T =ᵐ[μ] p ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => means T g (r n) x) atTop (𝓝 (p x)) := by
  let F := hg.toLp g
  let S : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T ht
  let A := S.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro v
    change ‖S v‖ ≤ 1 * ‖v‖
    rw [S.norm_map,one_mul]
  have happ (v : Lp ℝ 2 μ) : A v =ᵐ[μ] v ∘ T :=
    Lp.coeFn_compMeasurePreserving v ht
  have hiter (n : ℕ) : A^[n] F =ᵐ[μ] g ∘ T^[n] := by
    induction n with
    | zero => exact hg.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ T]
      exact (happ _).trans (ih.comp_tendsto ht.quasiMeasurePreserving.tendsto_ae)
  have hsum (N : ℕ) : (∑ i ∈ range N, A^[i] F : Lp ℝ 2 μ) =ᵐ[μ]
      fun x => ∑ i ∈ range N, g (T^[i] x) := by
    induction N with
    | zero => simpa using Lp.coeFn_zero ℝ 2 μ
    | succ N ih =>
      rw [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ i ∈ range N, A^[i] F) (A^[N] F),ih,hiter N] with x h h₁ h₂
      simp only [h,Pi.add_apply,h₁,h₂,Function.comp_apply,sum_range_succ]
  have hav (N : ℕ) : ⇑(birkhoffAverage ℝ A id N F : Lp ℝ 2 μ) =ᵐ[μ] means T g N := by
    simp only [birkhoffAverage,birkhoffSum,id_eq]
    filter_upwards [Lp.coeFn_smul (N:ℝ)⁻¹ (∑ i ∈ range N, A^[i] F),hsum N] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    rfl
  let P := (LinearMap.eqLocus A 1).orthogonalProjection F
  have e : A P = P := P.property
  have h := happ P
  rw [e] at h
  obtain ⟨r,hr,l⟩ := (tendstoInMeasure_of_tendsto_Lp
    (A.tendsto_birkhoffAverage_orthogonalProjection hn F)).exists_seq_tendsto_ae
  refine ⟨r,⇑(P : Lp ℝ 2 μ),hr,(Lp.stronglyMeasurable _).measurable,h.symm,?_⟩
  filter_upwards [l,ae_all_iff.mpr hav] with x hx hy
  exact hx.congr fun n => hy (r n)

omit [MeasurableSpace X] in
theorem means_bound (T : Equiv.Perm X) (b : ∀ x, ‖g x‖ ≤ 1) (N : ℕ) (x : X) :
    ‖means T g N x‖ ≤ 1 := by
  by_cases hz : N = 0
  · simp [hz,means]
  rw [means,inv_mul_eq_div,norm_div,Real.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i (_ : i ∈ range N) => b (T^[i] x)).trans
    (by simp))

theorem invariant_limit (ht : MeasurePreserving T μ μ) (mg : Measurable g)
    (b : ∀ x, ‖g x‖ ≤ 1) {r : ℕ → ℕ} (hr : StrictMono r) {c : ℝ}
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => means T g (r n) x) atTop (𝓝 c))
    {s : Set X} (hs : MeasurableSet[invariants T] s) :
    (∫ y in s, g y ∂μ) = μ.real s * c := by
  have mm (N) : Measurable (means T g N) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => mg.comp (ht.iterate i).measurable)
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict s)
    (F := fun n => means T g (r n)) (f := fun _ => c) (fun _ => (1:ℝ))
    (fun _ => (mm _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ (means_bound T b _)) (ae_restrict_of_ae lim)
  rw [setIntegral_const,smul_eq_mul] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  have hi : Integrable g μ := (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    (ae_of_all _ b)
  have he (i : ℕ) : (∫ x in s, g (T^[i] x) ∂μ) = ∫ x in s, g x ∂μ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ T]
      exact (invariant_integral ht hs (mg.comp (ht.iterate i).measurable)).trans ih
  filter_upwards [hr.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  unfold means
  have hint (i : ℕ) : Integrable (fun x => g (T^[i] x)) (μ.restrict s) :=
    (((ht.iterate i).integrable_comp hi.aestronglyMeasurable).mpr hi).integrableOn
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hint i)]
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

variable [StandardBorelSpace X]

theorem independent (ht : MeasurePreserving T μ μ) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∀ a, MeasurableSet[invariants T] a →
      (law μ T x).restrict a s = law μ T x a * law μ T x s := by
  let g := s.indicator (fun _ => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator hs
  have b (x) : ‖g x‖ ≤ 1 := by by_cases h : x ∈ s <;> simp [g,h]
  have hg : MemLp g 2 μ := MemLp.of_bound mg.aestronglyMeasurable 1 (ae_of_all μ b)
  obtain ⟨r,p,hr,mp,ep,lim⟩ := invariant_subsequence ht hg
  filter_upwards [preserve ht,fixed ht mp ep,transfer T lim] with x hx he hl
  intro a ha
  have h : ∀ᵐ y ∂law μ T x, Tendsto (fun n => means T g (r n) y) atTop (𝓝 (p x)) := by
    filter_upwards [he,hl] with y hy hly
    rw [← hy]; exact hly
  have int := invariant_limit hx mg b hr h ha
  have int' := invariant_limit hx mg b hr h (s := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ,measureReal_univ_eq_one,one_mul] at int'
  rw [← int'] at int
  simp only [g,integral_indicator_const _ hs,smul_eq_mul,mul_one,measureReal_def] at int
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact int

theorem ergodic (ht : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, Ergodic T (law μ T x) := by
  filter_upwards [preserve ht,ae_all_iff.mpr fun t =>
    independent ht (cells_measurable t)] with x hx h
  refine ⟨hx,⟨?_⟩⟩
  intro a ma inv
  let ν := law μ T x
  have e : ν.restrict a = ν a • ν := by
    refine ext_of_generate_finite _ cells_generate cells_inter ?_ ?_
    · rintro _ ⟨t,rfl⟩
      rw [Measure.smul_apply,smul_eq_mul]
      exact h t a ⟨ma,inv⟩
    simp [ma]
  have hz : ν a * ν aᶜ = 0 := by
    have ha := congrArg (fun η : Measure X => η aᶜ) e
    simpa [Measure.restrict_apply ma.compl] using ha.symm
  rw [eventuallyConst_set]
  rcases mul_eq_zero.mp hz with h₁|h₂
  · right; simpa [ae_iff] using h₁
  · left; exact ae_iff.mpr h₂

end Dynamics.JointRotation.Sequences.Decomposition
end
