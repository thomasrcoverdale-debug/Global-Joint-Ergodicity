import Dynamics.AdvanceDispersion
import Dynamics.JOne

/-! From the orthogonal complement of the eigenfunctions to continuous
spectrum, without a spectral representation hypothesis on the inputs. -/
open Filter MeasureTheory Topology Finset
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Diagonal

local instance measOrth : MeasurableSpace Circle := borel Circle
local instance borelOrth : BorelSpace Circle := ⟨rfl⟩

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {g : X → ℂ}

/-- Orthogonality against the whole Kronecker factor, tested on eigenvectors. -/
def OffKronecker (μ : Measure X) (T : Equiv.Perm X) (g : X → ℂ) : Prop :=
  ∀ (z : Circle) (v : Lp ℂ 2 μ), (∀ᵐ x ∂μ, v (T x) = (z:ℂ) * v x) →
    (∫ x, v x * conj (g x) ∂μ) = 0

theorem twisted_cesaro (ht : Pres μ T) (hg : BM g) (ho : OffKronecker μ T g)
    (z : Circle) :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹) * ∑ n ∈ range N,
      ((z:ℂ)⁻¹)^n * corr2 μ T T g g (n,0)) atTop (𝓝 0) := by
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  obtain ⟨hm,B,_,hb⟩ := hg
  have hf : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all μ hb)
  let F := hf.toLp g
  let S := Lp.compMeasurePreservingₗᵢ ℂ T hp (p := 2) (E := ℂ)
  let a := (z:ℂ)⁻¹
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := a • S.toContinuousLinearMap
  have hn : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro x
    change ‖a • S x‖ ≤ 1 * ‖x‖
    rw [norm_smul,show ‖a‖ = 1 by simp [a],S.norm_map]
  have happ (v : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, A v x = a * v (T x) := by
    change ∀ᵐ x ∂μ, (a • S v : Lp ℂ 2 μ) x = _
    filter_upwards [Lp.coeFn_smul a (S v),Lp.coeFn_compMeasurePreserving v hp] with x hx hy
    exact hx.trans (congrArg (a * ·) hy)
  have hiter (n : ℕ) : ∀ᵐ x ∂μ, A^[n] F x = a^n * g ((T ^ n) x) := by
    induction n with
    | zero => simpa using hf.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      filter_upwards [happ (A^[n] F), hp.quasiMeasurePreserving.tendsto_ae.eventually ih]
        with x hx hy
      rw [hx,pow_succ',pow_succ T,Equiv.Perm.mul_apply,mul_assoc]
      exact congrArg (a * ·) hy
  let P := (LinearMap.eqLocus A 1).orthogonalProjection F
  have hfix : A P = P := P.property
  have he : ∀ᵐ x ∂μ, (P : Lp ℂ 2 μ) (T x) = (z:ℂ) * (P : Lp ℂ 2 μ) x := by
    have hp' := happ P
    rw [hfix] at hp'
    filter_upwards [hp'] with x hx
    exact (mul_inv_cancel_left₀ (Circle.coe_ne_zero z) _).symm.trans
      (congrArg ((z:ℂ) * ·) hx.symm)
  have inner_eq (v : Lp ℂ 2 μ) : ⟪F,v⟫_ℂ = ∫ x, v x * conj (g x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [RCLike.inner_apply]
    exact congrArg (v x * ·) (congrArg conj hx)
  have hz : ⟪F,(P : Lp ℂ 2 μ)⟫_ℂ = 0 := (inner_eq _).trans (ho z _ he)
  have hav := A.tendsto_birkhoffAverage_orthogonalProjection hn F
  have h := (tendsto_const_nhds (x := F)).inner (𝕜 := ℂ) hav
  rw [hz] at h
  refine h.congr fun N => ?_
  simp only [birkhoffAverage,birkhoffSum,id_eq,inner_smul_right,inner_sum]
  apply congrArg ((N:ℂ)⁻¹ * ·)
  refine sum_congr rfl fun n _ => ?_
  rw [inner_eq,corr2,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hiter n] with x hx
  simp only [hx,zpow_zero,zpow_natCast,Equiv.Perm.one_apply,mul_assoc,a]

theorem spectral_measure (ht : Pres μ T) (hg : BM g) :
    ∃ ν : Measure Circle, IsFiniteMeasure ν ∧
      ∀ p, corr2 μ T T g g p = ∫ z, corrWave z p ∂ν := by
  obtain ⟨σ,hs,h⟩ := two_dimensional_measure _
    (corr_pos μ ht ht (Commute.refl _) hg) (corr_symm μ ht ht (Commute.refl _) hg)
  refine ⟨σ.map Prod.fst,inferInstance,?_⟩
  intro p
  have hc : Continuous (fun z : Circle => corrWave z p) := by
    simp only [corrWave,wave,← coe_pow]
    have hc (m : ℤ) : Continuous (fun z : Circle => ((z ^ m : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((show Continuous (fun z : Circle => z) from continuous_id).zpow m)
    exact (hc _).mul (Complex.continuous_conj.comp (hc _))
  rw [integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
  have eq : corr2 μ T T g g p = corr2 μ T T g g (p.1-p.2,0) := by
    unfold corr2
    conv_rhs => rw [← pres_integral_complex μ ht p.2]
    simp only [zpow_zero,Equiv.Perm.one_apply,← Equiv.Perm.mul_apply,← zpow_add,sub_add_cancel,one_mul]
  rw [eq,← h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [corrWave,wave,plane,zpow_zero,mul_one,zpow_sub₀ (Circle.coe_ne_zero _),
    div_eq_mul_inv,map_zpow₀,← Circle.coe_inv_eq_conj,Circle.coe_inv,← inv_zpow]

theorem OffKronecker.spectrum (ho : OffKronecker μ T g) (ht : Pres μ T) (hg : BM g) :
    ContinuousSpectrum μ T g := by
  obtain ⟨ν,hν,mom⟩ := spectral_measure ht hg
  refine ⟨ν,hν,?_,mom⟩
  intro z
  let e : Circle → Bi := fun w => ((z : Circle)⁻¹ * w, 1)
  have hm : Measurable e := (continuous_const.mul continuous_id |>.prodMk continuous_const).measurable
  have lim := plane_fiber_limit (ν.map e)
  have eq (n : ℕ) : (∫ θ, plane θ (n,0) ∂ν.map e) =
      ((z:ℂ)⁻¹)^n * corr2 μ T T g g (n,0) := by
    have h : Continuous (fun θ : Bi => plane θ (n,0)) := by
      simp only [plane,zpow_natCast,zpow_zero,mul_one]
      exact (continuous_subtype_val.comp continuous_fst).pow _
    rw [integral_map hm.aemeasurable h.aestronglyMeasurable,mom,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp [plane,corrWave,wave,e,mul_pow,Circle.coe_inv_eq_conj]
  simp_rw [eq] at lim
  have hz := tendsto_nhds_unique lim (twisted_cesaro ht hg ho z)
  rw [Complex.ofReal_eq_zero,measureReal_eq_zero_iff,Measure.map_apply hm
    (isClosed_eq continuous_fst continuous_const).measurableSet] at hz
  exact measure_mono_null (Set.singleton_subset_iff.mpr
    (show (z:Circle) ∈ e ⁻¹' {θ : Bi | θ.1 = 1} from inv_mul_cancel _)) hz

end Dynamics.JointRotation.Diagonal
