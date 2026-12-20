import Dynamics.JSpecLimit
import Dynamics.JSpecCenter
import Dynamics.JSpecPos
import Dynamics.AdvanceLabelsWiener
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-! # A spectral atom forces a Bohr neighbourhood of return differences -/
noncomputable section
open Filter MeasureTheory Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels
open Dynamics.JointRotation.Diagonal
local instance measSpectrumBohr : MeasurableSpace Circle := borel Circle
local instance borelSpectrumBohr : BorelSpace Circle := ⟨rfl⟩

/-- For the support of the Fourier coefficients of any finite positive
measure with an atom, its difference set contains a Bohr neighbourhood.
The neighbourhood uses precisely the positive-mass frequencies. -/
theorem difference_of_atom (P : ℤ → Prop) (ν : Measure Circle) [IsFiniteMeasure ν]
    (ha : ∃ z, 0 < ν {z})
    (zero : ∀ n : ℤ, ¬ P n → (∫ a, wave a n ∂ν) = 0) :
    let S := {z : Circle | 0 < ν {z}}
    let z : S → Additive Circle := fun a => Additive.ofMul a.val
    ∃ V ∈ 𝓝 (0 : S → Additive Circle), ∀ t : ℤ, t • z ∈ V →
      ∃ a b, P a ∧ P b ∧ t+b = a := by
  intro S z
  have hs : S.Countable := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
    (fun a : Circle => measurableSet_singleton a)
    (fun _ _ h => Set.disjoint_singleton.mpr h)
  letI : Countable S := hs.to_subtype
  have sum : Summable (fun a : S => ν.real {a.val}) := by
    apply ENNReal.summable_toReal
    rw [← measure_iUnion (f := fun a : S => {a.val})
      (fun _ _ h => Set.disjoint_singleton.mpr (mt Subtype.ext h))
      (fun a => measurableSet_singleton a.val)]
    exact measure_ne_top _ _
  let G := fun x : S → Additive Circle => ∑' a : S, ν.real {a.val} • ((x a).toMul : ℂ)
  have cg : Continuous G := by
    refine continuous_tsum (fun a => continuous_const.smul
      (continuous_subtype_val.comp (continuous_toMul.comp (continuous_apply a)))) sum ?_
    intro a x
    simp [norm_smul,Real.norm_of_nonneg measureReal_nonneg]
  have int (n : ℤ) : Integrable (fun a => wave a n) ν := by
    have c : Continuous (fun a => wave a n) := by
      simp only [wave,← Dynamics.JointRotation.coe_pow]
      exact continuous_subtype_val.comp (continuous_id.zpow _)
    exact (integrable_const (1:ℝ)).mono' c.aestronglyMeasurable
      (ae_of_all _ fun _ => by simp [wave,norm_zpow])
  have ident (n : ℤ) : G (n • z) = ∫ a in S, wave a n ∂ν := by
    rw [integral_countable _ hs (int n).integrableOn]
    apply tsum_congr
    intro a
    simp only [Pi.smul_apply,z,toMul_zsmul,toMul_ofMul,
      Dynamics.JointRotation.coe_pow,wave]
  have h0 : G 0 ≠ 0 := by
    have h := ident 0
    simp [wave,integral_const] at h
    obtain ⟨a,ha⟩ := ha
    have p : 0 < ν S := ha.trans_le (measure_mono (Set.singleton_subset_iff.mpr ha))
    rw [h]
    simpa [measureReal_eq_zero_iff] using p.ne'
  have non : ∀ a, (ν.restrict Sᶜ) {a} = 0 := by
    intro a
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    by_cases h : a ∈ S
    · have empty : ({a} : Set Circle) ∩ Sᶜ = ∅ := by
        ext b
        by_cases e : b = a
        · simp [e,h]
        simp [e]
      rw [empty,measure_empty]
    exact measure_mono_null Set.inter_subset_left (nonpos_iff_eq_zero.mp (not_lt.mp h))
  letI : CompactSpace (Additive Circle) := inferInstanceAs (CompactSpace Circle)
  let V := {x | ‖G 0‖ / 2 < ‖G x‖}
  have op : IsOpen V := isOpen_lt continuous_const cg.norm
  refine ⟨V,op.mem_nhds (half_lt_self (norm_pos_iff.mpr h0)),fun t ht =>
    difference_of_spectrum P z G cg h0 (ν.restrict Sᶜ) non ?_ t ht⟩
  intro n h
  rw [ident,integral_add_compl hs.measurableSet (int n)]
  exact zero n h

end Dynamics.Joint.Strip.Labels

/-! # Bohr recurrence of positive-measure self-return differences -/
noncomputable section
open MeasureTheory Topology
open scoped Classical ComplexConjugate
namespace Dynamics.Joint.Strip.Labels
open Dynamics.JointRotation Dynamics.JointRotation.Diagonal
local instance measSpectrumSelf : MeasurableSpace Circle := borel Circle
local instance borelSpectrumSelf : BorelSpace Circle := ⟨rfl⟩

theorem bohr_returns {U : Type} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (T : Equiv.Perm U) (hp : Pres μ T) {E : Set U} (me : MeasurableSet E) (pe : 0 < μ E) :
    ∃ (S : Set Circle) (z : S → Additive Circle) (V : Set (S → Additive Circle)),
      V ∈ 𝓝 0 ∧ ∀ t : ℤ, t • z ∈ V → ∃ a b : ℤ,
        0 < μ (E ∩ (T^a) ⁻¹' E) ∧ 0 < μ (E ∩ (T^b) ⁻¹' E) ∧ t+b = a := by
  let f := E.indicator (fun _ => (1:ℂ))
  have hf : BM f := by
    refine ⟨measurable_const.indicator me,1,zero_le_one,fun x => ?_⟩
    by_cases hx : x ∈ E <;> simp [f,hx]
  have hfi : (∫ x, f x ∂μ) = (μ.real E : ℂ) := by
    simp [f,integral_indicator_const _ me]
  have hc : (fun x => conj (centerFn μ f x)) = centerFn μ f := by
    ext x
    by_cases hx : x ∈ E <;> simp [centerFn,hfi,f,hx]
  obtain ⟨σ,hσ,mom⟩ := two_dimensional_measure _
    (corr_pos μ hp hp (Commute.refl T) (center_bm μ hf))
    (corr_symm μ hp hp (Commute.refl T) (center_bm μ hf))
  let ρ := σ.map Prod.fst
  let ν := ρ + (μ E * μ E) • Measure.dirac (1 : Circle)
  haveI : IsFiniteMeasure ((μ E * μ E) • Measure.dirac (1 : Circle)) :=
    Measure.smul_finite _ (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  haveI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have ha : ∃ z, 0 < ν {z} := by
    refine ⟨1,?_⟩
    simp [ν]
    exact Or.inr pe
  let P (n : ℤ) := 0 < μ (E ∩ (T^n) ⁻¹' E)
  have hz (n : ℤ) (hn : ¬P n) : (∫ a, wave a n ∂ν) = 0 := by
    have hcm : Continuous (fun a => wave a n) := by
      simp only [wave,← coe_pow]
      exact continuous_subtype_val.comp (continuous_id.zpow _)
    have hi (m : Measure Circle) [IsFiniteMeasure m] : Integrable (fun a => wave a n) m :=
      (integrable_const (1:ℝ)).mono' hcm.aestronglyMeasurable
        (ae_of_all _ fun _ => by simp [wave,norm_zpow])
    have h1 := corr_centered μ hp hp hf hf n 0
    rw [hc,← mom,hfi,zpow_zero] at h1
    have hh : (∫ x, f ((T^n) x) * f x ∂μ) = 0 := by
      have null : μ (E ∩ (T^n) ⁻¹' E) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
      refine integral_eq_zero_of_ae ?_
      have ae : ∀ᵐ x ∂μ, x ∉ E ∩ (T^n) ⁻¹' E := by simpa [ae_iff] using null
      filter_upwards [ae] with x hx
      by_cases he : x ∈ E
      · have hne : (T^n) x ∉ E := fun h => hx ⟨he,h⟩
        simp [f,hne]
      simp [f,he]
    simp only [Equiv.Perm.one_apply,hh,plane,zpow_zero,mul_one] at h1
    unfold ν ρ
    rw [integral_add_measure (hi _) (hi _),integral_map measurable_fst.aemeasurable
      hcm.aestronglyMeasurable,integral_smul_measure,integral_dirac]
    simp [wave,h1,ENNReal.toReal_mul,Complex.real_smul,measureReal_def]
  obtain ⟨V,hv,good⟩ := difference_of_atom P ν ha hz
  exact ⟨_,_,V,hv,good⟩

end Dynamics.Joint.Strip.Labels
