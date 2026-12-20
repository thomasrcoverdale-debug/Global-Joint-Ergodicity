import Dynamics.FifthMaximalSpectrum
import Dynamics.AdvanceLabelsWiener

/-! # Absolute Cesàro decay against arbitrary bounded real tests -/
noncomputable section
open MeasureTheory Filter Finset Topology
open scoped Classical ComplexConjugate InnerProductSpace
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
open Diagonal Dynamics.Joint.Strip
set_option maxHeartbeats 900000
local instance msDecay : MeasurableSpace Circle := borel Circle
local instance bsDecay : BorelSpace Circle := ⟨rfl⟩
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {A : Set X} {f g : X → ℝ}

theorem pureReal_off (μ : Measure X) [IsProbabilityMeasure μ] (T : Equiv.Perm X)
    (ha : MeasurableSet A) :
    OffKronecker μ T (fun x => (↑((A.indicator (fun _ => (1:ℝ)) - pureReal μ T A) x) : ℂ)) := by
  let U := fun _ : Unit => T
  let b := A.indicator (fun _ => (1:ℂ))
  have bd (x) : ‖b x‖ ≤ 1 := by by_cases h : x ∈ A <;> simp [b,h]
  have res := residual (μ := μ) (U := U) () (measurable_const.indicator ha) bd
  intro z v hv
  have hz := congrArg (fun c : ℂ => c * 2) (res z v hv)
  dsimp only at hz
  rw [← integral_mul_const,zero_mul] at hz
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [project_indicator_real μ T ha,pureReal_ae μ T ha] with x hp hr
  by_cases h : x ∈ A <;>
    simp only [U,b,Pi.sub_apply,hp,hr,map_div₀,map_sub,map_ofNat] <;>
    simp [h] <;> ring

theorem Decays.of_cesaro_sq {h : ℕ → ℝ}
    (hl : Tendsto (Cesaro (fun n => ‖h n‖^2)) atTop (𝓝 0)) : Decays h := by
  have sq : Decays (fun n => ‖h n‖^2) := by
    apply Decays.of_limit
    unfold Cesaro at hl
    simpa only [div_eq_inv_mul,fun j => abs_of_nonneg (sq_nonneg ‖h j‖)] using hl
  apply Decays.approx
  intro δ hd
  refine ⟨_,sq.mul δ⁻¹,fun n => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg _)),
    ← sub_le_iff_le_add,le_inv_mul_iff₀ hd,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|h n| - δ),mul_nonneg hd.le (abs_nonneg (h n))]

theorem offReal_decays (ht : Pres μ T) (mg : Measurable g)
    {C : ℝ} (cp : 0 ≤ C) (bg : ∀ x, ‖g x‖ ≤ C)
    (off : OffKronecker μ T (fun x => (g x : ℂ)))
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    Decays (fun n => ∫ x, g (T^[n] x) * f x ∂μ) := by
  have bm : BM (fun x => (g x : ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp mg,C,cp,fun x => by
      rw [Complex.norm_real]; exact bg x⟩
  obtain ⟨σ,hσ,hn,spec⟩ := off.spectrum ht bm
  have rows (k : ℕ) : Decays (fun n => ∫ x, g (T^[n] x) * g (T^[k] x) ∂μ) := by
    have e (n : ℕ) : (↑(∫ x, g (T^[n] x) * g (T^[k] x) ∂μ) : ℂ) =
        ∫ z, wave z (-(k:ℤ) + n) ∂σ := by
      refine Eq.trans ?_ ((spec ((n:ℤ),(k:ℤ))).trans ?_)
      · rw [← integral_complex_ofReal]
        simp only [corr2,Complex.ofReal_mul,Complex.conj_ofReal,zpow_natCast,Equiv.Perm.coe_pow]
      · apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        simp only [corrWave,wave,← coe_pow,zpow_add,zpow_neg,Circle.coe_mul,
          Circle.coe_inv_eq_conj,mul_comm]
    apply Decays.of_cesaro_sq
    simpa only [← e,Complex.norm_real] using Labels.wiener_shift σ hn (-(k:ℤ))
  have hT (n : ℕ) : MeasurePreserving (T^[n]) μ μ := by
    simpa only [zpow_natCast,Equiv.Perm.coe_pow] using ht (n:ℤ)
  have mix : RowMix μ (fun n => T^[n]) ⊥ g := by
    intro k
    apply (rows k).mono
    intro n
    simp [condExp_bot,measureReal_def,Real.norm_eq_abs]
  obtain ⟨B,hb⟩ := bf
  have h := mix.weighted bot_le hT mg.stronglyMeasurable cp (ae_of_all μ bg)
    (a := fun _ _ => 1) (fun _ => stronglyMeasurable_const)
    (fun _ => ae_of_all μ fun _ => by simp) (MemLp.of_bound hf.aestronglyMeasurable B hb)
  simpa only [one_mul] using h

theorem pureReal_decays (ht : Pres μ T) (ha : MeasurableSet A)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    Decays (fun n => ∫ x, (A.indicator (fun _ => (1:ℝ)) - pureReal μ T A) (T^[n] x) * f x ∂μ) := by
  refine offReal_decays ht ((measurable_const.indicator ha).sub (pureReal_meas μ T A))
    (C := 2) (by norm_num) ?_ (pureReal_off μ T ha) hf bf
  intro x
  simp only [Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add ?_ (pureReal_bound μ T A x)).trans
    (show (1:ℝ)+1 ≤ 2 by norm_num))
  by_cases hx : x ∈ A <;> simp [hx]


theorem pureReal_decays_rev (ht : Pres μ T) (ha : MeasurableSet A)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    Decays (fun n => ∫ x, f (T^[n] x) * (A.indicator (fun _ => (1:ℝ)) - pureReal μ T A) x ∂μ) := by
  let r := A.indicator (fun _ => (1:ℝ)) - pureReal μ T A
  have hi : Pres μ T⁻¹ := fun n => by
    rw [inv_zpow,← zpow_neg]
    exact ht _
  have off : OffKronecker μ T⁻¹ (fun x => (r x : ℂ)) := by
    intro z v hv
    apply pureReal_off μ T ha z⁻¹ v
    have h : MeasurePreserving T μ μ := by simpa using ht 1
    filter_upwards [h.quasiMeasurePreserving.tendsto_ae.eventually hv] with x hx
    change v (T⁻¹ (T x)) = (z:ℂ) * v (T x) at hx
    rw [Equiv.Perm.inv_apply_self] at hx
    rw [Circle.coe_inv,hx,inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  have mr : Measurable r := (measurable_const.indicator ha).sub (pureReal_meas μ T A)
  have br (x) : ‖r x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ((add_le_add ?_ (pureReal_bound μ T A x)).trans
      (show (1:ℝ)+1 ≤ 2 by norm_num))
    by_cases hx : x ∈ A <;> simp [hx]
  refine (offReal_decays hi mr (by norm_num : (0:ℝ) ≤ 2) br off hf bf).mono fun n => ?_
  have eq := ht.integral (n:ℤ) (fun y => r ((⇑T⁻¹)^[n] y) * f y)
  simp only [zpow_natCast,← Equiv.Perm.coe_pow,inv_pow,Equiv.Perm.inv_apply_self] at eq
  simp only [← Equiv.Perm.coe_pow,inv_pow]
  rw [← eq]
  simp only [r,mul_comm,le_refl]

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
