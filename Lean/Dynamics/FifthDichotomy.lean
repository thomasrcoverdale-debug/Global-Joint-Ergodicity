import Dynamics.FifthObservable
import Dynamics.FifthMeanSquare
import Dynamics.FifthConvolution

/-! # Relative weak mixing from saturation of the compact tower
An invariant kernel sends a bounded test to an observable with compact
orbit. Its integral against any relatively centered test is zero. -/
noncomputable section
open MeasureTheory Filter
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
variable {Ω : Type} {Q : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Equiv.Perm Ω}

def signedTime (ht : Pres μ T) (z : ℤ) : Ω ≃ᵐ Ω :=
  ⟨T ^ z, (ht z).measurable, by
    change Measurable ⇑(T ^ z)⁻¹
    rw [← zpow_neg]
    exact (ht _).measurable⟩

theorem square_time (hQ : Q ≤ m) (ht : Pres μ T) (inv : InvariantTop T Q) (z : ℤ) :
    MeasurePreserving (Prod.map (signedTime ht z) (signedTime ht z)) (square μ Q)
      (square μ Q) := by
  refine square_pres hQ (signedTime ht z) (ht z) (inv z) ?_
  change Measurable[Q,Q] ⇑(T ^ z)⁻¹
  rw [← zpow_neg]
  exact inv _

theorem square_iterates (hQ : Q ≤ m) (ht : Pres μ T) (inv : InvariantTop T Q)
    {h : Ω × Ω → ℝ}
    (ih : ∀ᵐ p ∂square μ Q, h (T p.1,T p.2) = h p) (n : ℕ) :
    h ∘ Prod.map (signedTime ht (n:ℤ)) (signedTime ht (n:ℤ)) =ᵐ[square μ Q] h := by
  induction n with
  | zero => exact ae_of_all _ fun p => by simp [signedTime,Prod.map]
  | succ n ind =>
    filter_upwards [ind,(square_time hQ ht inv n).quasiMeasurePreserving.ae ih] with p a b
    refine Eq.trans ?_ (b.trans a)
    change h ((T ^ ((↑(n+1:ℕ)):ℤ)) p.1,(T ^ ((↑(n+1:ℕ)):ℤ)) p.2) = h (T ((T ^ (n:ℤ)) p.1),T ((T ^ (n:ℤ)) p.2))
    rw [zpow_natCast,zpow_natCast,pow_succ']; rfl

private theorem kernel_orthogonal (hQ : Q ≤ m) {h : Ω × Ω → ℝ}
    (ih : Integrable h (square μ Q)) {f : Ω → ℝ} (mf : Measurable f)
    {C : ℝ} (bf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (cf : μ[f|Q] =ᵐ[μ] 0)
    (mr : Measurable[Q] (regFst (square μ Q) (fun p => h p * f p.2))) :
    (∫ p, h p * (f p.1 * f p.2) ∂square μ Q) = 0 := by
  let ν := square μ Q
  haveI : IsProbabilityMeasure ν := square_prob hQ
  let H := fun p : Ω × Ω => h p * f p.2
  let R := regFst ν H
  have iH : Integrable H ν := by
    have aux := ih.bdd_mul' (mf.comp measurable_snd).aestronglyMeasurable
      ((square_snd hQ).quasiMeasurePreserving.ae bf)
    simpa only [H,Function.comp_apply,mul_comm] using aux
  have iH' : Integrable (fun p => H p * f p.1) ν := by
    have aux := iH.bdd_mul' (mf.comp measurable_fst).aestronglyMeasurable
      ((square_fst hQ).quasiMeasurePreserving.ae bf)
    simpa only [Function.comp_apply,mul_comm] using aux
  have iR : Integrable R μ := integrable_regFst (square_fst hQ)
  have iRf : Integrable (R * f) μ := by
    simpa only [Pi.mul_def,mul_comm] using iR.bdd_mul' mf.aestronglyMeasurable bf
  have ix : Integrable f μ := (integrable_const C).mono' mf.aestronglyMeasurable bf
  have ec := condExp_mul_of_stronglyMeasurable_left mr.stronglyMeasurable iRf ix
  calc
    _ = ∫ p, H p * f p.1 ∂ν := integral_congr_ae (ae_of_all _ fun p => by
      simp only [H]; ring)
    _ = ∫ x, (R * f) x ∂μ := (integral_regFst_mul (square_fst hQ) iH mf iH').symm
    _ = ∫ x, μ[R * f | Q] x ∂μ := (integral_condExp hQ).symm
    _ = ∫ _x, (0:ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ec,cf] with x hx hy
      change μ[R * f | Q] x = R x * μ[f|Q] x at hx
      rw [hx,hy,Pi.zero_apply,mul_zero]
    _ = _ := integral_zero _ _

set_option maxHeartbeats 600000 in
theorem weak_distalField_of_tower (ht : Pres μ T)
    (tower : Tower μ (fun n => T^[n]) ⊥ (distalField μ T)) :
    WeakOver μ (fun n => T^[n]) m (distalField μ T) := by
  have hQ := distalField_le μ T
  have inv := invariant_distalField μ T
  haveI := square_prob (μ := μ) hQ
  let e : Ω ≃ᵐ Ω := ⟨T,by simpa using (ht 1).measurable,by
    change Measurable ⇑T⁻¹
    simpa using (ht (-1)).measurable⟩
  have hp : MeasurePreserving e μ μ := by change MeasurePreserving T μ μ; simpa using ht 1
  have hm : Measurable[distalField μ T,distalField μ T] e := by
    change Measurable[distalField μ T,distalField μ T] ⇑T
    simpa using inv 1
  have hm' : Measurable[distalField μ T,distalField μ T] e.symm := by
    change Measurable[distalField μ T,distalField μ T] ⇑T⁻¹
    simpa using inv (-1)
  refine WeakOver.of_square hQ e hp hm hm' ?_
  rintro f mf ⟨C,bf⟩ cf h eh
  have ih := (Lp.memLp h).integrable (by norm_num)
  apply kernel_orthogonal hQ ih mf.measurable bf cf
  apply measurable_distal_of_approx ht tower measurable_regFst (integrable_regFst (square_fst hQ))
  have ha := square_compact hQ (fun n => signedTime ht n)
    (fun n => square_time hQ ht inv n) ih (square_iterates hQ ht inv eh) mf.measurable bf
  simpa only [signedTime,MeasurableEquiv.coe_mk,zpow_natCast,Equiv.Perm.coe_pow] using ha

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative

