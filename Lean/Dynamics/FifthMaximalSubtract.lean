import Dynamics.FifthMaximalSpectrum

/-! # Centering the marked coordinate without losing the signal

An independence statement tested only on real observables suffices for
complex test products. We subtract the conditional expectation at the
source, using a disk-valued representative everywhere, then divide by two.
-/
noncomputable section
open MeasureTheory Filter
open scoped Classical ComplexConjugate InnerProductSpace
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
open Diagonal
set_option maxHeartbeats 900000
variable {Ω K Y : Type} {J L : MeasurableSpace Ω} {H : MeasurableSpace K}
  [mΩ : MeasurableSpace Ω] [mK : MeasurableSpace K] [mY : MeasurableSpace Y]
  {m : Measure K} [IsProbabilityMeasure m] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {q : Ω → K} {p : Ω → Y} {a : K → ℂ} {u : Y → ℂ}

theorem centered_complex_of_real (hl : L ≤ mΩ)
    (ind : ∀ f : Ω → ℝ, StronglyMeasurable[J] f → ν[f|L] =ᵐ[ν] fun _ => ∫ x, f x ∂ν)
    {g : Ω → ℂ} (hg : StronglyMeasurable[J] g) (ig : Integrable g ν)
    (hz : (∫ x, g x ∂ν) = 0) : ν[g|L] =ᵐ[ν] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hl ig
    (fun _ _ _ => integrable_zero _ _ _) ?_ aestronglyMeasurable_zero).symm
  intro t ht _
  have re := ind _ (Complex.continuous_re.comp_stronglyMeasurable hg)
  have im := ind _ (Complex.continuous_im.comp_stronglyMeasurable hg)
  have ere := (setIntegral_condExp hl ig.re ht).symm.trans
    (integral_congr_ae (ae_restrict_of_ae re))
  have eim := (setIntegral_condExp hl ig.im ht).symm.trans
    (integral_congr_ae (ae_restrict_of_ae im))
  simp only [Pi.zero_apply,integral_zero]
  apply Complex.ext
  · change RCLike.re (0:ℂ) = RCLike.re (∫ x in t, g x ∂ν)
    rw [← integral_re ig.integrableOn,ere]
    change _ = ∫ _ in t, (∫ x, RCLike.re (g x) ∂ν) ∂ν
    rw [integral_re ig,hz]
    simp
  · change RCLike.im (0:ℂ) = RCLike.im (∫ x in t, g x ∂ν)
    rw [← integral_im ig.integrableOn,eim]
    change _ = ∫ _ in t, (∫ x, RCLike.im (g x) ∂ν) ∂ν
    rw [integral_im ig,hz]
    simp

theorem centered_complex_pair (hl : L ≤ mΩ)
    {w g : Ω → ℂ} (mw : StronglyMeasurable[L] w) (iw : MemLp w 2 ν)
    (ig : MemLp g 2 ν) (hz : ν[g|L] =ᵐ[ν] 0) :
    (∫ x, w x * conj (g x) ∂ν) = 0 := by
  let F := ig.toLp g
  let W := iw.toLp w
  have mw' : AEStronglyMeasurable[L] W ν := ⟨w,mw,iw.coeFn_toLp⟩
  have z : (condExpL2 ℂ ℂ hl F : Lp ℂ 2 ν) = 0 :=
    Lp.ext (((ig.condExpL2_ae_eq_condExp (𝕜 := ℂ) hl).trans hz).trans
      (Lp.coeFn_zero ℂ 2 ν).symm)
  have e := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) hl F W mw'
  rw [z,inner_zero_left,L2.inner_def] at e
  refine (integral_congr_ae ?_).trans e.symm
  filter_upwards [ig.coeFn_toLp,iw.coeFn_toLp] with x hx hy
  simp only [F,W,RCLike.inner_apply,hx,hy]

theorem subtract_marked (hq : MeasurePreserving q ν m) (hp : Measurable p) (hh : H ≤ mK)
    (ind : ∀ f : Ω → ℝ, StronglyMeasurable[mY.comap p] f →
      ν[f|H.comap q] =ᵐ[ν] fun _ => ∫ x, f x ∂ν)
    (ha : Measurable a) (ba : ∀ x, ‖a x‖ ≤ 1)
    (hu : Measurable u) (bu : ∀ y, ‖u y‖ ≤ 1) (hz : (∫ x, u (p x) ∂ν) = 0) :
    ∃ b : K → ℂ, Measurable b ∧ (∀ x, ‖b x‖ ≤ 1) ∧ m[b|H] =ᵐ[m] 0 ∧
      (∫ x, a (q x) * u (p x) ∂ν) = 2 * ∫ x, b (q x) * u (p x) ∂ν := by
  let P (x : K) := if ‖m[a|H] x‖ ≤ 1 then m[a|H] x else 0
  have mp : Measurable[H] P := by
    have h : Measurable[H] m[a|H] := stronglyMeasurable_condExp.measurable
    have clip : Measurable (fun z : ℂ => if ‖z‖ ≤ 1 then z else 0) :=
      Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
        measurable_id measurable_const
    exact clip.comp h
  have bp (x) : ‖P x‖ ≤ 1 := by
    unfold P
    split
    · assumption
    · simp
  have ep : P =ᵐ[m] m[a|H] := by
    filter_upwards [cond_unit (μ := m) hh ha ba] with x hx
    exact if_pos hx
  let b := (2:ℂ)⁻¹ • (a-P)
  have mP := mp.mono hh le_rfl
  have ia : Integrable a m := BM.int ⟨ha,1,zero_le_one,ba⟩
  have ip : Integrable P m := BM.int ⟨mP,1,zero_le_one,bp⟩
  refine ⟨b,(ha.sub mP).const_smul _,?_,?_,?_⟩
  · intro x
    simp only [b,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,norm_mul,norm_inv]
    have h := (norm_sub_le (a x) (P x)).trans (add_le_add (ba x) (bp x))
    norm_num
    linarith
  · have ez := condExp_sub ia ip H
    rw [condExp_of_stronglyMeasurable hh mp.stronglyMeasurable ip] at ez
    refine (condExp_smul (2:ℂ)⁻¹ (a-P) H).trans ?_
    filter_upwards [ez,ep] with x hx hy
    simp [hx,hy]
  · have hL : H.comap q ≤ mΩ :=
      (MeasurableSpace.comap_mono hh).trans (measurable_iff_comap_le.mp hq.measurable)
    let g (x : Ω) := conj (u (p x))
    have ig : MemLp g 2 ν :=
      MemLp.of_bound (Complex.continuous_conj.measurable.comp (hu.comp hp)).aestronglyMeasurable 1
        (ae_of_all _ fun x => by simpa [g] using bu (p x))
    have wg : MemLp (P ∘ q) 2 ν :=
      MemLp.of_bound (mP.comp hq.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun x => bp (q x))
    have zg : (∫ x, g x ∂ν) = 0 := by simp [g,integral_conj,hz]
    have z := centered_complex_of_real hL ind
      (Complex.continuous_conj.measurable.comp (hu.comp (comap_measurable p))).stronglyMeasurable
      (ig.integrable (by norm_num)) zg
    have orth := centered_complex_pair hL
      (mp.comp (comap_measurable q)).stronglyMeasurable wg ig z
    simp only [Function.comp_apply,g,starRingEnd_self_apply] at orth
    have prod {c : K → ℂ} (mc : Measurable c) (bc : ∀ y, ‖c y‖ ≤ 1) :
        Integrable (fun x => c (q x) * u (p x)) ν :=
      BM.int ⟨(mc.comp hq.measurable).mul (hu.comp hp),1,zero_le_one,fun x => by
        rw [norm_mul]
        exact mul_le_one₀ (bc _) (norm_nonneg _) (bu _)⟩
    rw [← integral_const_mul]
    refine (show _ = (∫ x, a (q x) * u (p x) ∂ν) - ∫ x, P (q x) * u (p x) ∂ν by
      rw [orth,sub_zero]).trans ?_
    rw [← integral_sub (prod ha ba) (prod mP bp)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [b,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring)

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
