import Mixed.BlocksCore
import Mixed.Mean
import Mixed.Stationary

/-! # Scalar limits for affine products along consecutive samples

The one-sided path law controls the norms of ordinary ergodic averages.
Hence the bilateral model still has zero invariant conditional mean.
Only then do we apply the v8 characteristic-factor conclusion to the model.
-/

open Filter MeasureTheory MeasurableSpace Finset Topology
open Dynamics.JointRotation Dynamics.JointRotation.Sequences

noncomputable section
namespace Mixed

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X → X} {h : X → ℝ}

/-- Recover the zero invariant projection just from expected absolute averages. -/
private lemma zero_mean (hs : MeasurePreserving S μ μ) (mh : Measurable h)
    (bh : ∀ x, |h x| ≤ 1)
    (t : Tendsto (fun N : ℕ => ∫ x, |(∑ n ∈ range N, h (S^[n+1] x)) / (N:ℝ)| ∂μ)
      atTop (𝓝 0)) :
    μ[h|invariants S] =ᵐ[μ] 0 := by
  let u := μ[h|invariants S]
  let A (N : ℕ) (x : X) := (∑ n ∈ range N, h (S^[n+1] x)) / (N:ℝ)
  have iu : Integrable u μ := integrable_condExp
  have ih : Integrable h μ :=
    (integrable_const (1:ℝ)).mono' mh.aestronglyMeasurable
      (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using bh x)
  have iA (N) : Integrable (A N) μ := by
    apply Integrable.div_const
    exact integrable_finset_sum _ fun n _ =>
      ((hs.iterate (n+1)).integrable_comp ih.1).mpr ih
  have z : (∫ x, |u x| ∂μ) ≤ 0 := by
    have ht := (meanL1 hs h mh ⟨1,bh⟩).add t
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    refine Eventually.of_forall fun N => ?_
    change (∫ x, |u x| ∂μ) ≤ (∫ x, |(A N - u) x| ∂μ) + ∫ x, |A N x| ∂μ
    rw [← integral_add ((iA N).sub iu).abs (iA N).abs]
    refine integral_mono iu.abs (((iA N).sub iu).abs.add (iA N).abs) (fun x => ?_)
    change |u x| ≤ |A N x - u x| + |A N x|
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) iu.abs).mp
    (le_antisymm z (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [he] with x hx
  exact abs_eq_zero.mp hx

private lemma affine_product_integrable (hs : MeasurePreserving S μ μ)
    (mh : Measurable h) (bh : ∀ x, |h x| ≤ 1)
    {m : ℕ} (b : Fin m → ℝ) (a : Fin m → ℕ) :
    Integrable (fun x => ∏ j, (1 + b j * h (S^[a j] x))) μ := by
  have hm : Measurable (fun x => ∏ j, (1 + b j * h (S^[a j] x))) :=
    Finset.measurable_prod _ fun j _ =>
      measurable_const.add (measurable_const.mul (mh.comp (hs.iterate _).measurable))
  refine (integrable_const (∏ j, (1 + |b j|))).mono' hm.aestronglyMeasurable
    (ae_of_all μ fun x => ?_)
  rw [Real.norm_eq_abs,Finset.abs_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_one]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) (bh _)) _

/-- A product of affine factors in a centered observable has limiting scalar
average one, even on a noninvertible system with no standard-space hypothesis. -/
theorem block (hs : MeasurePreserving S μ μ) (d : ℕ → ℕ)
    (hd : ∀ m : ℕ, AllPhases (fun (j : Fin m) n => (d (n + j.val) : ℤ))) (h : X → ℝ)
    (mh : Measurable h) (bh : ∀ x, |h x| ≤ 1) (zero : μ[h|invariants S] =ᵐ[μ] 0)
    {m : ℕ} (b : Fin m → ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ∫ x,
      ∏ j, (1 + b j * h (S^[d (n+1+j.val)] x)) ∂μ) / (N:ℝ)) atTop (𝓝 1) := by
  obtain ⟨ν,U,H,hn,hU,mH,bH,law⟩ := stationary hs mh bh
  have mp : MeasurePreserving U ν ν := by simpa using hU 1
  simp_rw [Equiv.Perm.coe_pow] at law
  have tr (F : (ℕ → ℝ) → ℝ) (mF : Measurable F) :
      (∫ y, F (fun n => H ((⇑U)^[n] y)) ∂ν) = ∫ x, F (fun n => h (S^[n] x)) ∂μ := by
    have ms : Measurable (fun x (n:ℕ) => h (S^[n] x)) :=
      measurable_pi_lambda _ (fun n => mh.comp (hs.iterate n).measurable)
    have mu : Measurable (fun y (n:ℕ) => H ((⇑U)^[n] y)) :=
      measurable_pi_lambda _ (fun n => mH.comp (mp.iterate n).measurable)
    rw [← integral_map mu.aemeasurable mF.aestronglyMeasurable, law,
      integral_map ms.aemeasurable mF.aestronglyMeasurable]
  have zeroH : ν[H|invariants U] =ᵐ[ν] 0 := by
    apply zero_mean mp mH bH
    refine (meanL1 hs h mh ⟨1,bh⟩).congr fun N => ?_
    refine Eq.trans ?_
      (tr (fun z => |(∑ n ∈ range N, z (n+1)) / (N:ℝ)|) (by fun_prop)).symm
    apply integral_congr_ae
    filter_upwards [zero] with x hx
    simp [hx]
  refine (invertible_test d (hd m) b U hU mH bH zeroH).congr fun N => ?_
  let F (z : ℕ → ℝ) := (∑ n ∈ range N, ∏ j, (1 + b j*z (d (n+1+j.val)))) / (N:ℝ)
  refine (tr F (by unfold F; fun_prop)).trans ?_
  dsimp only [F]
  rw [integral_div,integral_finset_sum]
  exact fun n _ => affine_product_integrable hs mh bh b (fun j => d (n+1+j.val))

end Mixed
