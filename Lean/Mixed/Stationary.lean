import Dynamics.JoinLaw
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! A bilateral model for one bounded observation under a measure-preserving endomorphism.
A translated one-sided itinerary is eventually stationary on every cylinder. Compactness
then supplies a simultaneous extension, without imposing regularity on the source space. -/
open Filter Topology MeasureTheory Dynamics.JointRotation
noncomputable section
namespace Mixed
namespace Bilateral

abbrev Letter := Set.Icc (-1 : ℝ) 1
abbrev Path := ℤ → Letter

def step : Equiv.Perm Path where
  toFun y j := y (j + 1)
  invFun y j := y (j - 1)
  left_inv y := by funext j; change y (j - 1 + 1) = y j; rw [sub_add_cancel]
  right_inv y := by funext j; change y (j + 1 - 1) = y j; rw [add_sub_cancel_right]

theorem step_continuous : Continuous step := continuous_pi fun j => continuous_apply (j+1)
theorem back_continuous : Continuous ⇑step⁻¹ := continuous_pi fun j => continuous_apply (j-1)

theorem step_pow (n : ℕ) (y : Path) (j : ℤ) : (step ^ n) y j = y (j + n) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih]
    change y (j + n + 1) = _
    rw [Nat.cast_succ, add_assoc]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : X → X} {f : X → Letter}

def past (S : X → X) (f : X → Letter) (n : ℕ) (x : X) : Path :=
  fun j => f ((S^[(j+n).toNat]) x)

omit [IsProbabilityMeasure μ] in
theorem past_meas (hs : MeasurePreserving S μ μ) (hf : Measurable f) (n : ℕ) :
    Measurable (past S f n) :=
  measurable_pi_lambda _ (fun _ => hf.comp (hs.iterate _).measurable)

theorem past_limit (hs : MeasurePreserving S μ μ) (hf : Measurable f) :
    ∃ ν : Measure Path, IsProbabilityMeasure ν ∧
      ∀ F : Path → ℂ, Continuous F →
        Tendsto (fun n => ∫ x, F (past S f n x) ∂μ)
          (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (∫ y, F y ∂ν)) := by
  letI : ∀ n, IsProbabilityMeasure (μ.map (past S f n)) :=
    fun n => isProbabilityMeasure_map (past_meas hs hf n).aemeasurable
  obtain ⟨ν,hν,ht⟩ := Join.probability_limit (fun n => μ.map (past S f n)) (Ultrafilter.of atTop)
  refine ⟨ν,hν,fun F hF => (ht F hF).congr fun n => ?_⟩
  exact integral_map (past_meas hs hf n).aemeasurable hF.aestronglyMeasurable

variable {ν : Measure Path} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem invariant (hs : MeasurePreserving S μ μ) (hf : Measurable f)
    (ht : ∀ F : Path → ℂ, Continuous F →
      Tendsto (fun n => ∫ x, F (past S f n x) ∂μ)
        (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (∫ y, F y ∂ν))) :
    MeasurePreserving step ν ν := by
  have ms := step_continuous.measurable
  letI := isProbabilityMeasure_map (μ := ν) ms.aemeasurable
  refine ⟨ms,ext_of_generate_finite (measurableCylinders (fun _ : ℤ => Letter))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)⟩
  intro t h
  obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders _).mp h
  let R (y : Path) : I → Letter := fun i => y i
  have cr : Continuous R := continuous_pi fun i => continuous_apply i.val
  have law : (ν.map step).map R = ν.map R := by
    apply Join.measure_ext
    intro F hF
    rw [integral_map cr.measurable.aemeasurable hF.aestronglyMeasurable,
        integral_map cr.measurable.aemeasurable hF.aestronglyMeasurable]
    change (∫ x, (F ∘ R) x ∂ν.map step) = _
    rw [integral_map ms.aemeasurable (hF.comp cr).aestronglyMeasurable]
    apply tendsto_nhds_unique (ht ((F ∘ R) ∘ step) ((hF.comp cr).comp step_continuous))
    refine (ht (F ∘ R) (hF.comp cr)).congr' ?_
    have large : ∀ᶠ n : ℕ in atTop, ∀ j : I, 0 ≤ j.val + (n : ℤ) := by
      apply eventually_all.mpr
      intro j
      filter_upwards [eventually_ge_atTop (-j.val).toNat] with n hn
      omega
    filter_upwards [large.filter_mono (Ultrafilter.of_le _)] with n hn
    let G := (F ∘ R) ∘ past S f n
    have mg : Measurable G := (hF.comp cr).measurable.comp (past_meas hs hf n)
    calc
      (∫ x, (F ∘ R) (past S f n x) ∂μ) = ∫ x, G x ∂μ.map S := by rw [hs.map_eq]; rfl
      _ = ∫ x, G (S x) ∂μ := integral_map hs.measurable.aemeasurable mg.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        refine ae_of_all μ (fun x => ?_)
        change F (R (past S f n (S x))) = F (R (step (past S f n x)))
        congr 1
        funext j
        change f ((S^[(j.val+n).toNat]) (S x)) = f ((S^[(j.val+1+n).toNat]) x)
        rw [show (j.val+1+n).toNat = (j.val+n).toNat.succ by specialize hn j; omega,
          Function.iterate_succ_apply]
  have e := congrArg (fun ρ : Measure (I → Letter) => ρ B) law
  dsimp at e
  rw [Measure.map_apply cr.measurable hB, Measure.map_apply cr.measurable hB] at e
  exact e

theorem future (hs : MeasurePreserving S μ μ) (hf : Measurable f)
    (ht : ∀ F : Path → ℂ, Continuous F →
      Tendsto (fun n => ∫ x, F (past S f n x) ∂μ)
        (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (∫ y, F y ∂ν))) :
    ν.map (fun y (n : ℕ) => ((step ^ n) y 0 : ℝ)) =
    μ.map (fun x (n : ℕ) => (f ((S^[n]) x) : ℝ)) := by
  let A (y : Path) (n : ℕ) : ℝ := (step ^ n) y 0
  let B (x : X) (n : ℕ) : ℝ := f ((S^[n]) x)
  have ca : Continuous A := by
    apply continuous_pi
    intro i
    simp only [A,step_pow]
    exact continuous_subtype_val.comp (continuous_apply _)
  have mb : Measurable B := measurable_pi_lambda _ fun _ =>
    measurable_subtype_coe.comp (hf.comp (hs.iterate _).measurable)
  change ν.map A = μ.map B
  apply Join.measure_ext
  intro F hF
  rw [integral_map ca.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_map mb.aemeasurable hF.aestronglyMeasurable]
  apply tendsto_nhds_unique (ht (F ∘ A) (hF.comp ca))
  refine tendsto_const_nhds.congr fun n => ?_
  have e : A ∘ past S f n = B ∘ (S^[n]) := by
    funext x i
    simp [A, B, step_pow, past]
    rw [← Nat.cast_add, Int.toNat_natCast, Function.iterate_add_apply]
  change (∫ x, F (B x) ∂μ) = (∫ x, F ((A ∘ past S f n) x) ∂μ)
  rw [e]
  symm
  change (∫ x, (F ∘ B) ((S^[n]) x) ∂μ) = _
  rw [← integral_map (hs.iterate n).measurable.aemeasurable
    (hF.measurable.comp mb).aestronglyMeasurable, (hs.iterate n).map_eq]
  rfl

end Bilateral
open Bilateral

theorem stationary {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X → X} {h : X → ℝ} (hs : MeasurePreserving S μ μ) (hm : Measurable h)
    (hb : ∀ x, |h x| ≤ 1) :
    ∃ (ν : Measure (ℤ → Set.Icc (-1 : ℝ) 1)) (U : Equiv.Perm (ℤ → Set.Icc (-1 : ℝ) 1))
      (H : (ℤ → Set.Icc (-1 : ℝ) 1) → ℝ),
      IsProbabilityMeasure ν ∧ Pres ν U ∧ Measurable H ∧ (∀ y, |H y| ≤ 1) ∧
      ν.map (fun y (n : ℕ) => H ((U ^ n) y)) = μ.map (fun x (n : ℕ) => h ((S^[n]) x)) := by
  let f (x : X) : Letter := ⟨h x,abs_le.mp (hb x)⟩
  have hf : Measurable f := hm.subtype_mk
  obtain ⟨ν,hν,ht⟩ := past_limit hs hf
  have hp := invariant hs hf ht
  refine ⟨ν,step,fun y => y 0,hν,?_,measurable_subtype_coe.comp (measurable_pi_apply _),
    fun y => abs_le.mpr (y 0).property,future hs hf ht⟩
  let e : Path ≃ᵐ Path := ⟨step,step_continuous.measurable,back_continuous.measurable⟩
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Equiv.Perm.coe_pow]
    exact hp.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm e hp).iterate _

end Mixed
