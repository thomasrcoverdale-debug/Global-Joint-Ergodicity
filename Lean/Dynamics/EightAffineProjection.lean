import Dynamics.EightAffinePoints
import Dynamics.NextFactor

/-! # The pure point factor of one transformation without ergodicity

The existing radial coding argument applies directly to one map.
No transfer of eigenfunctions between maps is needed. -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Diagonal Diagonal.Coding

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {T : Equiv.Perm X}

def pureField (μ : Measure X) (T : Equiv.Perm X) :=
  eigenField μ (fun _ : Unit => T)

theorem pureField_le (μ : Measure X) (T : Equiv.Perm X) :
    pureField μ T ≤ ‹MeasurableSpace X› := eigenField_le _ _

theorem pure_le (ht : Pres μ T) : pureField μ T ≤ supported (obs μ T) := by
  refine iSup_le fun _ => iSup_le fun z => iSup_le fun v => iSup_le fun hv => ?_
  let g (x : X) := compress (v x)
  have m : Measurable g := compress_meas.comp (Lp.stronglyMeasurable v).measurable
  have gm : Measurable fun x => (g x : ℂ) := measurable_subtype_coe.comp m
  have ge : ∀ᵐ x ∂μ, (g (T x) : ℂ) = (z:ℂ) * (g x : ℂ) := by
    filter_upwards [hv] with x hx
    change v (T x) = _ at hx
    simp only [g,hx,compress_mul]
  have gb (x : X) : ‖(g x : ℂ)‖ ≤ 1 := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (g x).property
  let a : Atom μ T := ⟨g,⟨gm,1,zero_le_one,gb⟩,z,eigen_iterate (g := fun x => (g x : ℂ)) (z := z) ht ge⟩
  have hcoord : Measurable[supported (obs μ T)] g := coord (obs μ T) a
  have hraw : Measurable[supported (obs μ T)] (⇑v) := by
    have e : (⇑v) = recover ∘ g := funext fun x => (recover_compress (v x)).symm
    rw [e]
    exact recover_meas.comp hcoord
  exact hraw.comap_le

variable [IsProbabilityMeasure μ]

theorem poly_pure {f : X → ℂ} (ht : Pres μ T) (hf : Poly μ T f) :
    AEStronglyMeasurable[pureField μ T] f μ := by
  induction hf with
  | @atom f hf =>
    obtain ⟨⟨hm,B,_,hb⟩,z,hz⟩ := hf
    have hp : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
    have eq : ∀ᵐ x ∂μ, hp.toLp f (T x) = (z:ℂ) * hp.toLp f x := by
      have hu : MeasurePreserving T μ μ := by simpa using ht 1
      have e : ∀ᵐ x ∂μ, f (T x) = (z:ℂ) * f x := by simpa using hz 1
      filter_upwards [hp.coeFn_toLp,hu.quasiMeasurePreserving.tendsto_ae.eventually
        hp.coeFn_toLp,e] with x hx hy he
      rw [hy,hx,he]
    exact (eigen_meas (U := fun _ : Unit => T) () z (hp.toLp f) eq).congr hp.coeFn_toLp
  | add _ _ ih jh => exact ih.add jh

theorem pure_approx (ht : Pres μ T) {g : X → ℂ} (hg : Measurable[pureField μ T] g)
    (bg : BM g) : Approx μ T g := by
  refine ⟨bg,fun ε hε => ?_⟩
  have lp {f : X → ℂ} (b : BM f) : MemLp f 2 μ := by
    obtain ⟨hm,C,_,hb⟩ := b
    exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have dense : ∃ w, Poly μ T w ∧ (∫ x, ‖g x - w x‖ ^ 2 ∂μ) < ε^2 := by
    have h := lp bg
    obtain ⟨s,hs,H,mH,e⟩ := factors _ (hg.mono (pure_le ht) le_rfl)
    letI : Countable s := hs.to_subtype
    letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let p := code (obs μ T) s
    have mp : Measurable p := measurable_pi_lambda _ fun j => obs_meas j.val
    haveI : IsProbabilityMeasure (μ.map p) := isProbabilityMeasure_map mp.aemeasurable
    rw [e] at h ⊢
    exact pull_dense mp (Coding.separates s) mH h _ (sq_pos_of_pos hε)
  obtain ⟨w,hw,h⟩ := dense
  refine ⟨w,hw,?_⟩
  let f := g-w
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ := (lp (bg.sub hw.bm)).norm.integrable_sq
  have h' : (∫ x, (2 * ε) * ‖f x‖ ∂μ) ≤ (∫ x, ‖f x‖ ^ 2 + ε ^ 2 ∂μ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (hi.add (integrable_const _)) (ae_of_all _ fun x => ?_)
    change 2 * ε * ‖f x‖ ≤ ‖f x‖ ^ 2 + ε ^ 2
    nlinarith only [sq_nonneg (‖f x‖ - ε)]
  rw [integral_const_mul,integral_add hi (integrable_const _)] at h'
  simp [integral_const] at h'
  change (∫ x, ‖f x‖ ^ 2 ∂μ) < ε^2 at h
  change (∫ x, ‖f x‖ ∂μ) < ε
  apply (mul_lt_mul_iff_of_pos_left (show 0 < 2 * ε by positivity)).mp
  linarith only [h,h']

end Dynamics.JointRotation.Affine
