import Dynamics.EightWeakTests
import Dynamics.EightDualModel
import Dynamics.NextMean
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Real logarithmic times and failure of the strong product test -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.ThreeDot
open Dynamics.JointRotation Dynamics.JointRotation.Convergence
set_option maxHeartbeats 900000

theorem time_floor (n : ℕ) :
    (Nat.log 2 (n+1) : ℤ) = ⌊Real.logb 2 ((n:ℝ)+1)⌋ := by
  rw [← Int.log_natCast (R := ℝ)]
  simpa using (Real.floor_logb_natCast (b := 2) (Nat.cast_nonneg (α := ℝ) (n+1))).symm

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {U V : Equiv.Perm X}

theorem unit_orbit (pres : MeasurePreserving U μ μ) {g : Lp ℂ 2 μ}
    (hg : ‖g‖ = 1) :
    ¬ Tendsto (average fun k => Lp.compMeasurePreservingₗᵢ ℂ ⇑(U^k)
      (by rw [Equiv.Perm.coe_pow]; exact pres.iterate k) g) atTop (𝓝 0) := by
  intro h
  have hh := (average_extract h).norm
  simp only [LinearIsometry.norm_map,hg,norm_zero] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

/-- Strong projection test on bounded measurable inputs. -/
def StrongErgodic (μ : Measure X) (U : Equiv.Perm X) : Prop :=
  ∀ f : X → ℂ, BM f →
    Tendsto (average fun k => element μ (fun x => f ((U^k) x))) atTop
      (𝓝 (element μ (fun _ => ∫ x, f x ∂μ)))

theorem not_strong [IsProbabilityMeasure μ] (m : Measurable ⇑U)
    {f : X → ℂ} (mf : Measurable f) (norm : ∀ x, ‖f x‖ = 1)
    (zero : (∫ x, f x ∂μ) = 0) : ¬ StrongErgodic μ U := by
  intro h
  have b : BM f := ⟨mf,1,zero_le_one,fun x => (norm x).le⟩
  have lim := average_extract (h f b)
  have one (n : ℕ) : ‖element μ (fun x => f ((U^n) x))‖^2 = (1:ℝ) := by
    have meas : Measurable ⇑(U^n) := by rw [Equiv.Perm.coe_pow]; exact m.iterate n
    have bm : BM (fun x => f ((U^n) x)) := ⟨mf.comp meas,1,zero_le_one,fun x => (norm _).le⟩
    rw [square_norm (element_ae bm)]
    simp [norm]
  have z : ‖element μ (fun _ => ∫ x, f x ∂μ)‖^2 = (0:ℝ) := by
    rw [zero,square_norm (element_ae (show BM (fun _ : X => (0:ℂ)) from
      ⟨measurable_const,0,le_rfl,fun _ => norm_zero.le⟩))]
    simp
  have test := lim.norm.pow 2
  simp only [one,z] at test
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds test)

theorem Example.not_strong_product [IsProbabilityMeasure μ] {h : X → ℂ}
    (a : Example μ U V h) : ¬ StrongErgodic (μ.prod μ) (U.prodCongr V) := by
  have m : Measurable ⇑(U.prodCongr V) := a.presU.measurable.prodMap a.presV.measurable
  apply not_strong m (a.meas.comp measurable_fst) (fun x => a.unit x.1)
  simp [integral_fun_fst,a.mean]

theorem Example.weak_failure [IsProbabilityMeasure μ] {h : X → ℂ} (a : Example μ U V h) :
    WeakErgodic μ (U * V⁻¹) ∧ WeakErgodic μ (V * U⁻¹) ∧
    WeakErgodic (μ.prod μ) (U.prodCongr V) ∧ ¬ WeakJoint μ U V ∧
    ¬ StrongErgodic (μ.prod μ) (U.prodCongr V) :=
  ⟨a.mixD.weak, a.mixD'.weak, a.mixProd.weak,
    not_weakJoint ⟨a.meas,1,zero_le_one,fun x => (a.unit x).le⟩ a.triple,
    a.not_strong_product⟩

end Dynamics.ThreeDot
