import Dynamics.EightEigenDef

/-! # Integer iterates of a nonergodic eigenfunction
All orbit identities hold at once on a single conull set. A zero
eigenvalue forces the entire orbit to carry the zero function. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {T : Equiv.Perm X} {f z : X → ℂ}

def fixedPart (f z : X → ℂ) (x : X) : ℂ := if z x = 1 then f x else 0

theorem orbit_law (ht : Pres μ T)
    (he : ∀ᵐ x ∂μ, z (T x) = z x ∧ f (T x) = z x * f x ∧
      (‖f x‖ = 0 ∨ ‖f x‖ = 1) ∧ (f x = 0 → z x = 0)) :
    ∀ᵐ x ∂μ, (∀ m : ℤ, fixedPart f z ((T^m) x) = fixedPart f z x) ∧
      ∃ w : Circle, (∀ m : ℤ, f ((T^m) x) = (w : ℂ)^m * f x) ∧
        fixedPart f z x = (if w = 1 then f x else 0) := by
  filter_upwards [ae_all_iff.mpr fun m : ℤ => (ht m).quasiMeasurePreserving.ae he] with x hx
  have step (m : ℤ) : (T^(m+1)) x = T ((T^m) x) := by
    rw [add_comm,zpow_add,zpow_one]; rfl
  have hz (m : ℤ) : z ((T^m) x) = z x := by
    induction m using Int.induction_on with
    | hz => simp
    | hp n ih => rw [step,(hx _).1,ih]
    | hn n ih =>
      rw [← (hx _).1, ← step, sub_add_cancel, ih]
  have hsucc (m : ℤ) : f ((T^(m+1)) x) = z x * f ((T^m) x) := by
    rw [step,(hx m).2.1,hz]
  by_cases h : z x = 0
  · have hf (m : ℤ) : f ((T^m) x) = 0 := by
      simpa only [sub_add_cancel,h,zero_mul] using hsucc (m-1)
    have h0 : f x = 0 := by simpa using hf 0
    exact ⟨fun m => by simp [fixedPart,hf m,h0], 1, fun m => by simp [hf m,h0],
      by simp [fixedPart,h0]⟩
  have hu (m : ℤ) : ‖f ((T^m) x)‖ = 1 := by
    refine (hx m).2.2.1.resolve_left fun e => h ?_
    exact (hz m).symm.trans ((hx m).2.2.2 (norm_eq_zero.mp e))
  have hnorm : ‖z x‖ = 1 := by
    have e := hu (0+1)
    rwa [hsucc,norm_mul,hu,mul_one] at e
  have hp (m : ℤ) : f ((T^m) x) = (z x)^m * f x := by
    induction m using Int.induction_on with
    | hz => simp
    | hp n ih => rw [hsucc,ih,zpow_add₀ h,zpow_one,mul_assoc,mul_left_comm]
    | hn n ih =>
      apply mul_left_cancel₀ h
      rw [← hsucc,sub_add_cancel,ih,← mul_assoc]
      congr 1
      calc
        _ = (z x) ^ (1 + (-(n:ℤ)-1)) := by rw [show 1 + (-(n:ℤ)-1) = -(n:ℤ) by omega]
        _ = _ := by rw [zpow_add₀ h,zpow_one]
  let w : Circle := ⟨z x,mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine ⟨fun m => ?_,w,hp,?_⟩
  · simp only [fixedPart,hz,hp]
    split <;> simp_all only [one_zpow, one_mul]
  · change (if z x = 1 then f x else 0) = _
    have ew : w = 1 ↔ z x = 1 := Circle.coe_eq_one.symm
    simp only [ew]

def eigenGeom (z : Circle) (N : ℕ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ range N, (z : ℂ)^k

theorem eigen_geom_limit (z : Circle) :
    Tendsto (eigenGeom z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases h : z = 1
  · rw [if_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    simp [eigenGeom, h, hn.ne']
  rw [if_neg h]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖(z:ℂ) - 1‖))
  intro N
  unfold eigenGeom
  rw [geom_sum_eq (mt Circle.coe_eq_one.mp h),norm_mul,norm_inv,Complex.norm_natCast,
    norm_div,mul_comm,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by simp; norm_num)

end Dynamics.JointRotation.Sequences
