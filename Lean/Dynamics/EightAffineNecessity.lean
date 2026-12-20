import Dynamics.EightAffineStatement

/-! # Rotation witnesses for the universal affine criterion

A single translation on the product torus detects a prescribed frequency.
One nontrivial coordinate makes the product of invariant projections vanish. -/
open MeasureTheory MeasurableSpace Filter Topology
noncomputable section
namespace Dynamics.JointRotation.Affine

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2300

theorem necessity {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ} (h : GlobalAffine ρ) :
    Cancels ρ := by
  intro θ ne
  let K := Additive (ι → Circle)
  letI : CompactSpace K := inferInstanceAs (CompactSpace (ι → Circle))
  letI : T2Space K := inferInstanceAs (T2Space (ι → Circle))
  letI : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (ι → Circle))
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.addHaarMeasure ⊤
  letI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let A := ContinuousAddEquiv.refl K
  let b : K := Additive.ofMul θ
  let T : Equiv.Perm K := MulAction.toPermHom (ι → Circle) (ι → Circle) θ
  let f (i : ι) (x : K) : ℂ := x.toMul i
  have aff (x : K) : T x = A x + b := add_comm b x
  have eig (i : ι) (n : ℤ) (x : K) : f i ((T ^ n) x) = (θ i : ℂ)^n * f i x := by
    change (↑(((MulAction.toPermHom (ι → Circle) (ι → Circle) θ ^ n) x.toMul) i) : ℂ) = _
    rw [perm_iter]
    change ((θ i ^ n : Circle) : ℂ) * (x.toMul i : ℂ) = _
    rw [coe_pow]
  have bm (i : ι) : BM (f i) := by
    have c : Continuous (f i) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_toMul)
    exact ⟨c.measurable,1,zero_le_one,fun _ => (Circle.norm_coe _).le⟩
  have lim := h μ (fun _ => T) (fun _ => A) (fun _ => b)
    (fun _ => aff) (fun _ _ _ => rfl) f bm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have z := project_zero (preserve μ T A b aff) (bm i) (z := θ i) hi
    (fun n => ae_of_all μ (eig i n))
  have avg (n : ℕ) (x : K) : average (ρ n) (fun _ => T) f x =
      fourier (ρ n) θ * ∏ j, f j x := by
    unfold average fourier
    rw [← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => eig j (m j) x)
  have eq (n : ℕ) : (∫ x, ‖average (ρ n) (fun _ => T) f x -
      ∏ j, μ[f j|invariants T] x‖ ^ 2 ∂μ) = ‖fourier (ρ n) θ‖^2 := by
    trans ∫ _ : K, ‖fourier (ρ n) θ‖^2 ∂μ
    · apply integral_congr_ae
      filter_upwards [z] with x hx
      have hz : (∏ j, μ[f j|invariants T] x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hx.symm
      simp only [hz,sub_zero,avg,norm_mul,norm_prod,f,Circle.norm_coe,Finset.prod_const_one,mul_one]
    · simp
  simp_rw [eq] at lim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using lim.sqrt

end Dynamics.JointRotation.Affine
