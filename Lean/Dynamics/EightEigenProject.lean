import Dynamics.EightEigenOrbit
import Dynamics.JAInvariant

/-! # Identifying the conditional expectation
Test the ordinary geometric means on every invariant set. This avoids
both a measurable choice of ergodic components and a spectral theorem. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {f g : X → ℂ}

theorem mean_bound (N : ℕ) (u : ℕ → ℂ) (h : ∀ k, ‖u k‖ ≤ 1) :
    ‖(∑ k ∈ range N, u k) / (N : ℂ)‖ ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn]
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => h k)).trans ?_)
  simp

theorem fixed_meas (ht : Pres μ T) (hg : EssentialTest μ g)
    (hs : ∀ᵐ x ∂μ, ∀ m : ℤ, g ((T^m) x) = g x) :
    AEStronglyMeasurable[invariants T] g μ := by
  obtain ⟨w,hw,e⟩ := hg.represent
  have hw' : w =ᵐ[μ] μ[w|invariants T] := by
    apply project_fixed ht hw
    intro m
    filter_upwards [hs,e,(ht m).quasiMeasurePreserving.ae e] with x h e₁ e₂
    exact e₂.symm.trans ((h m).trans e₁)
  exact ⟨_,stronglyMeasurable_condExp,e.trans hw'⟩

omit [IsProbabilityMeasure μ] in
theorem fixed_integral (ht : Pres μ T) {s : Set X} (hs : MeasurableSet[invariants T] s)
    (n : ℕ) : (∫ x in s, f ((T^(n:ℤ)) x) ∂μ) = ∫ x in s, f x ∂μ := by
  obtain ⟨hm,hi⟩ := measurableSet_invariants.mp hs
  have hi' (x : X) : (T^(n:ℤ)) x ∈ s ↔ x ∈ s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
      exact (Set.ext_iff.mp hi _).trans ih
  let e : X ≃ᵐ X := ⟨T ^ (n:ℤ),(ht _).measurable, by
    change Measurable ⇑(T ^ (n:ℤ))⁻¹
    rw [← zpow_neg]
    exact (ht _).measurable⟩
  rw [← integral_indicator hm,← integral_indicator hm,
    ← (ht (n:ℤ)).integral_comp e.measurableEmbedding (s.indicator f)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Set.indicator,hi',Set.mem_setOf_eq])

theorem fixed_criterion (ht : Pres μ T) (mf : AEMeasurable f μ)
    (bf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (mg : AEStronglyMeasurable[invariants T] g μ)
    (bg : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
      (∑ k ∈ range N, f ((T^(k:ℤ)) x)) / (N:ℂ)) atTop (𝓝 (g x))) :
    g =ᵐ[μ] μ[f|invariants T] := by
  have fi : Integrable f μ := (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable bf
  have gi : Integrable g μ := (integrable_const (1:ℝ)).mono' (mg.mono (invariants_le T)) bg
  refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) fi
    (fun _ _ _ => gi.integrableOn) ?_ mg
  intro s hs _
  let F (N : ℕ) (x : X) := (∑ k ∈ range N, f ((T^(k:ℤ)) x)) / (N:ℂ)
  have fm (N : ℕ) : AEMeasurable (F N) μ :=
    ((range N).aemeasurable_sum (fun k _ =>
      mf.comp_quasiMeasurePreserving (ht _).quasiMeasurePreserving)).div_const _
  have fb (N : ℕ) : ∀ᵐ x ∂μ, ‖F N x‖ ≤ 1 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ =>
      (ht (k:ℤ)).quasiMeasurePreserving.ae bf] with x hx
    exact mean_bound N (fun k => f ((T^(k:ℤ)) x)) hx
  have htend := tendsto_integral_of_dominated_convergence (F := F) (f := g)
    (μ := μ.restrict s) (fun _ => (1:ℝ)) (fun N => (fm N).aestronglyMeasurable.restrict)
    (integrable_const _) (fun N => ae_restrict_of_ae (fb N)) (ae_restrict_of_ae hl)
  refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hi (k : ℕ) (_ : k ∈ range N) :
      Integrable (fun x => f ((T^(k:ℤ)) x)) (μ.restrict s) :=
    (((ht (k:ℤ)).integrable_comp fi.aestronglyMeasurable).mpr fi).integrableOn
  unfold F
  rw [integral_div,integral_finset_sum _ hi]
  simp_rw [fixed_integral ht hs]
  simp [hn.ne',mul_div_cancel_left₀]

end Dynamics.JointRotation.Sequences
