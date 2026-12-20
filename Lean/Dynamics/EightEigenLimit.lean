import Dynamics.EightEigenProject
import Dynamics.EightEigenDominated

/-! # Global equidistribution from scalar cancellation
No ergodicity or commutation is needed for this direction. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {f : X → ℂ}

omit [IsProbabilityMeasure μ] in
theorem EigenOn.bdd (h : EigenOn μ T f) : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := by
  obtain ⟨_,z,_,hz⟩ := h
  filter_upwards [hz] with x hx
  rcases hx.2.2.1 with e|e <;> simp [e]

theorem EigenOn.projection (ht : Pres μ T) (h : EigenOn μ T f) :
    ∀ᵐ x ∂μ, ∃ w : Circle, (∀ m : ℤ, f ((T^m) x) = (w:ℂ)^m * f x) ∧
      μ[f|invariants T] x = (if w = 1 then f x else 0) := by
  have bf := h.bdd
  obtain ⟨hf,z,hz,he⟩ := h
  have ho := orbit_law ht he
  have bg : ∀ᵐ x ∂μ, ‖fixedPart f z x‖ ≤ 1 := by
    filter_upwards [bf] with x hx
    by_cases e : z x = 1 <;> simp [fixedPart,e,hx]
  have hm : AEMeasurable (fixedPart f z) μ :=
    hf.1.indicator₀ (nullMeasurableSet_eq_fun hz.1 (aemeasurable_const (b := (1:ℂ))))
  have eq : fixedPart f z =ᵐ[μ] μ[f|invariants T] := by
    refine fixed_criterion ht hf.1 bf (fixed_meas ht ⟨hm,1,zero_le_one,bg⟩
      (ho.mono fun _ hx => hx.1)) bg ?_
    filter_upwards [ho] with x hx
    obtain ⟨w,hw,eq⟩ := hx.2
    rw [eq]
    have lim := (eigen_geom_limit w).mul_const (f x)
    rw [ite_mul,one_mul,zero_mul] at lim
    refine lim.congr' (Eventually.of_forall fun N => ?_)
    simp_rw [hw,zpow_natCast]
    rw [eigenGeom,mul_assoc,sum_mul,div_eq_inv_mul]
  filter_upwards [ho,eq] with x hx e
  exact e ▸ hx.2

variable {a : ι → ℕ → ℤ} {U : ι → Equiv.Perm X} {F : ι → X → ℂ}

theorem phase_limit (h : Fourier a) (w : ι → Circle) (c : ι → ℂ) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ∏ i, ((w i:ℂ)^a i (n+1) * c i)) / (N:ℂ))
      atTop (𝓝 (∏ i, (if w i = 1 then c i else 0))) := by
  by_cases he : w = 1
  · subst w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    simp [hn.ne',mul_div_cancel_left₀]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [prod_eq_zero (mem_univ i) (if_neg hi)]
  have lim := (h w he).mul_const (∏ i, c i)
  rw [zero_mul] at lim
  refine lim.congr' (Eventually.of_forall fun N => ?_)
  simp_rw [prod_mul_distrib]
  rw [← sum_mul,div_mul_eq_mul_div]

theorem eigen_limit (h : Fourier a) (hu : ∀ i, Pres μ (U i))
    (hf : ∀ i, EigenOn μ (U i) (F i)) : InvariantLimit a μ U F := by
  unfold InvariantLimit
  refine bounded_L2 ?_ ?_ ?_ ?_
  · intro N
    refine AEMeasurable.div_const ((range N).aemeasurable_sum fun n _ =>
      univ.aemeasurable_prod fun i _ => ?_) _
    exact (hf i).1.1.comp_quasiMeasurePreserving (hu i _).quasiMeasurePreserving
  · exact univ.aemeasurable_prod fun i _ =>
      (stronglyMeasurable_condExp.mono (invariants_le (U i))).aemeasurable
  · intro N
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun m : ℤ =>
      (hu i m).quasiMeasurePreserving.ae (hf i).bdd] with x hx
    refine mean_bound N (fun k => ∏ i, F i ((U i ^ (a i (k+1))) x)) (fun k => ?_)
    rw [norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i (a i (k+1)))).trans
      (by simp)
  · filter_upwards [ae_all_iff.mpr fun i => (hf i).projection (hu i)] with x hx
    choose w hw ep using hx
    simp_rw [hw,ep]
    exact phase_limit h w (fun i => F i x)

theorem good_sufficient (h : Fourier a) : GoodForEquidistribution a := by
  intro Y _ _ ν _ V hv _ f hf
  exact eigen_limit h hv hf

end Dynamics.JointRotation.Sequences
