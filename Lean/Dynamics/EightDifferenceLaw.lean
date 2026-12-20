import Dynamics.AdvanceFlagship

/-! # Sampling the difference of two independent layouts -/
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Difference
open Offset
set_option maxHeartbeats 1400000
variable {ι : Type} {q : Times ι → ℝ}

def shear : PairTimes ι ≃ PairTimes ι where
  toFun p := (p.1 + p.2,p.2)
  invFun p := (p.1 - p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp

def delta (q : Times ι → ℝ) (m : Times ι) := ∑' b, q (m+b) * q b

theorem law (h : Law q) : Law (delta q) := by
  have hs := (shear.summable_iff (f := twice q)).mpr (double_prob h).2.summable
  refine ⟨fun m => tsum_nonneg fun b => mul_nonneg (h.1 _) (h.1 _),hs.prod.hasSum_iff.mpr ?_⟩
  rw [← hs.tsum_prod]
  exact (shear.tsum_eq (twice q)).trans (double_prob h).2.tsum_eq

theorem sample_delta (h : Law q) {K : Type} [TopologicalSpace K] [CompactSpace K]
    (π : Times ι → K) (g : C(K,ℝ)) :
    sample π (delta q) g = sample (fun p : PairTimes ι => π (p.1 - p.2)) (twice q) g := by
  let F := clip (fun p : PairTimes ι => π (p.1 - p.2)) (twice q) g
  have hs : Summable (fun p => F (shear p)) := shear.summable_iff.mpr (clip_sum _ (double_prob h) g)
  change _ = ∑' p, F p
  refine Eq.trans ?_ (hs.tsum_prod.symm.trans (shear.tsum_eq F))
  unfold sample
  refine tsum_congr fun a => ?_
  rw [delta,← tsum_mul_right]
  refine tsum_congr fun b => ?_
  simp only [F,clip,twice,shear,Equiv.coe_fn_mk,add_sub_cancel_right]

theorem expect_delta (h : Law q) {f : Times ι → ℂ} {C : ℝ} (hf : ∀ a, ‖f a‖ ≤ C) :
    expect (delta q) f = expect (twice q) (fun p => f (p.1-p.2)) := by
  let F (p : PairTimes ι) := (twice q p : ℂ) * f (p.1-p.2)
  have hb : Summable F := ((bounded_sum (q := twice q) (double_prob h)
    (f := fun p => f (p.1-p.2)) (fun _ => hf _)).1).of_norm
  have hs : Summable (fun p => F (shear p)) := shear.summable_iff.mpr hb
  change _ = ∑' p, F p
  refine Eq.trans ?_ (hs.tsum_prod.symm.trans (shear.tsum_eq F))
  unfold expect
  refine tsum_congr fun a => ?_
  rw [delta,Complex.ofReal_tsum,← tsum_mul_right]
  refine tsum_congr fun b => ?_
  simp only [F,clip,twice,shear,Equiv.coe_fn_mk,add_sub_cancel_right]

variable [Fintype ι]

theorem transform (h : Law q) (z : ι → Circle) :
    fourier (delta q) z = fourier q z * conj (fourier q z) := by
  change expect (delta q) (phase z) = _
  rw [expect_delta h (fun m => (phase_norm z m).le)]
  have id (p : PairTimes ι) : phase z (p.1-p.2) = phase z p.1 * conj (phase z p.2) := by
    simp only [phase,Pi.sub_apply,map_prod,map_zpow₀,← Circle.coe_inv_eq_conj,
      Circle.coe_inv,inv_zpow,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [zpow_sub₀ (Circle.coe_ne_zero _),div_eq_mul_inv]
  simp_rw [id]
  rw [product_expect (q := q) h (f := phase z) (g := fun m => conj (phase z m))
    (C := 1) (D := 1) (fun m => (phase_norm z m).le) (fun m => by simp [phase_norm])]
  change expect q (phase z) * _ = expect q (phase z) * conj (expect q (phase z))
  simp [expect, Complex.conj_tsum]

theorem cancels {ρ : ℕ → Times ι → ℝ} {E : Set (ι → Circle)}
    (hl : ∀ n, Law (ρ n)) (hc : CancelsOn E ρ) : CancelsOn E (fun n => delta (ρ n)) := by
  intro z hz hn
  simp_rw [fun n => transform (hl n) z]
  have lim := hc z hz hn
  simpa using lim.mul ((continuous_star.tendsto _).comp lim)

end Dynamics.JointRotation.Difference
