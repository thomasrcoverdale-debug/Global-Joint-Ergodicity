import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-! # A weak convergence test with Cesàro bounds

For a bounded sequence in a real Hilbert space, testing absolute-mean
decay against individual elements of the sequence is sufficient. This
will be used for translations with arbitrary moving factor weights. -/
noncomputable section
open Filter Topology Finset
open scoped Classical InnerProductSpace
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

/-- Absolute Cesàro convergence to zero in a denominator-free form. -/
def Decays (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (∑ j ∈ range N, |f j|) ≤ (N:ℝ) * ε

namespace Decays
variable {f g : ℕ → ℝ}

theorem of_limit (h : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ j ∈ range N, |f j|)
    atTop (𝓝 0)) : Decays f := by
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn hp
  exact (inv_mul_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp hn |>.le

theorem zero : Decays (fun _ => 0) := by
  intro ε hε
  filter_upwards with n
  simp [mul_nonneg (Nat.cast_nonneg n) hε.le]

theorem mono (h : Decays g) (le : ∀ n, |f n| ≤ |g n|) : Decays f := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact (sum_le_sum fun j _ => le j).trans hn

theorem add (hf : Decays f) (hg : Decays g) : Decays (fun n => f n + g n) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with n hn hm
  refine (sum_le_sum (s := range n) fun i _ => abs_add_le (f i) (g i)).trans ?_
  rw [sum_add_distrib]
  linarith

theorem mul (hf : Decays f) (c : ℝ) : Decays (fun n => c * f n) := by
  intro ε hε
  have hp : 0 < |c|+1 := by positivity
  filter_upwards [hf (ε/(|c|+1)) (by positivity)] with n hn
  simp only [abs_mul, ← mul_sum]
  calc
    _ ≤ (|c|+1) * ∑ j ∈ range n, |f j| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      have t := mul_le_mul_of_nonneg_left hn hp.le
      rwa [← mul_assoc, mul_comm (|c|+1) (n:ℝ), mul_assoc,
        mul_div_cancel₀ _ hp.ne'] at t

theorem sum {I : Type} (s : Finset I) (g : ℕ → I → ℝ) (h : ∀ i, Decays fun n => g n i) :
    Decays (fun n => ∑ i ∈ s, g n i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i).add ih

theorem approx (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℕ → ℝ,
    Decays g ∧ ∀ n, |f n| ≤ |g n| + δ) : Decays f := by
  intro ε hε
  obtain ⟨g,hg,le⟩ := h (ε/2) (by positivity)
  filter_upwards [hg (ε/2) (by positivity)] with n hn
  refine (sum_le_sum (s := range n) fun i _ => le i).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith

theorem const {c : ℝ} (h : Decays (fun _ => c)) : c = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  obtain ⟨n,hs,hn⟩ := ((h (|c|/2) (by positivity)).and (eventually_gt_atTop 0)).exists
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  exact (not_lt.mpr hs) (mul_lt_mul_of_pos_left (half_lt_self hp) (by positivity))

theorem from_rows {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u : ℕ → H) {C : ℝ} (bound : ∀ n, ‖u n‖ ≤ C)
    (rows : ∀ m, Decays (fun n => ⟪u n,u m⟫_ℝ)) (w : H) :
    Decays (fun n => ⟪u n,w⟫_ℝ) := by
  let V := Submodule.span ℝ (Set.range u)
  have span (v : H) (hv : v ∈ V) : Decays (fun n => ⟪u n,v⟫_ℝ) := by
    refine Submodule.span_induction (s := Set.range u)
      (p := fun y _ => Decays (fun n => ⟪u n,y⟫_ℝ)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i,rfl⟩
      exact rows i
    · simpa only [inner_zero_right] using zero
    · intro a b _ _ ha hb
      simp only [inner_add_right]
      exact ha.add hb
    · intro c a _ ha
      simp only [inner_smul_right]
      exact ha.mul c
  let W := V.topologicalClosure
  let z := W.orthogonalProjection w
  have mem (n) : u n ∈ W := V.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))
  have eq (n) : ⟪u n,w⟫_ℝ = ⟪u n,(z : H)⟫_ℝ :=
    (W.inner_orthogonalProjection_eq_of_mem_left ⟨u n,mem n⟩ w).symm
  simp_rw [eq]
  apply approx
  intro δ hδ
  have cp : 0 < C+1 := by linarith [(norm_nonneg _).trans (bound 0)]
  obtain ⟨v,hv,d⟩ := Metric.mem_closure_iff.mp
    (show (z : H) ∈ closure (V : Set H) from z.property) (δ/(C+1)) (by positivity)
  rw [dist_eq_norm] at d
  refine ⟨_,span v hv,fun n => ?_⟩
  have t : |⟪u n,(z : H)⟫_ℝ - ⟪u n,v⟫_ℝ| ≤ δ := by
    rw [← inner_sub_right,← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ((bound n).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _)).trans ((lt_div_iff₀' cp).mp d).le)
  exact (abs_sub_abs_le_abs_sub _ _).trans t |> fun h => by linarith
end Decays
end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
