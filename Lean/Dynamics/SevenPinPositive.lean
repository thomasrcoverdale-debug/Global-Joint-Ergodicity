import Dynamics.SevenPin

/-! # The anchor is unshifted on each law's support -/
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join.Pin
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1300000
variable {X J U Y : Type} [Fintype J] [MeasurableSpace U] [MeasurableSpace Y]
    {μ : Measure U} {κ : Kernel U Y} {u : Y → U}
    {χ f : J → Y → ℂ} {R : J → ℤ → Y ≃ᵐ Y}

theorem positive (D : Setting J U) (d : FibreTransport D μ κ u χ f R)
    {η : Measure Y} {time : X → J → ℤ} {q : ℕ → X → ℝ}
    (pos : Positive (fun n => mean (q n) (fun t => ‖∫ y, ∏ j,
      lineProjection κ u (χ j) (f j) (R j (time t j) y) ∂η‖)))
    (a : J) (ha : ∀ n t, q n t ≠ 0 → time t a = 0) :
    Positive (fun n => mean (q n) (fun t =>
      ‖∫ y, lineProjection κ u (χ a) (f a) y * ∏ j : Rest a,
        lineProjection κ u (χ j.val) (f j.val) (R j.val (time t j.val) y) ∂η‖)) := by
  obtain ⟨δ,hδ,fr⟩ := pos
  refine ⟨δ,hδ,fr.mono fun n hn => hn.trans_eq ?_⟩
  apply tsum_congr
  intro t
  by_cases h : q n t = 0
  · simp [h]
  apply congrArg (q n t * ·)
  apply congrArg (fun z : ℂ => ‖z‖)
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let F := fun j => lineProjection κ u (χ j) (f j) (R j (time t j) y)
  change (∏ j, F j) = _ * ∏ j : Rest a, F j.val
  rw [← mul_prod_erase univ F (mem_univ a),prod_coe_sort]
  simp only [F,ha n t h,d.zero]

end Dynamics.JointRotation.Join.Pin
