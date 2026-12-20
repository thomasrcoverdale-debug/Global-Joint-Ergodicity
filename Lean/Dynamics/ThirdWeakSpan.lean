import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-! Weak convergence detected by the Gram coefficients of one family. -/
open Filter Topology
open scoped InnerProductSpace
namespace Dynamics.JointRotation.Join

/-- A uniform bound lets us pass from the generating vectors to the closed
span. The orthogonal complement contributes zero on both sides. -/
theorem weak_of_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : ℤ → H} {n : ℕ → ℤ} {c : ℂ} {C : ℝ}
    (bd : ∀ j, ‖W (n j)‖ ≤ C)
    (row : ∀ k : ℤ, Tendsto (fun j => ⟪W k,W (n j)⟫_ℂ) atTop (𝓝 (c * ⟪W k,W 0⟫_ℂ)))
    (v : H) : Tendsto (fun j => ⟪v,W (n j)⟫_ℂ) atTop (𝓝 (c * ⟪v,W 0⟫_ℂ)) := by
  let V := Submodule.span ℂ (Set.range W)
  let d (j : ℕ) := W (n j) - c • W 0
  have span (x : H) (hx : x ∈ V) : Tendsto (fun j => ⟪x,d j⟫_ℂ) atTop (𝓝 0) := by
    refine Submodule.span_induction (s := Set.range W)
      (p := fun y _ => Tendsto (fun j => ⟪y,d j⟫_ℂ) atTop (𝓝 0)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k,rfl⟩
      simpa only [d,inner_sub_right,inner_smul_right,sub_self] using
        (row k).sub_const (c * ⟪W k,W 0⟫_ℂ)
    · simp only [inner_zero_left]
      exact tendsto_const_nhds
    · intro x y _ _ hx hy
      simpa only [inner_add_left,add_zero] using hx.add hy
    · intro a x _ hx
      simpa only [inner_smul_left,mul_zero] using hx.const_mul (star a)
  let S := V.topologicalClosure
  let z := S.orthogonalProjection v
  have mem (k : ℤ) : W k ∈ S := V.le_topologicalClosure (Submodule.subset_span
    (Set.mem_range_self k))
  have eq (j) : ⟪v,d j⟫_ℂ = ⟪(z : H),d j⟫_ℂ :=
    (S.inner_orthogonalProjection_eq_of_mem_right
      ⟨d j,S.sub_mem (mem _) (S.smul_mem c (mem 0))⟩ v).symm
  let M := C + ‖c • W 0‖ + 1
  have hp : 0 < M := by unfold M; linarith [(norm_nonneg _).trans (bd 0),norm_nonneg (c • W 0)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x,hx,dx⟩ := Metric.mem_closure_iff.mp
    (show (z : H) ∈ closure (V : Set H) from z.property) (ε/2/M) (by positivity)
  rw [dist_eq_norm] at dx
  filter_upwards [Metric.tendsto_nhds.mp (span x hx) (ε/2) (half_pos hε)] with j hj
  have bm : ‖d j‖ ≤ M := (norm_sub_le _ _).trans
    ((add_le_add_right (bd j) _).trans (le_add_of_nonneg_right zero_le_one))
  rw [dist_zero_right] at hj
  rw [dist_eq_norm,← inner_smul_right,← inner_sub_right,eq]
  calc
    _ ≤ ‖⟪(z : H),d j⟫_ℂ - ⟪x,d j⟫_ℂ‖ + ‖⟪x,d j⟫_ℂ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (⟪(z : H),d j⟫_ℂ - ⟪x,d j⟫_ℂ) ⟪x,d j⟫_ℂ
    _ < ε/2 + ε/2 := by
      rw [← inner_sub_left]
      exact add_lt_add ((norm_inner_le_norm _ _).trans_lt
        ((mul_le_mul_of_nonneg_left bm (norm_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp dx))) hj
    _ = ε := add_halves ε

end Dynamics.JointRotation.Join
