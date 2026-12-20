import Dynamics.AdvanceLabelsTarget
import Dynamics.JJoinReturn

/-! # Filling the self-return difference set from a rotation and a null error

A spectral lower bound with a Cesàro-null exceptional term suffices, even
if it fails on a dense exceptional set. The two simultaneous return times
are in the chosen arithmetic progression and their difference is exact.
-/
noncomputable section
open Filter Topology Finset
namespace Dynamics.Joint.Strip.Labels

variable {K : Type} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K]

/-- A single lower estimate that is uniform over a rotation neighbourhood
implies the precise self-return differences needed in `geometry_of_target`. -/
theorem difference_of_bound (P : ℤ → Prop) (z : K) {V : Set K}
    (op : IsOpen V) (hv : 0 ∈ V) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c)
    (err : ℤ → ℝ) (pos : ∀ n, 0 ≤ err n)
    (decay : ∀ t : ℤ, Tendsto (Cesaro (fun n => err (t+n))) atTop (𝓝 0))
    (low : ∀ n : ℤ, (q:ℤ) ∣ n → n • z ∈ V → ¬ P n → c ≤ err n)
    (t : ℤ) (qt : (q:ℤ) ∣ t) (ht : t • z ∈ V) :
    ∃ a b, P a ∧ P b ∧ t + b = a := by
  let W := V ∩ {k | t • z + k ∈ V}
  have hw : W ∈ 𝓝 0 := inter_mem (op.mem_nhds hv)
    ((op.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using ht))
  let u := fun n : ℕ => err (0+n) + err (t+n)
  have hd : Tendsto (Cesaro u) atTop (𝓝 0) := by
    have h := (decay 0).add (decay t)
    rw [add_zero] at h
    refine h.congr fun N => ?_
    simp only [Cesaro,u,sum_add_distrib,add_div]
  by_contra hn
  refine no_returns z hw hq hc (fun n => add_nonneg (pos _) (pos _)) ?_ hd
  intro n qn h
  have qn' : (q:ℤ) ∣ (n:ℤ) := by exact_mod_cast qn
  change c ≤ err (0+n) + err (t+n)
  rw [zero_add]
  by_cases hP : P n
  · have hP' : ¬ P (t+n) := fun h' => hn ⟨t+n,n,h',hP,rfl⟩
    exact le_add_of_nonneg_of_le (pos _) (low _ (dvd_add qt qn')
      (by rw [add_zsmul,natCast_zsmul]; exact h.2) hP')
  exact le_add_of_le_of_nonneg (low _ qn' (by rw [natCast_zsmul]; exact h.1) hP) (pos _)

end Dynamics.Joint.Strip.Labels
