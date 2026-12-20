import Dynamics.JSpecBase
import Mathlib.Data.Int.Interval
open Filter Topology
open scoped BigOperators
noncomputable section
namespace Dynamics.JointRotation

/-- Count all ordered pairs with prescribed difference, including
the empty-set case with Lean's convention for division by zero. -/
theorem count_pairs (s : Finset ZZ) (m : ZZ) (k : ZZ → ℂ) :
    ((s.card:ℂ)⁻¹) * (∑ a ∈ s, ∑ b ∈ s, if m = a-b then k (a-b) else 0) =
      overlap s m * k m := by
  unfold overlap
  rw [mul_assoc, Finset.sum_comm]
  congr 1
  calc
    _ = ∑ b ∈ s, if b + m ∈ s then k m else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [eq_sub_iff_add_eq, Finset.sum_ite_eq, add_sub_cancel_right]
      rw [add_comm m b]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private def specSide (n : ℕ) := Finset.Ico (0 : ℤ) (↑(n+1 : ℕ))

private theorem side_overlap_count (n : ℕ) (a : ℤ) :
    ((specSide n).filter (fun x => x+a ∈ specSide n)).card =
      n+1-a.natAbs := by
  have heq : (specSide n).filter (fun x => x+a ∈ specSide n) =
      Finset.Ico (max 0 (-a)) (min (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-a)) := by
    ext x
    simp only [specSide, Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
    omega
  rw [heq, Int.card_Ico]
  omega

private theorem side_overlap_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (↑(n+1-k : ℕ) : ℂ) / (↑(n+1 : ℕ) : ℂ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => n+1-k) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+k)] with n hn
    omega
  refine ((tendsto_natCast_div_add_atTop (k : ℂ)).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  dsimp only [Function.comp_apply]
  rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : k ≤ n + 1)]

/-- Taking the squares [0,n] × [0,n] gives relative overlap tending
to one for every fixed translation in ℤ². -/
theorem squares : ∃ s : ℕ → Finset ZZ, (∀ n, (s n).Nonempty) ∧
    (∀ m, Tendsto (fun n => overlap (s n) m) atTop (𝓝 1)) := by
  refine ⟨fun n => (specSide n) ×ˢ (specSide n), ?_, ?_⟩
  · intro n
    exact ⟨(0,0), by simp [specSide]⟩
  intro m
  have ht := (side_overlap_limit m.1.natAbs).mul (side_overlap_limit m.2.natAbs)
  rw [one_mul] at ht
  apply ht.congr
  intro n
  have heq : ((specSide n) ×ˢ (specSide n)).filter
      (fun x : ZZ => x + m ∈ (specSide n) ×ˢ (specSide n)) =
      ((specSide n).filter (fun a => a + m.1 ∈ specSide n)) ×ˢ
      ((specSide n).filter (fun b => b + m.2 ∈ specSide n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_add, Prod.snd_add]
    exact and_and_and_comm
  have hcard : (specSide n).card = n + 1 := by simp [specSide]
  simp only [overlap, heq, Finset.card_product, side_overlap_count, hcard, Nat.cast_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

end Dynamics.JointRotation
