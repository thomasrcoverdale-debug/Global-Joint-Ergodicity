import Dynamics.ThirdCore

/-!
# A quantitative obstruction from every cut of a minimal joining

A Laurent polynomial acts on one block of slots. The complementary
polynomial acts backwards on the other block. Both costs can be computed
from the source alone, because each block is a proper marginal.
-/
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open PowerTest Convergence Diagonal
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}

/-- The norm of the filtered tensor, computed from scalar correlations. -/
def filterCost (μ : Measure X) (T : Equiv.Perm X) (v : Tests ι X)
    (t : Finset (Slots ι)) (F : Finset ℤ) (w : ℤ → ℂ) (d : ℤ → ℤ) : ℝ :=
  Real.sqrt ‖∑ k ∈ F, ∑ a ∈ F, w a * (conj (w k) *
    ∏ j ∈ t, ∫ x, v j ((T ^ d a) x) * conj (v j ((T ^ d k) x)) ∂μ)‖

def complementWeight (w : ℤ → ℂ) (a : ℤ) : ℂ :=
  (if a = 0 then 1 else 0) - w a

variable [Fintype ι] [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
  {v : Tests ι X} {hb : ∀ j x, ‖v j x‖ ≤ 1} {u : Ultrafilter ℕ}
  {ρ : ℕ → Times ι → ℝ} {s t b : Finset (Slots ι)}
  {ν : Measure (Slots ι → Model U 1)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem GraphLimit.filtered_bound (hg : GraphLimit μ U ρ u (encode U hb) ν)
    (hc : Measurable (encode U hb)) (hs : Minimal μ U ρ u s) (ht : t ⊂ s)
    (i : ι) (b : Finset (Slots ι)) (F : Finset ℤ) (w : ℤ → ℂ) (d : ℤ → ℤ) :
    ‖∑ a ∈ F, w a * ∫ y, block U i t (d a) y * block U i b 0 y ∂ν‖ ≤
      filterCost μ (U i) v t F w d := by
  let W (a : ℤ) := element ν (block U i t (d a))
  let g := fun y => conj (block U i b 0 y)
  have bg : BM g := ⟨(block_cont i b 0).star.measurable,1,zero_le_one,fun y => by
    simp only [g,Complex.norm_conj]
    exact block_bd i b 0 y⟩
  have lg : ‖element ν g‖ ≤ 1 := by
    have le : ‖element ν g‖ ^ 2 ≤ 1 := by
      rw [square_norm (element_ae bg)]
      refine (integral_mono_of_nonneg (ae_of_all ν fun _ => sq_nonneg _)
        (integrable_const (1 : ℝ)) (ae_of_all ν fun y => ?_)).trans_eq (by simp)
      simp only [g,Complex.norm_conj]
      exact pow_le_one₀ (norm_nonneg _) (block_bd i b 0 y)
    nlinarith
  have link (a : ℤ) : (∫ y, block U i t (d a) y * block U i b 0 y ∂ν) =
      ⟪element ν g,W a⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [element_ae (μ := ν) bg,element_ae (μ := ν) (block_bm i t (d a))]
      with y hy hz
    simp only [W,RCLike.inner_apply,hy,hz,g,starRingEnd_self_apply]
  let P := ∑ a ∈ F, w a • W a
  have cost : filterCost μ (U i) v t F w d = ‖P‖ := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) P
    have e : ⟪P,P⟫_ℂ = ∑ k ∈ F, ∑ a ∈ F, w a * (conj (w k) *
        ∏ j ∈ t, ∫ x, v j ((U i ^ d a) x) * conj (v j ((U i ^ d k) x)) ∂μ) := by
      simp only [P,sum_inner,inner_sum,inner_smul_right,inner_smul_left,W,gram hg hc hs ht,mul_sum]
      exact sum_comm
    rw [filterCost,← e,hh,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [cost,show (∑ a ∈ F, w a * ∫ y, block U i t (d a) y * block U i b 0 y ∂ν) =
    ⟪element ν g,P⟫_ℂ by simp only [P,inner_sum,inner_smul_right,link]]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) lg)

/-- A signal of size δ forces a lower bound δ on every two-sided filter
cost, simultaneously for all partitions into two proper disjoint blocks. -/
theorem Minimal.cut_bound (hs : Minimal μ U ρ u s) (hl : ∀ r, Law (ρ r))
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hv : ∀ j, Measurable (v j)) (bv : ∀ j x, ‖v j x‖ ≤ 1)
    (ht : t ⊂ s) (hB : b ⊂ s) (disj : Disjoint t b) (union : t ∪ b = s)
    (i : ι) (F : Finset ℤ) (hF : 0 ∈ F) (w : ℤ → ℂ) :
    ‖moment μ U ρ u s v‖ ≤
      filterCost μ (U i) v t F w id +
      filterCost μ (U i) v b F (complementWeight w) Neg.neg := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := enc_meas hu (fun l => ⟨hv l,1,zero_le_one,bv l⟩) bv
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  let r (a : ℤ) := ∫ y, block U i t a y * block U i b 0 y ∂ν
  have split : moment μ U ρ u s v =
      (∑ a ∈ F, w a * r a) + ∑ a ∈ F, complementWeight w a * r a := by
    have law := hg.tensors s (readAt U i 0) (read_cont i 0)
    simp only [read_encode,zpow_zero,Equiv.Perm.one_apply] at law
    rw [← law,← sum_add_distrib]
    simp only [← add_mul,complementWeight,add_sub_cancel,ite_mul,one_mul,zero_mul,
      sum_ite_eq',if_pos hF]
    simp only [r,block,← union,prod_union disj]
  have L := hg.filtered_bound hc hs ht i b F w id
  have R := hg.filtered_bound hc hs hB i t F (complementWeight w) Neg.neg
  simp only [hg.compare_blocks hu co i _ b t,neg_neg] at R
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add L R)

end Dynamics.JointRotation.Join
