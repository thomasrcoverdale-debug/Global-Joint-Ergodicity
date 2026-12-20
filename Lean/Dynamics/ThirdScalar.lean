import Dynamics.NextMean
import Dynamics.ThirdWeakSpan
import Dynamics.JoinLaw

/-! A power comparison for a minimal nonproduct marginal. Only autocorrelations
with fixed translates of the listed coordinates have to be tested. -/
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Convergence
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 700000

variable {ι X : Type} {U : ι → Equiv.Perm X}

/-- Scalar convergence in a single cyclic subspace. -/
def Scales [MeasurableSpace X] (μ : Measure X) (T : Equiv.Perm X) (f : X → ℂ)
    (n : ℕ → ℤ) (c : ℂ) : Prop :=
  ∀ k : ℤ, Tendsto (fun r => ∫ x, f ((T ^ n r) x) * conj (f ((T ^ k) x)) ∂μ)
    atTop (𝓝 (c * ∫ x, f x * conj (f ((T ^ k) x)) ∂μ))

namespace PowerTest

def readAt (U : ι → Equiv.Perm X) (i : ι) (a : ℤ) (j : Slots ι) (z : Model U 1) : ℂ :=
  sensor j (shift (generator U i ^ a) z)

theorem read_cont (i : ι) (a : ℤ) (j : Slots ι) : Continuous (readAt U i a j) :=
  (sensor_cont _).comp (shift_cont _)

theorem read_encode {v : Tests ι X} (hb : ∀ j x, ‖v j x‖ ≤ 1)
    (i : ι) (a : ℤ) (j : Slots ι) (x : X) :
    readAt U i a j (encode U hb x) = v j ((U i ^ a) x) := by
  rw [readAt,← enc_shift,enc_sensor,Subgroup.coe_zpow]
  rfl

def block (U : ι → Equiv.Perm X) (i : ι) (t : Finset (Slots ι)) (a : ℤ)
    (y : Slots ι → Model U 1) : ℂ := ∏ j ∈ t, readAt U i a j (y j)

theorem block_cont (i : ι) (t : Finset (Slots ι)) (a : ℤ) : Continuous (block U i t a) :=
  continuous_finset_prod _ fun j _ => (read_cont i a j).comp (continuous_apply j)

theorem block_bd (i : ι) (t : Finset (Slots ι)) (a : ℤ) (y : Slots ι → Model U 1) :
    ‖block U i t a y‖ ≤ 1 := by
  rw [block,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    (shift (generator U i ^ a) (y j) j 1).property

theorem block_shift (i : ι) (t : Finset (Slots ι)) (a b : ℤ) (y : Slots ι → Model U 1) :
    block U i t a (fun j => shift (generator U i ^ b) (y j)) = block U i t (a+b) y := by
  simp only [block, readAt, zpow_add,shift_mul]

variable [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {v : Tests ι X} {hb : ∀ j x, ‖v j x‖ ≤ 1} {u : Ultrafilter ℕ}
  {ρ : ℕ → Times ι → ℝ} {s t : Finset (Slots ι)}
  {ν : Measure (Slots ι → Model U 1)} [IsProbabilityMeasure ν]

omit [MeasurableSpace X] in
theorem block_bm (i : ι) (t : Finset (Slots ι)) (a : ℤ) : BM (block U i t a) :=
  ⟨(block_cont i t a).measurable,1,zero_le_one,block_bd i t a⟩

omit [MeasurableSpace X] in
theorem block_norm (i : ι) (t : Finset (Slots ι)) (a : ℤ) :
    ‖element ν (block U i t a)‖ ≤ 1 := by
  have le : ‖element ν (block U i t a)‖ ^ 2 ≤ 1 := by
    rw [square_norm (element_ae (block_bm i t a))]
    refine (integral_mono_of_nonneg (ae_of_all ν fun _ => sq_nonneg _)
      (integrable_const (1 : ℝ)) (ae_of_all ν fun y => ?_)).trans_eq (by simp)
    exact pow_le_one₀ (norm_nonneg _) (block_bd i t a y)
  nlinarith

omit [IsProbabilityMeasure μ] in
theorem gram (hg : GraphLimit μ U ρ u (encode U hb) ν)
    (hc : Measurable (encode U hb)) (hs : Minimal μ U ρ u s) (ht : t ⊂ s)
    (i : ι) (k a : ℤ) :
    ⟪element ν (block U i t k),element ν (block U i t a)⟫_ℂ =
      ∏ j ∈ t, ∫ x, v j ((U i ^ a) x) * conj (v j ((U i ^ k) x)) ∂μ := by
  let F := fun j z => readAt U i a j z * conj (readAt U i k j z)
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have eq := hg.product hc hs.1 (hs.2.2.1 t ht) F
    (fun j => (read_cont i a j).mul (read_cont i k j).star)
  simp only [F,read_encode] at eq
  rw [L2.inner_def,← eq]
  apply integral_congr_ae
  filter_upwards [element_ae (μ := ν) (block_bm i t k),element_ae (μ := ν) (block_bm i t a)]
    with y hy hz
  simp only [RCLike.inner_apply,hy,hz,block,map_prod,prod_mul_distrib]

omit [IsProbabilityMeasure μ] in
theorem weak_block (hg : GraphLimit μ U ρ u (encode U hb) ν)
    (hc : Measurable (encode U hb)) (hs : Minimal μ U ρ u s) (ht : t ⊂ s)
    {i : ι} {n : ℕ → ℤ} {c : Slots ι → ℂ}
    (scale : ∀ j ∈ t, Scales μ (U i) (v j) n (c j)) (b : Finset (Slots ι)) :
    Tendsto (fun r => ∫ y, block U i t (n r) y * block U i b 0 y ∂ν)
      atTop (𝓝 ((∏ j ∈ t, c j) * ∫ y, block U i t 0 y * block U i b 0 y ∂ν)) := by
  let W (a : ℤ) := element ν (block U i t a)
  let g := fun y => conj (block U i b 0 y)
  have bg : BM g := ⟨(block_cont i b 0).star.measurable,1,zero_le_one,fun y => by
    simp only [g,Complex.norm_conj]
    exact block_bd i b 0 y⟩
  have link (a : ℤ) : (∫ y, block U i t a y * block U i b 0 y ∂ν) =
      ⟪element ν g,W a⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [element_ae (μ := ν) bg,element_ae (μ := ν) (block_bm i t a)] with y hy hz
    simp only [W,RCLike.inner_apply,hy,hz,g,starRingEnd_self_apply]
  simp only [link]
  refine weak_of_gram (W := W) (C := 1) (fun j => block_norm i t (n j)) ?_ _
  intro k
  simp only [W,gram hg hc hs ht,zpow_zero,Equiv.Perm.one_apply]
  simpa only [prod_mul_distrib] using tendsto_finset_prod t (fun j hj => scale j hj k)

end PowerTest
end Dynamics.JointRotation.Join
