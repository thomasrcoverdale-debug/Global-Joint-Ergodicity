import Dynamics.ThirdScalar

/-! Compare a coordinate against the complementary block in the same law. -/
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open PowerTest
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}

theorem Scales.reverse {T : Equiv.Perm X} {f : X → ℂ} {n : ℕ → ℤ} {c : ℂ}
    (h : Scales μ T f n c) (ht : Pres μ T) :
    Scales μ T f (fun r => -(n r)) (conj c) := by
  intro k
  have eq (a : ℤ) : (∫ x, f ((T ^ (-a)) x) * conj (f ((T ^ k) x)) ∂μ) =
      conj (∫ x, f ((T ^ a) x) * conj (f ((T ^ (-k)) x)) ∂μ) := by
    rw [← pres_integral_complex μ ht (a-k),← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← zpow_add,← zpow_add,
        show -a + (a-k) = -k by omega,show k + (a-k) = a by omega,
        map_mul,starRingEnd_self_apply,mul_comm]
  have eq₀ := eq 0
  simp only [neg_zero,zpow_zero,Equiv.Perm.one_apply] at eq₀
  simp only [eq,eq₀,← map_mul]
  exact (Complex.continuous_conj.tendsto _).comp (h (-k))

variable [Fintype ι] [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
  {v : Tests ι X} {hb : ∀ j x, ‖v j x‖ ≤ 1} {u : Ultrafilter ℕ}
  {ρ : ℕ → Times ι → ℝ} {s t : Finset (Slots ι)}
  {ν : Measure (Slots ι → Model U 1)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem GraphLimit.compare_blocks (hg : GraphLimit μ U ρ u (encode U hb) ν)
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) (a : ℤ) (b t : Finset (Slots ι)) :
    (∫ y, block U i b a y * block U i t 0 y ∂ν) =
      ∫ y, block U i t (-a) y * block U i b 0 y ∂ν := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  have eq (x : X) : encode U hb ((U i ^ (-a)) x) =
      shift (generator U i ^ (-a)) (encode U hb x) := by
    rw [← enc_shift,Subgroup.coe_zpow]
    rfl
  have inv := hg.invariant hu co i (-a) _ (shift_cont _) eq
  let F := fun y => block U i b a y * block U i t 0 y
  have hF : Continuous F := (block_cont i b a).mul (block_cont i t 0)
  have h := integral_map (μ := ν) inv.measurable.aemeasurable hF.aestronglyMeasurable
  rw [inv.map_eq] at h
  refine h.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp only [F,block_shift,add_neg_cancel,zero_add,mul_comm]

/-- A nonzero signal forces the scalar of each singleton to equal the
product of the conjugate scalars of every other retained coordinate. -/
theorem Minimal.balance (hs : Minimal μ U ρ u s) (hl : ∀ r, Law (ρ r))
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hv : ∀ j, Measurable (v j)) (bv : ∀ j x, ‖v j x‖ ≤ 1)
    (nz : moment μ U ρ u s v ≠ 0)
    {i : ι} {n : ℕ → ℤ} {c : Slots ι → ℂ}
    (lim : ∀ l ∈ s, Scales μ (U i) (v l) n (c l)) {j : Slots ι} (hj : j ∈ s) :
    c j = ∏ l ∈ s.erase j, conj (c l) := by
  letI : CompactSpace (Metric.closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall _ _)
  have hc := enc_meas hu (fun l => ⟨hv l,1,zero_le_one,bv l⟩) bv
  obtain ⟨ν,hν,hg⟩ := graph_limit hl hu hc u
  have h₁ : ({j} : Finset (Slots ι)) ⊂ s := by
    refine ⟨singleton_subset_iff.mpr hj,fun e => ?_⟩
    have a := card_le_card e
    rw [card_singleton] at a
    have b := hs.2.1
    omega
  have l := weak_block hg hc hs h₁ (c := c) (i := i) (n := n)
    (fun l h => lim l (h₁.1 h)) (s.erase j)
  have r := weak_block hg hc hs (erase_ssubset hj) (c := fun l => conj (c l))
    (i := i) (n := fun r => -(n r)) (fun k hk =>
      (lim k (mem_of_mem_erase hk)).reverse (hu i)) {j}
  simp only [hg.compare_blocks hu co i _ {j} (s.erase j),neg_zero,prod_singleton] at l
  have eq := tendsto_nhds_unique l r
  refine mul_right_cancel₀ ?_ eq
  have law := hg.tensors s (readAt U i 0) (read_cont i 0)
  simp only [read_encode,zpow_zero,Equiv.Perm.one_apply] at law
  rw [← law] at nz
  refine ne_of_eq_of_ne ?_ nz
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [block]
  rw [prod_singleton,mul_comm]
  exact mul_prod_erase _ (fun l => readAt U i 0 l (y l)) hj

theorem Minimal.exclude_intermediate (hs : Minimal μ U ρ u s) (hl : ∀ r, Law (ρ r))
    (hu : ∀ i, Pres μ (U i)) (co : ∀ i j, Commute (U i) (U j))
    (hv : ∀ j, Measurable (v j)) (bv : ∀ j x, ‖v j x‖ ≤ 1)
    (nz : moment μ U ρ u s v ≠ 0)
    {i : ι} {n : ℕ → ℤ} {c : ℂ}
    (lim : ∀ l ∈ s, Scales μ (U i) (v l) n c) (low : 0 < ‖c‖) (high : ‖c‖ < 1) : False := by
  have card := hs.2.1
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
  have eq := congrArg norm (hs.balance hl hu co hv bv nz (c := fun _ => c) lim hj)
  rw [prod_const,norm_pow,Complex.norm_conj,card_erase_of_mem hj] at eq
  exact (pow_lt_self_of_lt_one₀ low high (show 1 < s.card - 1 by omega)).ne eq.symm

end Dynamics.JointRotation.Join
