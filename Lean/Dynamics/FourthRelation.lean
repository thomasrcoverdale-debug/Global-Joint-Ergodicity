import Dynamics.FourthPhase

/-! Coding of functions up to almost-everywhere equality. The least
index at each precision is canonical. Both the coding relation and
the constant-product test are measurable for varying state kernels. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {I Q K : Type} [Fintype I] [MeasurableSpace Q] [MeasurableSpace K]
  {m : Measure K} {F : ℕ → K → ℂ} {f g : K → ℂ} {a b : ℕ → ℕ}
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

def FirstCode (m : Measure K) (F : ℕ → K → ℂ) (f : K → ℂ) (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (∫ x, ‖f x - F (a n) x‖ ∂m) < (1/2:ℝ)^n ∧
    ∀ r : ℕ, r < a n → (1/2:ℝ)^n ≤ (∫ x, ‖f x - F r x‖ ∂m)

theorem FirstCode.congr (h : FirstCode m F f a) (e : f =ᵐ[m] g) : FirstCode m F g a := by
  have eq r : (∫ x, ‖g x - F r x‖ ∂m) = ∫ x, ‖f x - F r x‖ ∂m := by
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]
  intro n
  simp only [eq]
  exact h n

theorem FirstCode.unique (h : FirstCode m F f a) (k : FirstCode m F g b)
    (e : f =ᵐ[m] g) : a = b := by
  have p := h.congr e
  funext n
  apply le_antisymm
  · exact le_of_not_gt fun lt => not_lt.mpr ((p n).2 _ lt) (k n).1
  · exact le_of_not_gt fun lt => not_lt.mpr ((k n).2 _ lt) (p n).1

theorem firstCode_exists (dense : ∀ ε : ℝ, 0 < ε → ∃ n,
    (∫ x, ‖f x - F n x‖ ∂m) < ε) : ∃ a, FirstCode m F f a := by
  have s (n : ℕ) := dense ((1/2:ℝ)^n) (by positivity)
  exact ⟨fun n => Nat.find (s n),fun n => ⟨Nat.find_spec (s n),
    fun _ lt => le_of_not_gt (Nat.find_min (s n) lt)⟩⟩

theorem firstCode_meas (κ : Kernel Q K) [IsMarkovKernel κ] (hF : ∀ n, BM (F n))
    {v : Q → K → ℂ} {c : Q → ℕ → ℕ} (hv : Measurable (Function.uncurry v)) (hc : Measurable c) :
    MeasurableSet {q | FirstCode (κ q) F (v q) (c q)} := by
  have D (r) : Measurable (fun q => ∫ x, ‖v q x - F r x‖ ∂κ q) := by
    exact ((hv.sub ((hF r).1.comp measurable_snd)).norm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ)).measurable
  have hn (n) : Measurable (fun q => c q n) := (measurable_pi_apply n).comp hc
  have A (n : ℕ) : MeasurableSet {q | (∫ x, ‖v q x - F (c q n) x‖ ∂κ q) < (1/2:ℝ)^n} := by
    have eq : {q | (∫ x, ‖v q x - F (c q n) x‖ ∂κ q) < (1/2:ℝ)^n} =
        ⋃ r : ℕ, {q | c q n = r} ∩ {q | (∫ x, ‖v q x - F r x‖ ∂κ q) < (1/2:ℝ)^n} := by
      ext q
      simp
    rw [eq]
    exact MeasurableSet.iUnion fun r => ((hn n) (measurableSet_singleton r)).inter
      (measurableSet_lt (D r) measurable_const)
  unfold FirstCode
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro n
  refine (A n).inter ?_
  change MeasurableSet {q | ∀ r, r < c q n → (1/2:ℝ)^n ≤ ∫ x, ‖v q x - F r x‖ ∂κ q}
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun r => ?_
  simp only [imp_iff_not_or,not_lt]
  exact (measurableSet_le (hn n) measurable_const).union (measurableSet_le measurable_const (D r))

theorem exactProduct_meas (ξ : Kernel Q (I → K)) [IsMarkovKernel ξ]
    {v : Q → I → K → ℂ} (hv : ∀ i, Measurable (fun z : Q × K => v z.1 i z.2))
    (uv : ∀ q i x, ‖v q i x‖ = 1) :
    MeasurableSet {q | ExactProduct (ξ q) (v q)} := by
  let H (q : Q) (y : I → K) := ∏ i, v q i (y i)
  let A q := ∫ y, H q y ∂ξ q
  have hH : Measurable (Function.uncurry H) := univ.measurable_prod fun i _ =>
    (hv i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hA : Measurable A :=
    (hH.stronglyMeasurable.integral_kernel_prod_right' (κ := ξ)).measurable
  have rel : {q | ExactProduct (ξ q) (v q)} =
      {q | (∫ y, ‖H q y - A q‖ ∂ξ q) = 0} := by
    ext q
    have hm : Measurable (H q) := hH.comp (measurable_const.prodMk measurable_id)
    have hu (y) : ‖H q y‖ = 1 := by simp [H,norm_prod,uv]
    have h : BM (H q) := ⟨hm,1,zero_le_one,fun y => (hu y).le⟩
    have hi : Integrable (fun y => ‖H q y - A q‖) (ξ q) := (h.int.sub (integrable_const _)).norm
    change ExactProduct _ _ ↔ (∫ y, ‖H q y - A q‖ ∂ξ q) = 0
    rw [integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi]
    constructor
    · rintro ⟨_,_,c,_,eq⟩
      have e : H q =ᵐ[ξ q] fun _ => c := eq
      have a : A q = c := (integral_congr_ae e).trans (by simp)
      filter_upwards [e] with y hy
      simp [hy,a]
    · intro hzero
      have ae : H q =ᵐ[ξ q] fun _ => A q := by
        filter_upwards [hzero] with y hy
        exact sub_eq_zero.mp (norm_eq_zero.mp hy)
      obtain ⟨y,hy⟩ := ae.exists
      exact ⟨fun i => (hv i).comp (measurable_const.prodMk measurable_id),uv q,A q,
        by rw [← show H q y = A q from hy,hu],ae⟩
  rw [rel]
  exact measurableSet_eq_fun
    (((hH.sub (hA.comp measurable_fst)).norm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := ξ)).measurable) measurable_const

end Dynamics.JointRotation.Join
