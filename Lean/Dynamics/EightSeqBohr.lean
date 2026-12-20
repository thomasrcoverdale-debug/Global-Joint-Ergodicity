import Dynamics.JKernel
import Dynamics.JRotationEigen

/-! # Returns of functions in the closed span of bounded eigenfunctions
Near zero is expressed using chord distance on the multiplicative circle. -/
open Filter MeasureTheory Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Recurrence
set_option maxHeartbeats 1200000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {V : Equiv.Perm X} {g : X → ℂ}

/-- Neighborhoods of zero in the Bohr topology on the lattice. -/
def bohr (ι : Type) [Fintype ι] : Filter (Times ι) where
  sets := {S | ∃ (F : Finset (ι → Circle)) (δ : ℝ), 0 < δ ∧
    ∀ m, (∀ θ ∈ F, ‖phase θ m - 1‖ < δ) → m ∈ S}
  univ_sets := ⟨∅,1,zero_lt_one,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨F,δ,h,H⟩ sub
    exact ⟨F,δ,h,fun m hm => sub (H m hm)⟩
  inter_sets := by
    rintro _ _ ⟨F,δ,h,H⟩ ⟨G,ε,k,K⟩
    exact ⟨F ∪ G,min δ ε,lt_min h k,fun m hm =>
      ⟨H m (fun θ hθ => (lt_min_iff.mp (hm θ (mem_union_left _ hθ))).1),
        K m (fun θ hθ => (lt_min_iff.mp (hm θ (mem_union_right _ hθ))).2)⟩⟩

theorem coordinate (i : ι) (z : Circle) :
    Tendsto (fun m : Times ι => (z : ℂ) ^ m i) (bohr ι) (𝓝 1) := by
  let θ : ι → Circle := fun j => if j = i then z else 1
  have eq (m : Times ι) : phase θ m = (z : ℂ) ^ m i := by
    unfold phase
    rw [prod_eq_single i]
    · simp [θ]
    · intro j _ hji
      simp [θ,hji]
    · simp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨{θ},ε,he,fun m hm => ?_⟩
  simpa only [dist_eq_norm,eq] using hm θ (mem_singleton_self _)

def displacement (μ : Measure X) (V : Equiv.Perm X) (g : X → ℂ) (n : ℤ) :=
  ∫ x, ‖g ((V ^ n) x) - g x‖ ∂μ

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem displacement_nonneg (n : ℤ) : 0 ≤ displacement μ V g n :=
  integral_nonneg fun _ => norm_nonneg _

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem moved (hv : Pres μ V) (hg : BM g) (n : ℤ) : BM (fun x => g ((V ^ n) x)) := by
  obtain ⟨hm,C,hc,hb⟩ := hg
  exact ⟨hm.comp (hv n).measurable,C,hc,fun x => hb _⟩

omit [Fintype ι] in
theorem displacement_int (hv : Pres μ V) (hg : BM g) (n : ℤ) :
    Integrable (fun x => ‖g ((V ^ n) x) - g x‖) μ := ((moved hv hg n).sub hg).int.norm

theorem poly_return (i : ι) (hv : Pres μ V) (hg : Poly μ V g) :
    Tendsto (fun m : Times ι => displacement μ V g (m i)) (bohr ι) (𝓝 0) := by
  induction hg with
  | @atom g h =>
    obtain ⟨z,hz⟩ := h.2
    have lim := ((coordinate i z).sub_const 1).norm.mul_const (∫ x, ‖g x‖ ∂μ)
    rw [sub_self,norm_zero,zero_mul] at lim
    refine lim.congr (fun m => ?_)
    unfold displacement
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz (m i)] with x hx
    rw [hx,← norm_mul,sub_mul,one_mul]
  | @add g k hg hk ih ik =>
    have lim := ih.add ik
    rw [add_zero] at lim
    refine squeeze_zero (fun m => displacement_nonneg _) (fun m => ?_) lim
    unfold displacement
    rw [← integral_add (displacement_int hv hg.bm _) (displacement_int hv hk.bm _)]
    refine integral_mono (displacement_int hv (hg.bm.add hk.bm) _)
      ((displacement_int hv hg.bm _).add (displacement_int hv hk.bm _)) ?_
    intro x
    simp only [Pi.add_apply,add_sub_add_comm]
    exact norm_add_le _ _

theorem approx_return (i : ι) (hv : Pres μ V) (hg : Approx μ V g) :
    Tendsto (fun m : Times ι => displacement μ V g (m i)) (bohr ι) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk,err⟩ := hg.2 (ε/3) (by positivity)
  filter_upwards [(poly_return i hv hk).eventually (gt_mem_nhds (by positivity : 0 < ε/3))]
    with m hm
  let d := fun x => ‖g x - k x‖
  have hi : Integrable d μ := (hg.1.sub hk.bm).int.norm
  have hj : Integrable (fun x => d ((V ^ m i) x)) μ :=
    ((moved hv hg.1 (m i)).sub (moved hv hk.bm (m i))).int.norm
  have ht := displacement_int hv hk.bm (m i)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (displacement_nonneg _)]
  have H : displacement μ V g (m i) ≤
      ∫ x, d ((V ^ m i) x) + ‖k ((V ^ m i) x) - k x‖ + d x ∂μ := by
    refine integral_mono (displacement_int hv hg.1 _) ((hj.add ht).add hi) ?_
    intro x
    have eq : g ((V ^ m i) x) - g x =
        ((g ((V ^ m i) x) - k ((V ^ m i) x)) + (k ((V ^ m i) x) - k x)) -
        (g x - k x) := by abel
    dsimp only
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [integral_add (hj.add'' ht) hi,integral_add hj ht,hv.integral _ d] at H
  change displacement μ V k (m i) < ε/3 at hm
  change (∫ x, d x ∂μ) < ε/3 at err
  unfold displacement at hm
  linarith

end Dynamics.JointRotation.Recurrence
