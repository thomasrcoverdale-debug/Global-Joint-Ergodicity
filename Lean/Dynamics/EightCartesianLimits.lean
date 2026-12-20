import Dynamics.EightCartesianBasic
import Dynamics.EightDifferenceStrong

/-! # The closed subspace of vectors satisfying the product test

The contractions are countably supported averages of isometries.
The projection onto constants is linear even when the original space
has no topology or countability assumption. -/
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1900

section Generic
variable {A Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {p : A → ℝ} {S : A → Y → Y}

def linearOp (hp : prob p) (hs : ∀ a, MeasurePreserving (S a) ν ν) :
    Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν where
  toFun := Difference.op ν p S
  map_add' x y := by
    rw [Difference.op,Difference.op,Difference.op,
      ← (Difference.abs_sum hp hs x).summable.of_norm.tsum_add
        (Difference.abs_sum hp hs y).summable.of_norm]
    refine tsum_congr fun a => ?_
    rw [Difference.pull_eq (hs a),Difference.pull_eq (hs a),Difference.pull_eq (hs a),
      map_add,smul_add]
  map_smul' c x := by
    rw [Difference.op,Difference.op,RingHom.id_apply,← (Difference.abs_sum hp hs x).summable.of_norm.tsum_const_smul]
    refine tsum_congr fun a => ?_
    rw [Difference.pull_eq (hs a),Difference.pull_eq (hs a)]
    change (p a : ℂ) • (Lp.compMeasurePreservingₗ ℂ _ (hs a)) (c • x) =
      c • (p a : ℂ) • (Lp.compMeasurePreservingₗ ℂ _ (hs a)) x
    rw [map_smul,smul_comm]

def projectOp (ν : Measure Y) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  let e := element ν (fun _ => 1)
  (innerSL ℂ e).smulRight e

variable [IsProbabilityMeasure ν] {r : ℕ → A → ℝ}

theorem projectOp_apply (v : Lp ℂ 2 ν) : projectOp ν v = Difference.projection v := by
  let e := element ν (fun _ => 1)
  have eq : ⟪e,v⟫_ℂ = ∫ x, v x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Difference.const_ae ν 1] with x hx
    change e x = 1 at hx
    simp [hx,RCLike.inner_apply]
  change ⟪e,v⟫_ℂ • e = _
  rw [eq]
  apply Lp.ext
  refine (Lp.coeFn_smul _ e).trans ?_
  refine EventuallyEq.trans ?_ (Difference.const_ae ν _).symm
  filter_upwards [Difference.const_ae ν 1] with x hx
  change e x = 1 at hx
  rw [Pi.smul_apply,hx,smul_eq_mul,mul_one]

omit [IsProbabilityMeasure ν] in
def limitSubspace (hl : ∀ n, prob (r n)) (hs : ∀ a, MeasurePreserving (S a) ν ν) :
    Submodule ℂ (Lp ℂ 2 ν) where
  carrier := {v | Tendsto (fun n => linearOp (hl n) hs v) atTop (𝓝 (projectOp ν v))}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq,map_add]
    exact Tendsto.add hx hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq,map_smul]
    exact tendsto_const_nhds.smul hx

theorem limitSubspace_closed (hl : ∀ n, prob (r n)) (hs : ∀ a, MeasurePreserving (S a) ν ν) :
    IsClosed (limitSubspace hl hs : Set (Lp ℂ 2 ν)) := by
  apply closure_subset_iff_isClosed.mp
  intro v h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨w,hw,close⟩ := Metric.mem_closure_iff.mp h (ε/3) (by positivity)
  change Tendsto (fun n => Difference.op ν (r n) S w) atTop (𝓝 (projectOp ν w)) at hw
  rw [projectOp_apply] at hw
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with n hn
  change dist (Difference.op ν (r n) S v) (projectOp ν v) < ε
  rw [projectOp_apply]
  refine lt_of_le_of_lt (dist_triangle4 _ (Difference.op ν (r n) S w) (Difference.projection w) _) ?_
  rw [dist_comm (Difference.projection w)]
  linarith [Difference.contraction (hl n) hs v w, Difference.projection_dist v w]

end Generic

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem tensor_integral (μ : Measure X) [IsProbabilityMeasure μ] (f : ι → X → ℂ) :
    (∫ x, ∏ i, f i (x i) ∂spaceLaw ι μ) = ∏ i, ∫ y, f i y ∂μ := by
  letI : MeasureSpace X := ⟨μ⟩
  haveI : SigmaFinite (volume : Measure X) := show SigmaFinite μ from inferInstance
  exact integral_fintype_prod_eq_prod ι f

theorem tensor_mem (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (f : ι → X → ℂ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1)
    (test : Tendsto (fun n => ∫ x, ‖expect (ρ n)
      (fun t => ∏ i, f i ((U i ^ t i) (x i))) - (∏ i, ∫ y, f i y ∂μ)‖^2
        ∂spaceLaw ι μ) atTop (𝓝 0)) :
    element (spaceLaw ι μ) (fun x => ∏ i, f i (x i)) ∈
      limitSubspace (r := ρ) hl (move_pres hu) := by
  let F := fun x : ι → X => ∏ i, f i (x i)
  let v := element (spaceLaw ι μ) F
  have bm : BM F := by
    refine ⟨Finset.univ.measurable_prod (fun i _ => (hf i).comp (measurable_pi_apply i)),
      1, zero_le_one, ?_⟩
    intro x
    rw [show F x = ∏ i, f i (x i) from rfl,norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i _)
  have eq : ⇑v =ᵐ[spaceLaw ι μ] F := element_ae bm
  change Tendsto (fun n => Difference.op (spaceLaw ι μ) (ρ n) (move U) v) atTop (𝓝 (projectOp _ v))
  rw [projectOp_apply,tendsto_iff_dist_tendsto_zero]
  have lim := test.sqrt
  rw [Real.sqrt_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Difference.projection,dist_integral
    (Difference.coe_op (q := ρ n) (hl n) (move_pres hu) eq bm) (Difference.const_ae _ _),
    integral_congr_ae eq]
  simp only [F,tensor_integral,move]

end Dynamics.JointRotation.Cartesian
