import Dynamics.SixthDiagonalBounded
import Dynamics.NextMeanBound
import Dynamics.NextScale

/-! # Conditional projections in the weighted averages

The bounded representatives are chosen separately in each coordinate.
Changing an input controls the error for both averages by the same L²
distance, with constants depending only on the other coordinates. -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Diagonal Convergence
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2400

variable {X ι : Type} {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℂ}

def cut (μ : Measure X) (m : MeasurableSpace X) (f : X → ℂ) : X → ℂ :=
  letI : MeasurableSpace X := m₀
  if h : @EssentialTest X m₀ μ (μ[f|m]) then h.represent.choose else 0

theorem cut_ok (hm : m ≤ m₀) (hf : BM f) :
    BM (cut μ m f) ∧ cut μ m f =ᵐ[μ] μ[f|m] := by
  have he : EssentialTest μ (μ[f|m]) := by
    obtain ⟨c,v,_,hv,bv,rfl⟩ := normalize_bm hf
    refine ⟨(stronglyMeasurable_condExp.mono hm).measurable.aemeasurable,‖c‖,norm_nonneg _,?_⟩
    filter_upwards [condExp_smul (μ := μ) c v m,cond_unit (μ := μ) hm hv bv] with x hx h
    rw [hx,Pi.smul_apply,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) h
  simp only [cut,dif_pos he]
  exact ⟨he.represent.choose_spec.1,he.represent.choose_spec.2.symm⟩

theorem cut_dist (hm : m ≤ m₀) (hf : BM f) (hg : BM g) :
    (∫ x, ‖cut μ m f x - cut μ m g x‖ ^ 2 ∂μ) ≤ (∫ x, ‖f x - g x‖ ^ 2 ∂μ) := by
  have lp : MemLp (f-g) 2 μ := by
    obtain ⟨me,b,_,hb⟩ := hf.sub hg
    exact MemLp.of_bound me.aestronglyMeasurable b (ae_of_all _ hb)
  let F := lp.toLp (f-g)
  let P : Lp ℂ 2 μ := condExpL2 ℂ ℂ hm F
  have eq : ⇑P =ᵐ[μ] fun x => cut μ m f x - cut μ m g x := by
    refine (lp.condExpL2_ae_eq_condExp (𝕜 := ℂ) hm).trans ?_
    refine (condExp_sub hf.int hg.int m).trans ?_
    filter_upwards [(cut_ok (μ := μ) hm hf).2,(cut_ok (μ := μ) hm hg).2] with x hx hy
    rw [Pi.sub_apply,hx,hy]
  rw [← square_norm eq, ← square_norm (show ⇑F =ᵐ[μ] fun x => f x - g x from lp.coeFn_toLp)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_condExpL2_coe_le (𝕜 := ℂ) hm F) _

variable [Fintype ι] {U : ι → Equiv.Perm X} {q : ι → MeasurableSpace X}
    {y : ι → X → ℂ} {l : Times ι → ℂ} {p : Times ι → ℝ}

def cuts (μ : Measure X) (q : ι → MeasurableSpace X) (y : ι → X → ℂ) :=
  fun i => cut μ (q i) (y i)

omit [IsProbabilityMeasure μ] [Fintype ι] in
theorem cuts_update (μ : Measure X) (q : ι → MeasurableSpace X)
    (y : ι → X → ℂ) (i : ι) (f : X → ℂ) :
    cuts μ q (update y i f) = update (cuts μ q y) i (cut μ (q i) f) := by
  funext j
  by_cases e : j = i
  · subst j; simp [cuts]
  · simp [cuts,e]

omit [Fintype ι] in
theorem cuts_bm (μ : Measure X) [IsProbabilityMeasure μ] (hq : ∀ j, q j ≤ m₀)
    (hy : ∀ j, BM (y j)) : ∀ j, BM (cuts μ q y j) :=
  fun j => (cut_ok (hq j) (hy j)).1

theorem avg_congr (d : Dom p 1 l) (hu : ∀ i, Pres μ (U i))
    {z : ι → X → ℂ} (hy : ∀ j, BM (y j)) (hz : ∀ j, BM (z j))
    (eq : ∀ j, y j =ᵐ[μ] z j) : avg μ U y l = avg μ U z l := by
  apply Lp.ext
  refine (d.rep hu hy).trans (EventuallyEq.trans ?_ (d.rep hu hz).symm)
  exact (average_congr_all_weights hu eq).mono fun _ h => h l

def discrepancy (μ : Measure X) (U : ι → Equiv.Perm X) (q : ι → MeasurableSpace X)
    (y : ι → X → ℂ) (l : Times ι → ℂ) :=
  avg μ U y l - avg μ U (cuts μ q y) l

theorem discrepancy_add (d : Dom p 1 l) (hu : ∀ i, Pres μ (U i)) (hq : ∀ j, q j ≤ m₀)
    (hy : ∀ j, BM (y j)) (i : ι) (hf : BM f) (hg : BM g) :
    discrepancy μ U q (update y i (f+g)) l =
      discrepancy μ U q (update y i f) l + discrepancy μ U q (update y i g) l := by
  have hc := cuts_bm μ hq hy
  have a := cut_ok (μ := μ) (hq i) hf
  have b := cut_ok (μ := μ) (hq i) hg
  have c := cut_ok (μ := μ) (hq i) (hf.add hg)
  have eq : avg μ U (update (cuts μ q y) i (cut μ (q i) (f+g))) l =
      avg μ U (update (cuts μ q y) i (cut μ (q i) f + cut μ (q i) g)) l := by
    apply avg_congr d hu (bm_update hc _ c.1) (bm_update hc _ (a.1.add b.1))
    intro j
    by_cases e : j = i
    · rw [e,update_self,update_self]
      refine c.2.trans ((condExp_add hf.int hg.int _).trans ?_)
      filter_upwards [a.2,b.2] with x hx hy
      rw [Pi.add_apply,Pi.add_apply,hx,hy]
    · rw [update_of_ne e,update_of_ne e]
  simp only [discrepancy,cuts_update,eq,d.add_slot hu hy i hf hg,d.add_slot hu hc i a.1 b.1]
  abel

end Dynamics.JointRotation.Affine
