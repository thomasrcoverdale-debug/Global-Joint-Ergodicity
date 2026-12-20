import Dynamics.JRotationEigen
import Dynamics.JDouble
import Mathlib.MeasureTheory.Function.L2Space

/-! Complex measures on the lattice, represented by their individual masses.
The L² element used in the convergence tests agrees almost everywhere with
the actual absolutely convergent series. -/
open MeasureTheory Filter Topology Finset Function
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Convergence

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {U : ι → Equiv.Perm X} {f : ι → X → ℂ}
  {l : Times ι → ℂ} {q : Times ι → ℝ} {C : ℝ}

/-- An upper bound for the total variation at each point. -/
structure Dom (q : Times ι → ℝ) (C : ℝ) (l : Times ι → ℂ) : Prop where
  law : Law q
  nonneg : 0 ≤ C
  le : ∀ m, ‖l m‖ ≤ C * q m

def raw (l : Times ι → ℂ) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (x : X) :=
  ∑' m, l m * tensor U f m x

def element (μ : Measure X) (g : X → ℂ) : Lp ℂ 2 μ :=
  if h : MemLp g 2 μ then h.toLp g else 0

def avg (μ : Measure X) (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (l : Times ι → ℂ) :=
  element μ (raw l U f)

omit [Fintype ι] in
theorem element_ae {g : X → ℂ} (hg : BM g) :
    ⇑(element μ g) =ᵐ[μ] g := by
  obtain ⟨hm,B,_,hb⟩ := hg
  have h : MemLp g 2 μ := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  rw [element,dif_pos h]
  exact h.coeFn_toLp

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem square_norm {v : Lp ℂ 2 μ} {g : X → ℂ} (h : ⇑v =ᵐ[μ] g) :
    ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  change (RCLike.ofReal ‖v‖ : ℂ)^2 = _
  rw [← inner_self_eq_norm_sq_to_K,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem dist_integral {v w : Lp ℂ 2 μ} {g h : X → ℂ} (hv : ⇑v =ᵐ[μ] g) (hw : ⇑w =ᵐ[μ] h) :
    dist v w = Real.sqrt (∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  have e : ⇑(v-w) =ᵐ[μ] fun x => g x - h x := by
    filter_upwards [Lp.coeFn_sub v w,hv,hw] with x hx hx' hx''
    simp only [hx,Pi.sub_apply,hx',hx'']
  rw [dist_eq_norm,← square_norm e, Real.sqrt_sq (norm_nonneg _)]

omit [MeasurableSpace X] in
theorem Dom.sums (d : Dom q C l) (U : ι → Equiv.Perm X)
    {B : ι → ℝ} (hB : ∀ j x, ‖f j x‖ ≤ B j) (x : X) :
    Summable (fun m => l m * tensor U f m x) ∧ ‖raw l U f x‖ ≤ C * ∏ j, B j := by
  have h (m) : ‖l m * tensor U f m x‖ ≤ C * q m * ∏ j, B j := by
    rw [tensor,norm_mul,norm_prod]
    exact mul_le_mul (d.le m)
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hB j _))
      (prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg d.nonneg (d.law.1 _))
  have hs := (d.law.2.mul_left C).mul_right (∏ j, B j)
  have sm := Summable.of_norm_bounded _ hs.summable h
  refine ⟨sm, (norm_tsum_le_tsum_norm sm.norm).trans ((sm.norm.tsum_le_tsum h hs.summable).trans ?_)⟩
  rw [hs.tsum_eq,mul_one]

omit [IsProbabilityMeasure μ] in
theorem Dom.bm (d : Dom q C l) (hu : ∀ j, Pres μ (U j)) (hf : ∀ j, BM (f j)) :
    BM (raw l U f) := by
  choose B hb hB using fun j => (hf j).2
  refine ⟨?_, C * ∏ j, B j,mul_nonneg d.nonneg (prod_nonneg fun j _ => hb j),
    fun x => (d.sums U hB x).2⟩
  have hm (m : Times ι) : Measurable (fun x => l m * tensor U f m x) :=
    measurable_const.mul (univ.measurable_prod fun j _ => (hf j).1.comp (hu j (m j)).measurable)
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Times ι)))
    (fun s => s.measurable_sum (fun m _ => hm m))
    (tendsto_pi_nhds.mpr fun x => (d.sums U hB x).1.hasSum)

theorem Dom.rep (d : Dom q C l) (hu : ∀ j, Pres μ (U j)) (hf : ∀ j, BM (f j)) :
    ⇑(avg μ U f l) =ᵐ[μ] raw l U f := element_ae (d.bm hu hf)

theorem Dom.add_slot (d : Dom q C l) (hu : ∀ j, Pres μ (U j))
    (hf : ∀ j, BM (f j)) (i : ι) {g w : X → ℂ} (hg : BM g) (hw : BM w) :
    avg μ U (update f i (g+w)) l =
      avg μ U (update f i g) l + avg μ U (update f i w) l := by
  apply Lp.ext
  choose B _ hB using fun j => (bm_update hf i hg j).2
  choose D _ hD using fun j => (bm_update hf i hw j).2
  filter_upwards [d.rep hu (bm_update hf i (hg.add hw)),Lp.coeFn_add
    (avg μ U (update f i g) l) (avg μ U (update f i w) l),
    d.rep hu (bm_update hf i hg),d.rep hu (bm_update hf i hw)] with x ha hsum hb hc
  rw [ha,hsum,Pi.add_apply,hb,hc,raw,raw,raw,← (d.sums U hB x).1.tsum_add (d.sums U hD x).1]
  refine tsum_congr fun m => ?_
  simp only [tensor,factor_update f i _ (fun j v => v ((U j ^ m j) x)),Pi.add_apply,mul_add]

end Dynamics.JointRotation.Convergence
