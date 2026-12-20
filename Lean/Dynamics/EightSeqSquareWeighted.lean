import Dynamics.EightSeqSquarePair
import Dynamics.EightFamiliesErgodic
import Dynamics.NextFixed

/-! # Lifting joint invariant convergence on the Cartesian square
All scalar weights are controlled uniformly, even at repeated times.
No commutation or ergodicity is required in this transfer. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence Offset
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1900

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {a : ι → ℕ → ℤ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

namespace Square

def diag (U : ι → Equiv.Perm X) (i : ι) : Equiv.Perm (X × X) :=
  (U i).prodCongr (U i)

omit [MeasurableSpace X] in
theorem tensor_pair (U : ι → Equiv.Perm X) (f : ι → X → ℂ) (m : Times ι) :
    tensor (diag U) (fun j => pair (f j)) m = pair (tensor U f m) := by
  funext x
  simp only [tensor,diag,pair,zpow_pair,map_prod,prod_mul_distrib]
  rfl

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem element_null {v : X → ℂ} (h : v =ᵐ[μ] 0) : element μ v = 0 := by
  unfold element
  split
  · rename_i hv
    exact Lp.ext (hv.coeFn_toLp.trans (h.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  · rfl

theorem vanish (hu : ∀ i, Pres μ (U i)) (mf : ∀ i, Measurable (f i))
    (bf : ∀ i x, ‖f i x‖ ≤ 1) (i : ι) (ho : OffKronecker μ (U i) (f i))
    (h : InvariantLimit a (μ.prod μ) (diag U) (fun j => pair (f j))) :
    Tendsto (fun n => energy μ (Kuca.empirical (rows a) n) (tensor U f)) atTop (𝓝 0) := by
  let G := fun j => pair (f j)
  let ν := μ.prod μ
  let Z := fun x => ∏ j, ν[G j|invariants (diag U j)] x
  have hz : Z =ᵐ[ν] 0 := by
    filter_upwards [invariant_zero (hu i) (mf i) (bf i) ho] with x hx
    exact prod_eq_zero (mem_univ i) hx.symm
  have h' : Tendsto (fun n => avg ν (diag U) G (masses (Kuca.empirical (rows a) n)))
      atTop (𝓝 (element ν Z)) := by
    unfold InvariantLimit at h
    rw [← tendsto_add_atTop_iff_nat 1] at h
    refine h.congr (fun n => ?_)
    apply congrArg (element ν)
    funext x
    exact (Kuca.empirical_mean (rows a) n (fun m => tensor (diag U) G m x)).symm
  rw [element_null hz] at h'
  have lim := h'.norm.pow 2
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at lim
  have bg j : BM (G j) := ⟨meas (mf j),1,zero_le_one,bound (bf j)⟩
  have mt (m : Times ι) : Measurable (tensor U f m) :=
    univ.measurable_prod fun j _ => (mf j).comp (hu j (m j)).measurable
  refine lim.congr fun n => ?_
  have law := Kuca.empirical_law (rows a) n
  rw [square_norm ((masses_dom law).rep (U := diag U) (f := G) (fun j => pres (hu j)) bg),
    identity law mt (tensor_bound bf)]
  simp only [raw,masses,G,tensor_pair,expect,ν]

omit [IsProbabilityMeasure μ] in
theorem scale (hu : ∀ i, Pres μ (U i))
    {q : Times ι → ℝ} {l w : Times ι → ℂ} (hl : ∀ x, l x = (q x : ℂ) * w x)
    {g : ι → X → ℂ} {c : ι → ℂ} (hf : ∀ i, f i =ᵐ[μ] c i • g i) :
    complexAverage l U f =ᵐ[μ] (∏ i, c i) • weightedMean q U g w := by
  refine (raw_scale hu hf l).trans ?_
  have e : raw l U g = weightedMean q U g w := by
    funext x
    simp only [raw,weightedMean,expect,hl,mul_assoc]
  rw [e]

end Square

/-- Formula (3) with the individual eigenfunction factors, for arbitrary laws. -/
def IndividualReduction (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, BM (f i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ t, ‖l t‖ ≤ ρ n t) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|individualField μ (U i)]) x‖ ^ 2 ∂μ) < ε

theorem Square.of_energy (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (h : ∀ v : ι → X → ℂ, (∀ j, Measurable (v j)) → (∀ j x, ‖v j x‖ ≤ 1) →
      ∀ i, OffKronecker μ (U i) (v i) →
        Tendsto (fun n => energy μ (ρ n) (tensor U v)) atTop (𝓝 0)) :
    IndividualReduction μ U ρ := by
  intro f hf
  let V := fun i (_ : Unit) => U i
  choose c g hc mg bg eq using fun i => normalize_bm (hf i)
  let p := fun i => project μ (V i) (g i)
  have ep (i) : (μ[f i|individualField μ (U i)]) =ᵐ[μ] c i • p i := by
    rw [eq i]
    refine (condExp_smul (μ := μ) (c i) (g i) (eigenField μ (V i))).trans ?_
    filter_upwards [project_ae (μ := μ) (V i) (mg i) (bg i)] with x hx
    simp only [p,Pi.smul_apply,hx]
  have hp : 0 < ‖∏ i, c i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (prod_ne_zero_iff.mpr (fun i _ => hc i)))
  intro ε hε
  have gap := weighted_telescope hl hu mg
    (g := p) (fun i => project_meas μ _ _) bg (fun i => project_bound μ _ _)
    (by
      intro v mv bv i ei
      have ho : OffKronecker μ (U i) (v i) := by
        rw [ei]
        exact residual (U := V i) () (mg i) (bg i)
      have ht := h v mv bv i ho
      have mt (m : Times ι) : Measurable (tensor U v m) :=
        univ.measurable_prod fun j _ => (mv j).comp (hu j (m j)).measurable
      exact uniform_weights hl mt (tensor_bound bv) ht)
    (ε^2 / ‖∏ i, c i‖^2) (div_pos (sq_pos_of_pos hε) hp)
  filter_upwards [gap] with n hn l hL
  obtain ⟨w,hw,he⟩ := dominated_weight hL
  have e1 := Square.scale hu he (fun i => EventuallyEq.of_eq (eq i))
  have e2 := Square.scale hu he ep
  apply (Real.sqrt_lt' hε).mpr
  refine lt_of_eq_of_lt ?_ ((lt_div_iff₀' hp).mp (hn w hw))
  unfold weightedGap
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e1,e2] with x hx hy
  simp only [hx,hy,Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,mul_pow]

theorem squareWeighted (hu : ∀ i, Pres μ (U i))
    (h : ∀ F : ι → X × X → ℂ, (∀ i, BM (F i)) →
      InvariantLimit a (μ.prod μ) (fun i => (U i).prodCongr (U i)) F)
    (f : ι → X → ℂ) (hf : ∀ i, BM (f i)) :
    Weighted a μ U f (fun i => μ[f i|individualField μ (U i)]) := by
  have red := Square.of_energy (Kuca.empirical_law (rows a)) hu
    (fun v mv bv i ho => Square.vanish hu mv bv i ho (h _ fun j =>
      ⟨Square.meas (mv j),1,zero_le_one,Square.bound (bv j)⟩))
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp (red f hf ε hε)
  refine eventually_atTop.mpr ⟨M+1,fun N hN u hU => ?_⟩
  obtain _|N := N
  · omega
  simpa only [complex_apply] using hM N (by omega) (pushWeights a N u) (push_bound a N u hU)

end Dynamics.JointRotation.Sequences
