import Dynamics.EightFamiliesRepeated
import Dynamics.EightSeqReduction

/-! # Weighted cancellation for arbitrary laws
The first two implications of the manuscript proposition on sharp weighted
control. No ergodicity, commutation, continuity of sampling, or cancellation
assumption is needed for these implications. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

/-- Formula (13), expressed with squared L² errors. -/
def InvariantLaw (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ j, BM (f j)) →
    Tendsto (fun n => ∫ x, ‖average (ρ n) U f x -
      ∏ j, μ[f j|invariants (U j)] x‖ ^ 2 ∂μ) atTop (𝓝 0)

/-- The square hypothesis implies (3) with the individual eigenfunction factors. -/
theorem square_weighted_law (hl : ∀ n, Law (ρ n)) (hu : ∀ j, Pres μ (U j))
    (h : InvariantLaw (μ.prod μ) (fun j => (U j).prodCongr (U j)) ρ) :
    IndividualReduction μ U ρ := by
  apply Square.of_energy hl hu
  intro v mv bv i ho
  let G := fun j => Square.pair (v j)
  let ν := μ.prod μ
  let Z := fun x => ∏ j, ν[G j|invariants (Square.diag U j)] x
  have hz : Z =ᵐ[ν] 0 := by
    filter_upwards [Square.invariant_zero (hu i) (mv i) (bv i) ho] with x hx
    exact prod_eq_zero (mem_univ i) hx.symm
  have lim := h G (fun j => ⟨Square.meas (mv j),1,zero_le_one,Square.bound (bv j)⟩)
  have mt (m : Times ι) : Measurable (tensor U v m) :=
    univ.measurable_prod fun j _ => (mv j).comp (hu j (m j)).measurable
  refine lim.congr fun n => ?_
  rw [Square.identity (hl n) mt (tensor_bound bv)]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  change ‖raw (masses (ρ n)) (Square.diag U) G x - Z x‖ ^ 2 = _
  simp only [hx,Pi.zero_apply,sub_zero,raw,masses,G,Square.tensor_pair,expect]

omit [IsProbabilityMeasure μ] in
theorem IndividualReduction.essential (red : IndividualReduction μ U ρ)
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, EssentialTest μ (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ t, ‖l t‖ ≤ ρ n t) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|individualField μ (U i)]) x‖ ^ 2 ∂μ) < ε := by
  choose g hg eq using fun i => (hf i).represent
  have ep (i) : μ[f i|individualField μ (U i)] =ᵐ[μ]
      μ[g i|individualField μ (U i)] := condExp_congr_ae (eq i)
  filter_upwards [red g hg ε hε] with n hn l hl
  refine lt_of_eq_of_lt (congrArg Real.sqrt (integral_congr_ae ?_)) (hn l hl)
  filter_upwards [average_congr_all_weights hu eq,average_congr_all_weights hu ep] with x hx hy
  rw [hx l,hy l]

def UniformVanish (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ)
    (f : ι → X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ t, ‖l t‖ ≤ ρ n t) →
    Real.sqrt (∫ x, ‖complexAverage l U f x‖ ^ 2 ∂μ) < ε

omit [IsProbabilityMeasure μ] in
theorem IndividualReduction.vanishes (red : IndividualReduction μ U ρ)
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, EssentialTest μ (f i)) (i : ι)
    (hz : μ[f i|individualField μ (U i)] =ᵐ[μ] 0) : UniformVanish μ U ρ f := by
  intro ε hε
  filter_upwards [red.essential hu hf hε] with n hn l hl
  refine lt_of_eq_of_lt (congrArg Real.sqrt (integral_congr_ae ?_)) (hn l hl)
  let p := fun j => μ[f j|individualField μ (U j)]
  have e : ∀ᵐ x ∂μ, ∀ m : Times ι, p i ((U i ^ m i) x) = 0 :=
    ae_all_iff.mpr fun m => (hu i (m i)).quasiMeasurePreserving.ae hz
  filter_upwards [e] with x hx
  have hzero (m) : tensor U p m x = 0 := prod_eq_zero (mem_univ i) (hx m)
  change ‖complexAverage l U f x‖^2 = ‖complexAverage l U f x - complexAverage l U p x‖^2
  simp [complexAverage,hzero]

/-- A single zero U² slot suffices whenever the individual reduction is available. -/
theorem IndividualReduction.zeroU2 (red : IndividualReduction μ U ρ)
    (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, EssentialTest μ (f i)) (i : ι)
    (hz : ZeroU2 μ (U i) (f i)) : UniformVanish μ U ρ f := by
  have mem : MemLp (f i) 2 μ := by
    obtain ⟨mf,C,_,bf⟩ := hf i
    exact MemLp.of_bound mf.aestronglyMeasurable C bf
  have h := (hz.correlation (hu i) (hf i)).off (hu i) mem
  obtain ⟨g,bg,eg⟩ := (hf i).represent
  have hg : OffKronecker μ (U i) g := by
    intro z v hv
    refine Eq.trans (integral_congr_ae ?_) (h z v hv)
    filter_upwards [eg] with x hx
    rw [hx]
  exact red.vanishes hu hf i ((condExp_congr_ae eg).trans (individual_zero (hu i) bg hg))

open Recurrence

/-- Formula (16) with distinct projections whenever the individual reduction holds. -/
theorem IndividualReduction.absolute (red : IndividualReduction μ U ρ)
    (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i)) {f₀ : X → ℂ}
    (h₀ : BM f₀) (hf : ∀ i, BM (f i)) :
    Tendsto (fun n => ∑' m, ρ n m *
      ‖corr μ U f₀ f m - corr μ U f₀ (fun i => μ[f i|individualField μ (U i)]) m‖)
      atTop (𝓝 0) := by
  choose c v _ hv bv eq using fun i => normalize_bm (hf i)
  let V := fun i (_ : Unit) => U i
  let p := fun i => c i • project μ (V i) (v i)
  have ep (i) : (μ[f i|individualField μ (U i)]) =ᵐ[μ] p i := by
    rw [eq i]
    refine (condExp_smul (μ := μ) (c i) (v i) (eigenField μ (V i))).trans ?_
    filter_upwards [project_ae (μ := μ) (V i) (hv i) (bv i)] with x hx
    simp only [p,Pi.smul_apply,hx]
  have hp (i) : BM (p i) := by
    refine ⟨measurable_const.mul (project_meas μ (V i) (v i)),‖c i‖,norm_nonneg _,fun x => ?_⟩
    simp only [p,Pi.smul_apply,smul_eq_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Diagonal.project_bound _ _ _ _)
  rw [corr_congr hu (Filter.EventuallyEq.rfl (f := f₀)) ep]
  refine absolute_error hl hu h₀ hf hp (fun l d => ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [red f hf ε hε] with n hn
  have he : ⇑(avg μ U p (l n)) =ᵐ[μ]
      raw (l n) U (fun i => μ[f i|individualField μ (U i)]) := by
    refine ((d n).rep hu hp).trans ?_
    filter_upwards [average_congr_all_weights hu ep] with x hx
    exact (hx (l n)).symm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_integral ((d n).rep hu hf) he]
  exact hn (l n) (fun m => by simpa using (d n).le m)

end Dynamics.JointRotation.Sequences
