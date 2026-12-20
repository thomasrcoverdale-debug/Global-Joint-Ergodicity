import Dynamics.EightCartesianCorrelation
import Dynamics.EightCartesianVariance
import Dynamics.EightCartesianOperator
import Dynamics.EightCartesianSpectrum
import Dynamics.EightDifferenceEnd
import Dynamics.EightSeqLp

/-! # All five tests for a fixed system
The two Cartesian tests are operator convergence on the entire product
Hilbert space. The two joint tests have a prescribed limit and quantify
over L∞ classes on the original space. -/
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Offset Convergence Diagonal
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X}

theorem strong_of_cancel (hl : ∀ n, Law (ρ n)) (ha : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hc : CancelsOn (eigenProduct μ U) ρ) :
    Strong μ U ρ := by
  have hu (i : ι) := Pres.of_ergodic (he i) (hi i)
  apply strong_of_tensors hl hu
  intro f mf bf
  have lim := corr_limit (fun n => Difference.law (hl n)) (Difference.ac hl ha)
    he hi co (Difference.cancels hl hc) f (fun i => ⟨mf i,1,zero_le_one,bf i⟩)
  have l := lim.sub_const ((∏ i, ∫ x, f i x ∂μ) * conj (∏ i, ∫ x, f i x ∂μ))
  rw [sub_self] at l
  have r := (Complex.continuous_re.tendsto _).comp l
  rw [Complex.zero_re] at r
  exact r.congr' (Eventually.of_forall fun n => (variance (hl n) hu mf bf).symm)

def SpectrumTest (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) :=
  ∀ z : ι → Circle, (∀ i, hasFreq μ (U i) (z i)) → z ≠ 1 →
    Tendsto (fun n => fourier (ρ n) z) atTop (𝓝 0)

def JointWeak (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) :=
  ∀ f : ι → Lp ℂ ∞ μ, ∀ w : Lp ℂ 2 μ,
    Tendsto (fun n => ⟪w,avg μ U (fun i => f i) (masses (ρ n))⟫_ℂ)
      atTop (𝓝 ⟪w,means μ (fun i => f i)⟫_ℂ)

def JointStrong (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) :=
  ∀ f : ι → Lp ℂ ∞ μ, Tendsto (fun n => avg μ U (fun i => f i) (masses (ρ n)))
    atTop (𝓝 (means μ (fun i => f i)))

omit [IsProbabilityMeasure μ] in
theorem JointStrong.weak (h : JointStrong μ U ρ) : JointWeak μ U ρ :=
  fun f _ => tendsto_const_nhds.inner (h f)

omit [IsProbabilityMeasure μ] in
private theorem eq_means {f g : ι → X → ℂ} (h : ∀ i, f i =ᵐ[μ] g i) :
    means μ f = means μ g := by
  have e (i) := integral_congr_ae (h i)
  simp only [means,JointRotation.target,e]

omit [IsProbabilityMeasure μ] in
theorem joint_equiv (hu : ∀ i, Pres μ (U i)) :
    (JointWeak μ U ρ → WeakProduct μ U ρ) ∧ (NormProduct μ U ρ → JointStrong μ U ρ) := by
  constructor
  · intro h f hf w
    choose F e using fun i => Sequences.class_of_essential (BM.essential (μ := μ) (hf i))
    rw [eq_means e,avg_congr_all_weights hu e]
    exact h F w
  · intro h F
    choose g hg e using fun i => (Sequences.essential_of_class (F i)).represent
    rw [eq_means e,avg_congr_all_weights hu e]
    exact h g hg

/-- The manuscript's five equivalent assertions and the signed difference consequence. -/
theorem fixed_system_tests (hl : ∀ n, Law (ρ n)) (ha : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    (SpectrumTest μ U ρ ↔ JointWeak μ U ρ) ∧
    (JointWeak μ U ρ ↔ JointStrong μ U ρ) ∧
    (JointStrong μ U ρ ↔ Weak μ U ρ) ∧
    (Weak μ U ρ ↔ Strong μ U ρ) ∧
    (SpectrumTest μ U ρ → ∀ i j, i ≠ j → Difference.Strong μ ρ (U i) (U j) i j) := by
  have hu (i) := Pres.of_ergodic (he i) (hi i)
  have eq : CancelsOn (eigenProduct μ U) ρ ↔ SpectrumTest μ U ρ := cancellation_l2_iff hu
  have red := (uniform_iff_essential hu).mpr (theorem_B hl ha he hi co).1
  obtain ⟨toWeak,toStrong⟩ := joint_equiv (ρ := ρ) hu
  have a (h : JointWeak μ U ρ) := (toWeak h).cancel hl he hi
  have b (h : CancelsOn (eigenProduct μ U) ρ) :=
    toStrong (normProduct_of_uniform red hl h he hi co)
  have c := strong_of_cancel hl ha he hi co
  exact ⟨⟨fun h => (b (eq.mpr h)).weak, fun h => eq.mp (a h)⟩,
    ⟨fun h => b (a h),JointStrong.weak⟩,
    ⟨fun h => (c (a h.weak)).weak,fun h => b (necessary hl hu h)⟩,
    ⟨fun h => c (necessary hl hu h),Strong.weak⟩,
    fun h _ _ ne => Difference.signed_differences hl ha he hi co (eq.mpr h) ne⟩

end Dynamics.JointRotation.Cartesian
