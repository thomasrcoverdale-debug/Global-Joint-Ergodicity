import Dynamics.SixthUnified

/-! # Equivalence of the graph hypotheses with common factor tests -/
open MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Single
open Diagonal
variable {ι X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1500

theorem common_iff (erg : ∀ i, Ergodic (U i) μ)
    (inv : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j))
    (i : ι) {f : X → ℂ} (hf : BM f) :
    AEStronglyMeasurable[eigenField μ U] f μ ↔ Approx μ (U i) f := by
  have trans {g : X → ℂ} (hg : Approx μ (U i) g) :
      AEStronglyMeasurable[eigenField μ U] g μ := by
    simpa using pure_translated (U := U) (i := i) (Pres.of_ergodic (erg i) (inv i)) hg 0
  refine ⟨fun hm => ?_,trans⟩
  obtain ⟨b,hb,pair⟩ := arbitrary_pair erg inv co i hf
  let g := b - f
  have mg : BM g := hb.1.sub hf
  obtain ⟨C,hC,bd⟩ := mg.2
  have mm : AEStronglyMeasurable[eigenField μ U] (fun x => conj (g x)) μ := by
    obtain ⟨l,ml,el⟩ := (trans hb).sub hm
    exact ⟨_,Complex.continuous_conj.comp_stronglyMeasurable ml,
      el.mono fun _ e => congrArg (starRingEnd ℂ) e⟩
  have mg' : BM (fun x => conj (g x)) := ⟨Complex.continuous_conj.measurable.comp mg.1,
    C,hC,fun x => by simpa using bd x⟩
  have int {u : X → ℂ} (hu : BM u) : Integrable (fun x => u x * conj (g x)) μ := by
    obtain ⟨D,hD,h⟩ := hu.2
    refine (integrable_const (D*C)).mono' (hu.1.mul mg'.1).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖u x * conj (g x)‖ ≤ D*C
    rw [norm_mul]
    exact mul_le_mul (h x) (by simpa using bd x) (norm_nonneg _) hD
  have zero : (∫ x, g x * conj (g x) ∂μ) = 0 := by
    change (∫ x, (b x - f x) * conj (g x) ∂μ) = 0
    simp only [sub_mul]
    rw [integral_sub (int hb.1) (int hf),pair _ mg' mm,sub_self]
  have m : MemLp g 2 μ := MemLp.of_bound mg.1.aestronglyMeasurable C (ae_of_all _ bd)
  have hz : m.toLp g = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ),L2.inner_def,← zero]
    exact integral_congr_ae (m.coeFn_toLp.mono fun x hx => by simp only [hx,RCLike.inner_apply])
  have eq := m.coeFn_toLp
  rw [hz] at eq
  have ef : f =ᵐ[μ] b := by
    filter_upwards [eq,Lp.coeFn_zero ℂ 2 μ] with x hx h
    exact (sub_eq_zero.mp (hx.symm.trans h)).symm
  refine ⟨hf,fun ε hp => ?_⟩
  obtain ⟨w,hw,lt⟩ := hb.2 ε hp
  exact ⟨w,hw,lt_of_eq_of_lt (integral_congr_ae
    (ef.mono fun x hx => by simp only [hx])) lt⟩

variable [Fintype ι] {ρ : ℕ → Times ι → ℝ}

def CommonTests (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f, (∀ i, BM (f i)) → (∀ i, AEStronglyMeasurable[eigenField μ U] (f i) μ) → Test μ U ρ f

theorem common_tests_iff (erg : ∀ i, Ergodic (U i) μ)
    (inv : ∀ i, Measurable ⇑(U i)⁻¹) (co : ∀ i j, Commute (U i) (U j)) :
    CommonTests μ U ρ ↔ Projected μ U ρ Set.univ :=
  ⟨fun h f hf p => h f hf (fun i => (common_iff erg inv co i (hf i)).mpr (p i (Set.mem_univ _))),
    fun h f hf p => h f hf (fun i _ => (common_iff erg inv co i (hf i)).mp (p i))⟩

end Dynamics.JointRotation.Join.Single
