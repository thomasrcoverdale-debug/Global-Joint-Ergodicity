import Dynamics.SixthDiagonalBounded

/-! # Convergence criteria on arbitrary representatives of bounded classes -/
open Filter MeasureTheory Topology Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation
open Diagonal Convergence
set_option maxHeartbeats 750000

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X} {f g : ι → X → ℂ}
    {ls : ℕ → Times ι → ℂ}

def EssentialReduction (μ : Measure X) (U : ι → Equiv.Perm X) (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, EssentialTest μ (f i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      Real.sqrt (∫ x, ‖complexAverage l U f x -
        complexAverage l U (fun i => μ[f i|eigenField μ U]) x‖ ^ 2 ∂μ) < ε

theorem uniform_iff_essential (hu : ∀ i, Pres μ (U i)) :
    UniformReduction μ U ρ ↔ EssentialReduction μ U ρ := by
  refine ⟨?_,fun h F hF => h F fun i => BM.essential (hF i)⟩
  intro h F hF ε hε
  choose G hG eq using fun i => (hF i).represent
  have eq' (i : ι) : μ[F i|eigenField μ U] =ᵐ[μ] μ[G i|eigenField μ U] :=
    condExp_congr_ae (eq i)
  filter_upwards [h G hG ε hε] with n hn
  intro l hl
  refine lt_of_eq_of_lt (congrArg Real.sqrt (integral_congr_ae ?_)) (hn l hl)
  filter_upwards [average_congr_all_weights hu eq,average_congr_all_weights hu eq'] with x hx hx'
  rw [hx l,hx' l]

def EssentialStrongTest (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, EssentialTest μ (f i)) → NormLimit μ U ls f

def EssentialWeakTest (μ : Measure X) (U : ι → Equiv.Perm X) (ls : ℕ → Times ι → ℂ) : Prop :=
  ∀ f : ι → X → ℂ, (∀ i, EssentialTest μ (f i)) → ∃ v : Lp ℂ 2 μ, ∀ w : Lp ℂ 2 μ,
    Tendsto (fun n => ⟪w, avg μ U f (ls n)⟫_ℂ) atTop (𝓝 ⟪w,v⟫_ℂ)

theorem avg_congr_all_weights (hu : ∀ i, Pres μ (U i)) (e : ∀ i, f i =ᵐ[μ] g i) :
    avg μ U f = avg μ U g := by
  funext l
  have h : raw l U f =ᵐ[μ] raw l U g :=
    (average_congr_all_weights hu e).mono fun _ hx => hx l
  by_cases hf : MemLp (raw l U f) 2 μ
  · have hg := (memLp_congr_ae h).mp hf
    simp only [avg,element,dif_pos hf,dif_pos hg]
    exact Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))
  · have hg := mt (memLp_congr_ae h).mpr hf
    simp only [avg,element,dif_neg hf,dif_neg hg]

theorem strong_iff_essential (hu : ∀ i, Pres μ (U i)) :
    StrongTest μ U ls ↔ EssentialStrongTest μ U ls := by
  refine ⟨?_,fun h F hF => h F fun i => BM.essential (hF i)⟩
  intro h F hF
  choose G hG eq using fun i => (hF i).represent
  unfold NormLimit
  rw [avg_congr_all_weights hu eq]
  exact h G hG

theorem weak_iff_essential (hu : ∀ i, Pres μ (U i)) :
    WeakTest μ U ls ↔ EssentialWeakTest μ U ls := by
  refine ⟨?_,fun h F hF => h F fun i => BM.essential (hF i)⟩
  intro h F hF
  choose G hG eq using fun i => (hF i).represent
  rw [avg_congr_all_weights hu eq]
  exact h G hG

theorem essential_tests_of_uniform [IsProbabilityMeasure μ] {C : ℝ}
    (red : UniformReduction μ U ρ) (d : ∀ n, Dom (ρ n) C (ls n))
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) :
    (EssentialWeakTest μ U ls ↔ EssentialStrongTest μ U ls) ∧
    (EssentialStrongTest μ U ls ↔ FourierTest μ U ls) := by
  have hu (i) := Pres.of_ergodic (he i) (hi i)
  rw [← weak_iff_essential hu,← strong_iff_essential hu]
  exact tests_of_uniform red d he hi co

end Dynamics.JointRotation
