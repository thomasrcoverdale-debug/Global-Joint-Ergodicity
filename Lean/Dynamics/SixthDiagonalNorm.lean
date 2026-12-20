import Dynamics.SixthDiagonalWeights

/-! # The literal norm and strictly increasing subsequence versions -/
open MeasureTheory Topology Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation
open Offset Diagonal Convergence
variable {ι : Type} {ρ : ℕ → Times ι → ℝ}

def SubsequenceAC (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ (ψ : TorusHom ι) (s : ℕ → ℕ), StrictMono s →
    ∀ (ν : Measure (torusTest ψ).space) [IsProbabilityMeasure ν],
      Flat (torusTest ψ).observe (fun n => ρ (s n)) ν → ν ≪ (torusTest ψ).law

theorem countableAC_iff_subsequence : CountableAC ρ ↔ SubsequenceAC ρ := by
  refine ⟨fun h ψ s hs => h ψ s hs.tendsto_atTop,?_⟩
  intro h ψ s hs ν _ flat
  obtain ⟨t,ht,st⟩ := strictMono_subseq_of_tendsto_atTop hs
  exact h ψ (s ∘ t) st ν (flat.refine ht.tendsto_atTop)

variable [Fintype ι] {X : Type} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {f : ι → X → ℂ}

theorem essential_rep {q : Times ι → ℝ} {l : Times ι → ℂ} {C : ℝ}
    (d : Dom q C l) (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, EssentialTest μ (f i)) :
    ⇑(avg μ U f l) =ᵐ[μ] raw l U f := by
  choose g hg e using fun i => (hf i).represent
  rw [avg_congr_all_weights hu e]
  exact (d.rep hu hg).trans ((average_congr_all_weights hu e).mono fun _ hx => (hx l).symm)

def GlobalNorm (ρ : ℕ → Times ι → ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (V : ι → Equiv.Perm Y), (∀ i, Ergodic (V i) ν) →
    (∀ i, Measurable ⇑(V i)⁻¹) → (∀ i j, Commute (V i) (V j)) →
    ∀ F : ι → Y → ℂ, (∀ i, EssentialTest ν (F i)) →
      Tendsto (fun n => avg ν V F (fun m => (ρ n m : ℂ))) atTop
        (𝓝 (element ν (fun _ => ∏ i, ∫ y, F i y ∂ν)))

theorem avg_norm_eq (hu : ∀ i, Pres μ (U i)) (hf : ∀ i, EssentialTest μ (f i))
    {q : Times ι → ℝ} (law : Law q) (c : ℂ) :
    ‖avg μ U f (fun m => (q m : ℂ)) - element μ (fun _ => c)‖ ^ 2 =
      ∫ x, ‖average q U f x - c‖ ^ 2 ∂μ := by
  have d : Dom q 1 (fun m => (q m : ℂ)) :=
    ⟨law,zero_le_one,fun m => by rw [Complex.norm_real, Real.norm_of_nonneg (law.1 m),one_mul]⟩
  have b : BM (fun _ : X => c) := ⟨measurable_const,‖c‖,norm_nonneg _,fun _ => le_rfl⟩
  refine square_norm (g := fun x => average q U f x - c) ?_
  filter_upwards [Lp.coeFn_sub (avg μ U f (fun m => (q m : ℂ))) (element μ (fun _ => c)),
    essential_rep d hu hf,element_ae (μ := μ) b] with x hx he hc
  rw [hx,Pi.sub_apply,he,hc]
  rfl

theorem global_iff_norm (law : ∀ n, Law (ρ n)) : Global ρ ↔ GlobalNorm ρ := by
  rw [global_iff_essential]
  constructor
  · intro h Y _ ν _ V he hi co F hF
    have hu i := Pres.of_ergodic (he i) (hi i)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have t := (h ν V he hi co F hF).sqrt
    simp_rw [← avg_norm_eq hu hF (law _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at t
    exact t
  · intro h Y _ ν _ V he hi co F hF
    have hu i := Pres.of_ergodic (he i) (hi i)
    have t := (tendsto_iff_norm_sub_tendsto_zero.mp (h ν V he hi co F hF)).pow 2
    simp_rw [← avg_norm_eq hu hF (law _)]
    simpa using t

end Dynamics.JointRotation
