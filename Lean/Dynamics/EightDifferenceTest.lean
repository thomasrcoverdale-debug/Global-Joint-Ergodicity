import Dynamics.EightSeqCorrelation
import Dynamics.NextFixed

/-! # A two-slot application of the fixed-system criterion
The off-diagonal test uses f and its conjugate, and the remaining slots
are filled with the constant one. -/
open Filter MeasureTheory Topology Finset
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Difference
open Diagonal Convergence Offset Recurrence
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1700

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ρ : ℕ → Times ι → ℝ} {U : ι → Equiv.Perm X}

theorem test (hl : ∀ n, Law (ρ n)) (ac : SubsequenceAC ρ)
    (he : ∀ i, Ergodic (U i) μ) (hi : ∀ i, Measurable ⇑(U i)⁻¹)
    (co : ∀ i j, Commute (U i) (U j)) (hc : CancelsOn (eigenProduct μ U) ρ)
    {i j : ι} (hne : i ≠ j) {f : X → ℂ} (hf : BM f) (hz : (∫ x, f x ∂μ) = 0) :
    Tendsto (fun n => expect (ρ n) (fun t =>
      ∫ x, f ((U i ^ t i) x) * conj (f ((U j ^ t j) x)) ∂μ)) atTop (𝓝 0) := by
  let g := fun k x => (if k = i then f x else 1) * (if k = j then conj (f x) else 1)
  let u : X → ℂ := fun _ => 1
  have bu : BM u := ⟨measurable_const,1,zero_le_one,fun x => by simp [u]⟩
  have gi : g i = f := by funext x; simp [g,hne]
  have bg (k) : BM (g k) := by
    by_cases h : k = i
    · rw [h,gi]
      exact hf
    by_cases h' : k = j
    · have gj : g k = fun x => conj (f x) := by funext x; simp [g,h,h',hne.symm]
      rw [gj]
      obtain ⟨mf,c,hc',bf⟩ := hf
      exact ⟨Complex.continuous_conj.measurable.comp mf,c,hc',fun x => by simpa using bf x⟩
    · rw [show g k = u by funext x; simp [g,u,h,h']]
      exact bu
  have z : target μ g = 0 := prod_eq_zero (mem_univ i) (by rw [gi]; exact hz)
  let v := element μ (fun x => conj (u x))
  have ez : ⟪v,means μ g⟫_ℂ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [means_ae (μ := μ) (f := g)] with x hx
    simp only [hx,z,inner_zero_right,Pi.zero_apply]
  have hu i := Pres.of_ergodic (he i) (hi i)
  have red := (uniform_iff_essential hu).mpr (theorem_B hl ac he hi co).1
  have lim := (normProduct_of_uniform red hl hc he hi co).weak g bg v
  rw [ez] at lim
  refine lim.congr fun n => ?_
  have eq := (Recurrence.paired (hl n) hu bu bg (w := fun _ => 1) (fun _ => by simp)).2
  have ew : Recurrence.weighted (ρ n) (fun _ => 1) = masses (ρ n) := by
    funext t
    simp [Recurrence.weighted,masses]
  rw [ew] at eq
  unfold v
  rw [← eq]
  apply tsum_congr
  intro t
  simp only [masses,Recurrence.corr,u,one_mul,tensor,g,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]

end Dynamics.JointRotation.Difference
