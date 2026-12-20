import Dynamics.FifthCoded
import Dynamics.FifthMatching

/-! # Independent parameter draws over actual shared cells

A code for a subfield only has to capture its events modulo null sets.
These lemmas implement that passage before using the diagonal sampling
identity. The witnesses can realize any prescribed conull assertion. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1536

namespace FactorCode
variable {Y Ω : Type} {D O : MeasurableSpace Y} [m : MeasurableSpace Y]
  [MeasurableSpace Ω] {μ : Measure Y} {ν : Measure Ω} {d : Y → ℕ → Bool}

theorem pull_code (hd : FactorCode μ D d) {p : Ω → Y} (hp : MeasurePreserving p ν μ) :
    FactorCode ν (D.comap p) (d ∘ p) := by
  refine ⟨(MeasurableSpace.comap_mono hd.le).trans hp.measurable.comap_le,
    hd.measurable.comp (comap_measurable p),?_⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨t,⟨b,hb,rfl⟩,eq⟩ := hd.events s hs
  refine ⟨(d ∘ p) ⁻¹' b,⟨b,hb,rfl⟩,?_⟩
  exact hp.quasiMeasurePreserving.ae_eq_comp eq

theorem read_code (hd : FactorCode μ D d) {s : Y → ℕ → Bool}
    (hs : Measurable[D] s) :
    ∃ e : (ℕ → Bool) → ℕ → Bool, Measurable e ∧ ∀ᵐ y ∂μ, s y = e (d y) := by
  have bit (n : ℕ) : ∃ b : Set (ℕ → Bool), MeasurableSet b ∧
      ∀ᵐ y ∂μ, s y n = true ↔ d y ∈ b := by
    have hm : Measurable[D] (fun y => s y n) := (measurable_pi_apply n).comp hs
    obtain ⟨_,⟨b,hb,rfl⟩,eq⟩ := hd.events _ (hm (measurableSet_singleton true))
    exact ⟨b,hb,eq.mem_iff⟩
  choose b hb eq using bit
  refine ⟨fun x n => decide (x ∈ b n),?_,?_⟩
  · apply measurable_pi_lambda
    intro n
    apply measurable_to_bool
    simpa only [Set.preimage,Set.mem_singleton_iff,Bool.decide_iff,Set.setOf_mem_eq] using hb n
  · filter_upwards [ae_all_iff.mpr eq] with y hy
    funext n
    simp [← hy n]

theorem given_of_stable [IsProbabilityMeasure μ] (hd : FactorCode μ D d)
    (ho : O ≤ m) (hdo : D ≤ O)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {v : Y → X} (hv : Measurable v) (h : Stable μ (obs v) O D) :
    Given μ O v d (μ.map fun y => (d y,v y)).condKernel := by
  apply Stable.given ho hv (hd.measurable.mono hdo le_rfl)
  rintro _ ⟨s,hs,rfl⟩
  exact (h _ ⟨s,hs,rfl⟩).trans (hd.condExp
    ((integrable_const (1:ℝ)).indicator (hv hs))).symm

end FactorCode

section Paired
variable {Ω V Y : Type} {H : MeasurableSpace V} {D : MeasurableSpace Y}
  [m : MeasurableSpace Ω] [StandardBorelSpace Ω] [r : MeasurableSpace V]
  [l : MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure V} {ζ : Measure Y}
  {p q : Ω → V} {i : V → Y} {d : V → ℕ → Bool} {u : Y → ℕ → Bool}

/-- Two copies of one parameter law that meet in a common coordinate.
The conditional law of the code of either copy is a single kernel k.
The fibre witnesses apply even to a nonmeasurable conclusion. -/
theorem paired_draws (hp : MeasurePreserving p μ ν) (hq : MeasurePreserving q μ ν)
    (hi : MeasurePreserving i ν ζ) (hr : D.comap i ≤ H) (same : i ∘ p = i ∘ q)
    (ind : Stable μ (H.comap q) (H.comap p) (D.comap (i ∘ q)))
    (hd : FactorCode ν H d) (hu : FactorCode ζ D u) :
    ∃ (k : Kernel (ℕ → Bool) (ℕ → Bool)) (_ : IsMarkovKernel k),
      ν.map d = k ∘ₘ ζ.map u ∧
      ∀ good : Ω → Prop, (∀ᵐ x ∂μ, good x) →
        ∀ᵐ t ∂ζ.map u, ∀ᵐ a ∂k t, ∀ᵐ b ∂k t,
          ∃ x, u (i (q x)) = t ∧ d (p x) = a ∧ d (q x) = b ∧ good x := by
  have hp' := hd.pull_code hp
  have hq' := hd.pull_code hq
  have hr' : D.comap (i ∘ q) ≤ H.comap p := by
    rw [← same,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr
  have hu' := hu.pull_code (hi.comp hq)
  have md := hd.measurable.mono hd.le le_rfl
  have mu := hu.measurable.mono hu.le le_rfl
  have mq := hq'.measurable.mono hq'.le le_rfl
  have law := hu'.given_of_stable hp'.le hr' mq
    (fun s hs => ind s (hq'.measurable.comap_le s hs))
  have pair : μ.map (d ∘ p) = μ.map (d ∘ q) := by
    rw [← Measure.map_map md hp.measurable,← Measure.map_map md hq.measurable,hp.map_eq,hq.map_eq]
  have col : μ.map (d ∘ q) = ν.map d := by rw [← Measure.map_map md hq.measurable,hq.map_eq]
  have base : μ.map (u ∘ i ∘ q) = ζ.map u := by
    rw [← Measure.map_map mu (hi.comp hq).measurable,(hi.comp hq).map_eq]
  obtain ⟨e,me,read⟩ := hd.read_code (hu.measurable.comp
    (show Measurable[H,D] i from Measurable.of_comap_le hr))
  have ep : ∀ᵐ x ∂μ, (u ∘ i ∘ q) x = e ((d ∘ p) x) := by
    rw [← same]
    exact hp.quasiMeasurePreserving.ae read
  have eq : ∀ᵐ x ∂μ, (u ∘ i ∘ q) x = e ((d ∘ q) x) :=
    hq.quasiMeasurePreserving.ae read
  refine ⟨(μ.map fun x => ((u ∘ i ∘ q) x,(d ∘ q) x)).condKernel,inferInstance,?_,?_⟩
  · rw [← col,← base]
    exact law.marginal hp'.le mq
  · intro good hg
    rw [← base]
    exact law.diagonal hp'.le hp'.measurable mq me ep eq pair hg

end Paired
end Dynamics.JointRotation.Join
