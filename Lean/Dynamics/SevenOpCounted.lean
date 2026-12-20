import Dynamics.SevenOpLabels

/-! # A name law on the original probability space
The probability space of globals and local choices carries all label
identities at once. No operator hypothesis is needed in this reduction. -/
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.Joint.Support
open scoped Dynamics.JointRotation.Plane.Strong
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 240000

variable {X N Q B I Γ : Type} [MeasurableSpace X] [MeasurableSpace N] [MeasurableSpace Q]
  [MeasurableSpace B] [Countable N] [MeasurableSingletonClass N]
  [StandardBorelSpace X] [StandardBorelSpace Q] [Nonempty Q]
  {D : N → Set X} {ν : Measure X} [IsProbabilityMeasure ν]
  {π : Kernel B Q} [IsMarkovKernel π] {x : I → Q → X} {Y : I → Q × N → X × N}
  {μ : Measure B} [IsProbabilityMeasure μ] [Countable I] [Countable Γ] [AddCommGroup Γ]
  {σ : Γ → X × N → X × N} {rev : I → I}

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

abbrev Space (ν : Measure X) (D : N → Set X) := Lp ℂ 2 (law ν D)

def Shifted (ν : Measure X) [IsProbabilityMeasure ν] (D : N → Set X)
    [MeasurableSpace (Space ν D)] (μ : Measure B) (π : Kernel B Q)
    (x : I → Q → X) (Y : I → Q × N → X × N) (σ : Γ → X × N → X × N) : Prop :=
  ∃ (w : X × N → Space ν D) (U : I → B → Space ν D ≃ₗᵢ[ℂ] Space ν D)
    (V : Γ → Space ν D ≃ₗᵢ[ℂ] Space ν D), Measurable w ∧
    (∀ i, Measurable (U i)) ∧
    (∀ i j t s, Function.Commute (U i t) (U j s)) ∧
    (∀ g i t, Function.Commute (V g) (U i t)) ∧
    (∀ v, V 0 v = v) ∧ (∀ g k v, V (g+k) v = V g (V k v)) ∧
    (∃ h : Space ν D → ℝ, Continuous h ∧ ∀ᵐ u ∂ν,
      (∀ a, 0 < h (w (lab D u a))) ∧ Summable (fun a => (h (w (lab D u a))) ^ 2) ∧
      ∀ j, {i | w (lab D u i) = w (lab D u j)}.Finite ∧
        ∃ r > (0:ℝ), ∀ i, dist (w (lab D u i)) (w (lab D u j)) < r →
          w (lab D u i) = w (lab D u j)) ∧
    (∀ᵐ z ∂μ ⊗ₘ π, ∀ i n, x i z.2 ∈ D n →
       w (Y i (z.2,n)) = U i z.1 (w (x i z.2,n))) ∧
    ∀ᵐ u ∂ν, ∀ n, u ∈ D n → ∀ g, w (σ g (u,n)) = V g (w (u,n))

theorem transitions [MeasurableSpace (Space ν D)] [BorelSpace (Space ν D)]
    (md : ∀ n, MeasurableSet (D n)) (mx : ∀ i, Measurable (x i))
    (mY : ∀ i, Measurable (Y i))
    (hx : ∀ i, ∀ᵐ b ∂μ, MeasurePreserving (x i) (π b) ν)
    (e : Edges (law ν D) μ (fun i => globalMove π (mx i) (mY i)) rev)
    (i₀ : I) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (bound : ∀ᵐ z ∂law ν D,
      (meanKernel μ (globalMove π (mx i₀) (mY i₀)) z).map Prod.fst ≤ c • ν)
    (pres : ∀ g, MeasurePreserving (σ g) (law ν D) (law ν D))
    (zero : ∀ᵐ z ∂law ν D, σ 0 z = z)
    (add : ∀ i j, ∀ᵐ z ∂law ν D, σ (i+j) z = σ i (σ j z))
    (equiv : ∀ g, ∀ᵐ b ∂μ, ∀ i,
      (law ν D ⊗ₘ atGlobal (globalMove π (mx i) (mY i)) b).map (Prod.map (σ g) (σ g))
      = law ν D ⊗ₘ atGlobal (globalMove π (mx i) (mY i)) b) :
    Shifted ν D μ π x Y σ := by
  have st := mean_stat (e.stat.mono fun _ ht => ht i₀)
  have hs := supported ν md
  rw [← st] at hs
  have dom := rows_dominated md ((Measure.ae_ae_of_ae_comp hs).and bound)
  obtain ⟨w,U,V,mw,mu,cu,cv,z,a,coord,step,act⟩ :=
    e.names i₀ hc dom (mixture ν md) (Eventually.of_forall (row md)) pres zero add equiv
  refine ⟨w,U,V,mw,mu,cu,cv,z,a,coord,?_,all_labels md act⟩
  exact ae_all_iff.mpr fun i =>
    transport_labels md (mx i) (mY i) (hx i) mw (mu i) (step.mono fun _ ht => ht i)

end Dynamics.Joint.Strip.Labels.Counted
