import Dynamics.ThirdRetained
import Dynamics.NextProjection

/-! A sufficient fibre criterion for the retained coordinates. Only
products with positive mean norm need a cover. Each selected line is
then genuinely nonconstant on a positive set of fibres. -/
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 950000
variable {I J B K Y U Q Z ι : Type} [Fintype I] [Fintype ι] [MeasurableSpace K]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Z]
  [MeasurableSpace B] [Countable J]
  {η : Measure Y} [IsProbabilityMeasure η] {ν : Measure U} {κ : Kernel U Y} {u : Y → U}
  [IsMarkovKernel κ] {μ : Measure K} [IsProbabilityMeasure μ] {x : Y → K}
  {π : Measure Q} {P : J → Set B} {b : B} {τ : Measure B}
  {k : ProbabilityMeasure (I → K)} {γ : ProbabilityMeasure (I → Y)}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {χ : I → J → Y → ℂ} {f : I → K → ℂ}
  {T : PairTimes ι → I → Y → Y} {g : PairTimes ι → ProbabilityMeasure (I → K)}
  {ρ : ℕ → Times ι → ℝ} {δ : Measure Z} {d : K → Z}

theorem FibreResponse.retained (localTest : FibreResponse π ξ e κ x χ P b)
    (hx : MeasurePreserving x η μ) (hT : ∀ a i, MeasurePreserving (T a i) η η)
    (layouts : ∀ a, MeasurePreserving (fun y i => x (T a i y)) η (g a).toMeasure)
    (hs : Sides η γ)
    (lift : MeasurePreserving (fun y i => x (y i)) γ.toMeasure k.toMeasure)
    (ht : SlotEvents γ x) (decomp : η = κ ∘ₘ ν) (mixture : γ.toMeasure = ξ ∘ₘ π)
    (hu : Measurable u) (read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t)
    (he : ∀ i, MeasurePreserving (e i) π ν) (hχ : ∀ i j, BM (χ i j))
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂ν, (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂κ t) = 0)
    (normal : ∀ i j, b ∈ P j → ∀ᵐ t ∂ν, (∀ᵐ y ∂κ t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂κ t) = 1)
    (hd : MeasurePreserving d μ δ)
    (hdx : Measurable[MeasurableSpace.comap u inferInstance,MeasurableSpace.comap d inferInstance] x)
    (stable : Stable η (MeasurableSpace.comap x inferInstance)
      (MeasurableSpace.comap u inferInstance) (MeasurableSpace.comap (d ∘ x) inferInstance))
    (ident : ∀ i, ∃ j, b ∈ P j ∧ χ i j = fun _ => 1)
    (hf : ∀ i, BM (f i)) (hn : tensorValue f k ≠ 0)
    (hc : ∀ i, μ[f i|MeasurableSpace.comap d inferInstance] =ᵐ[μ] 0)
    (rob : RobustProfiles τ P b)
    (cover : ∀ a : I → K → ℂ, (∀ i, BM (a i)) → tensorValue a k ≠ 0 →
      (∀ i, μ[a i|MeasurableSpace.comap d inferInstance] =ᵐ[μ] 0) →
      ∀ (E : Finset J) (w : I → J), (∀ j ∈ E, b ∈ P j) →
        0 < τ {z | ∀ j ∈ E, z ∈ P j} → (∀ i, w i ∈ E) →
        (∀ i, ∃ᶠ t in ae ν, lineCoefficient κ (χ i (w i)) (a i ∘ x) t ≠ 0 ∧
          ¬ ∃ c : ℂ, ∀ᵐ y ∂κ t, χ i (w i) y = c) →
        let H := fun s => ∫ y, ∏ i, lineProjection κ u (χ i (w i)) (a i ∘ x) (T s i y) ∂η
        Joint.Strip.Positive (fun n => Joint.Strip.mean (twice (ρ n)) (fun s => ‖H s‖)) →
        CountablePieces H ∨ ∀ ε > 0, StateCover H ε) : LocalTerms ρ g k := by
  obtain ⟨a,ba,na,ca,hψ,span⟩ := localTest.profiles hx hs lift ht decomp mixture
    hu read he hχ orth normal hd.measurable.comap_le hdx (fun _ => True)
    (fun i _ => ident i) hf hn (fun i _ => hc i)
  refine ⟨B,J,inferInstance,τ,P,b,a,Y,inferInstance,η,inferInstance,x,T,
    fun i j => lineProjection κ u (χ i j) (a i ∘ x),rob,ba,na,hx.measurable,hT,layouts,
    hψ,fun i => (span i).slotApprox (hψ i),?_⟩
  intro E w hE hp hw H pos ε hε
  have active (i) : ∃ᶠ t in ae ν, lineCoefficient κ (χ i (w i)) (a i ∘ x) t ≠ 0 ∧
      ¬ ∃ c : ℂ, ∀ᵐ y ∂κ t, χ i (w i) y = c := by
    obtain ⟨ma,C,hC,bnd⟩ := ba i
    have ml : MemLp (a i) 2 μ := MemLp.of_bound ma.aestronglyMeasurable C (ae_of_all _ bnd)
    exact positive_marked_term (χ := fun l => χ l (w l)) (f := fun l => a l ∘ x)
      (q := fun n => twice (ρ n)) decomp hu read hT pos i (hχ i _)
      ⟨ma.comp hx.measurable,C,hC,fun _ => bnd _⟩
      (centered_identity_coefficient hx hd hu decomp read stable ml (ca i trivial))
  rcases cover a ba na (fun i => ca i trivial) E w hE hp hw active pos with c|c
  · exact c.score hε
  · exact (c ε hε).score

end Dynamics.JointRotation.Join
