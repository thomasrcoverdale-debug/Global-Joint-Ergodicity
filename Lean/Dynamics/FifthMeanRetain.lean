import Dynamics.FifthMeanArray

/-! # Changing the index set to the retained slots

Ordered arrays are initially indexed by the full layout. The proper
product laws are needed for the finite type of a minimal failure.
The distinguished word used to drop the global coordinate is fixed
once, independently of the restricted plane.
-/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse

theorem ProductLaw.reindex {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [Fintype J] {P : MeasurableSpace Ω} {R Q : I → MeasurableSpace Ω}
    (h : ProductLaw μ P R Q) (e : J ≃ I) :
    ProductLaw μ P (fun j => R (e j)) (fun j => Q (e j)) := by
  intro F hm hb
  let G := fun i => F (e.symm i)
  have mg (i) : StronglyMeasurable[R i] (G i) := by
    simpa only [e.apply_symm_apply] using hm (e.symm i)
  have prod₁ : (∏ j, F j) = ∏ i, G i :=
    Fintype.prod_equiv e _ _ fun _ => by simp [G]
  have prod₂ : (∏ j, μ[F j|Q (e j)]) = ∏ i, μ[G i|Q i] :=
    Fintype.prod_equiv e _ _ fun _ => by simp [G]
  rw [prod₁, prod₂]
  exact h G mg (fun i => hb (e.symm i))

end Dynamics.JointRotation.Join.Saturation.Inverse

namespace Dynamics.JointRotation.Join.Ordered
open Saturation Saturation.Inverse Saturation.Inverse.Relative
set_option maxHeartbeats 1000000
variable {ι K I : Type} [Fintype ι]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {d : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

/-- The common global is supplied independently of the finite subset of planes. -/
def prior (j₀ : Slots ι) : MeasurableSpace (State ι K (d+1)) :=
  (globals _ _).comap (plane (K := K) (d := d) j₀ j₀)

def OnPlanes (σ : Measure (Label ι K (d+1))) (τ : Measure (Label ι K d))
    (S : Equiv.Perm K) (a : I → Slots ι) (j₀ : Slots ι) [Fintype I] : Prop :=
  let R := fun j => (stateField (ι := ι) (K := K) d).comap (plane j₀ (a j))
  ProductLaw (initial σ) (prior j₀) R (fun _ => prior j₀) ∧
  ProductLaw (initial σ) (parameters σ S) R
    (fun j => (parameters τ S).comap (plane j₀ (a j)))

theorem BothProducts.retained [Fintype I] {σ : Measure (Label ι K (d+1))}
    {τ : Measure (Label ι K d)} {S : Equiv.Perm K} {s : Finset (Slots ι)}
    {j₀ : Slots ι} (h : ∀ t : Finset (Slots ι), t ⊂ s → BothProducts σ τ S t j₀)
    (a : I → Slots ι) (inj : Function.Injective a) (inside : ∀ i, a i ∈ s)
    (miss : ∃ j ∈ s, ∀ i, a i ≠ j) : OnPlanes σ τ S a j₀ := by
  let t := univ.image a
  have sub : t ⊂ s := by
    refine ⟨fun j hj => ?_, fun h' => ?_⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact inside i
    · obtain ⟨j,hj,hne⟩ := miss
      obtain ⟨i,_,he⟩ := mem_image.mp (h' hj)
      exact hne i he
  let b : I → t := fun i => ⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective b := by
    refine ⟨fun i j he => inj (congrArg Subtype.val he), ?_⟩
    intro j
    obtain ⟨i,_,he⟩ := mem_image.mp j.property
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective b bij
  obtain ⟨first, second⟩ := h t sub
  refine ⟨?_, second.reindex e⟩
  simp only [prior, globals, MeasurableSpace.comap_comp] at first ⊢
  exact first.reindex e

theorem BothProducts.subfamily {σ : Measure (Label ι K (d+1))}
    {τ : Measure (Label ι K d)} {S : Equiv.Perm K} {s : Finset (Slots ι)}
    {j₀ : Slots ι} (h : ∀ t : Finset (Slots ι), t ⊂ s → BothProducts σ τ S t j₀)
    (J : Finset s) (proper : ∃ j, j ∉ J) :
    OnPlanes σ τ S (fun j : J => j.val.val) j₀ := by
  refine BothProducts.retained h _ (fun _ _ he => Subtype.ext (Subtype.ext he))
    (fun i => i.val.property) ?_
  obtain ⟨j,hj⟩ := proper
  exact ⟨j,j.property,fun i he => hj ((show i.val = j from Subtype.ext he) ▸ i.property)⟩

end Dynamics.JointRotation.Join.Ordered

namespace Dynamics.JointRotation.Join.Saturation.Inverse

/-- Push a conditional product through an observation when the pulled
back fields give the corresponding conditional product upstairs. -/
theorem ProductLaw.descend {Ω Y J : Type} [m : MeasurableSpace Ω] {P : MeasurableSpace Y}
    [r : MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Y} [IsProbabilityMeasure ν] [Fintype J]
    {R Q : J → MeasurableSpace Y}
    {p : Ω → Y} (hp : MeasurePreserving p μ ν) (p₀ : P ≤ r)
    (hr : ∀ j, R j ≤ r) (hq : ∀ j, Q j ≤ r)
    (law : ProductLaw μ (P.comap p) (fun j => (R j).comap p) (fun j => (Q j).comap p)) :
    ProductLaw ν P R Q := by
  let B : Level := {X := Y, m := r, μ := ν, H := P, sub := p₀}
  intro F hm hb
  have mb (j) := (hm j).mono (hr j)
  have int (j) : Integrable (F j) ν := by
    obtain ⟨C,hC⟩ := hb j
    exact (integrable_const C).mono' (mb j).aestronglyMeasurable hC
  have ip : Integrable (∏ j, F j) ν := by
    choose C hC using hb
    refine (integrable_const (∏ j, C j)).mono'
      (Finset.stronglyMeasurable_prod' _ (fun i _ => mb i)).aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hC] with y hy
    rw [Finset.prod_apply,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hy i)
  have hm₁ : StronglyMeasurable[r] ν[∏ j, F j|P] := stronglyMeasurable_condExp.mono p₀
  have hm₂ : StronglyMeasurable[r] (∏ j, ν[F j|Q j]) :=
    Finset.stronglyMeasurable_prod' _ (fun j _ => stronglyMeasurable_condExp.mono (hq j))
  have key : (ν[∏ j, F j|P]) ∘ p =ᵐ[μ] (∏ j, ν[F j|Q j]) ∘ p := by
    have t := law (fun j => F j ∘ p)
      (fun j => (hm j).comp_measurable (Measurable.of_comap_le le_rfl))
      (fun j => (hb j).imp (fun _ h => hp.quasiMeasurePreserving.tendsto_ae.eventually h))
    rw [show (∏ j, F j ∘ p) = (∏ j, F j) ∘ p from
      funext fun x => by simp only [Function.comp_apply, Finset.prod_apply]] at t
    refine (transfer_ce (B := B) hp p₀ ip).symm.trans (t.trans ?_)
    have each (j) : μ[F j ∘ p|(Q j).comap p] =ᵐ[μ] ν[F j|Q j] ∘ p :=
      transfer_ce (B := B) hp (hq j) (int j)
    filter_upwards [ae_all_iff.mpr each] with x hx
    simp only [Finset.prod_apply, hx, Function.comp_apply]
  exact (ae_map_iff hp.measurable.aemeasurable (hm₁.measurableSet_eq_fun hm₂) |>.mpr key
    |>.filter_mono (le_of_eq (congrArg ae hp.map_eq.symm)))

end Dynamics.JointRotation.Join.Saturation.Inverse
