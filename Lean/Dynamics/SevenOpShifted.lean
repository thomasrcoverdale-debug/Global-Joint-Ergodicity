import Dynamics.SevenOpTransverse
import Dynamics.SevenGridReverse

/-! # Isolated names and measurable commuting shifts for matched profiles -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 2400

variable {U Q Y I N Ω R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace R] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

variable {Γ : Type} [AddCommGroup Γ] [Countable Γ] {σ : Γ → U × Option N → U × Option N}
    [IsMarkovKernel κ] [IsProbabilityMeasure ν]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    {C : Q → R} {μ : Measure Q} [IsProbabilityMeasure μ]

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem shifted [MeasurableSpace (Counted.Space ν (domains ρ D E A))]
    [BorelSpace (Counted.Space ν (domains ρ D E A))]
    (part : ProfilePartition ν ρ D E S P)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (change : μ ≤ c • ρ) (supp : ∀ᵐ b ∂μ, b ∈ A)
    (mC : Measurable C)
    (code : ∀ a d, ∃ F : R × Option N → U × Option N, Measurable F ∧
      ∀ r n, target ρ ξ e L D E A a d (r,n) = F (C r,n))
    {p q : I → Ω → Q}
    (grid : ∀ᵐ b ∂ρ, b ∈ A → ∀ᵐ t ∂ρ, t ∈ A → GridLaw ξ h.meas mC p q (π t) (π b))
    (action : let M := Counted.law ν (domains ρ D E A)
      (∀ g, MeasurePreserving (σ g) M M) ∧ (∀ᵐ z ∂M, σ 0 z = z) ∧
      ∀ g k, ∀ᵐ z ∂M, σ (g+k) z = σ g (σ k z))
    (equiv : ∀ g, ∀ᵐ b ∂ρ, b ∈ A → ∀ i j,
      (Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b).map
        (Prod.map (σ g) (σ g)) =
      Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b) :
    Counted.Shifted ν (domains ρ D E A) μ π
      (fun ij : {ij : I × I // ij.1 ≠ ij.2} => e ij.val.1)
      (fun ij => target ρ ξ e L D E A ij.val.1 ij.val.2) σ := by
  let J := {ij : I × I // ij.1 ≠ ij.2}
  let rev (ij : J) : J := ⟨ij.val.swap,ij.property.symm⟩
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.card; omega)
  obtain ⟨i₀,j₀,ne⟩ := exists_pair_ne I
  have sub : ae μ ≤ ae ρ := le_trans (ae_mono change) (Measure.ae_smul_measure_le c)
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  refine Counted.transitions (rev := rev) md (fun ij => h.meas ij.val.1)
    (fun ij => h.target_meas ha ij.val.1 ij.val.2)
    (fun ij => (h.side.filter_mono sub).mono fun _ hb => hb ij.val.1)
    ⟨?_,?_⟩ ⟨(i₀,j₀),ne⟩ hc (h.step_bound ha change i₀ j₀ ne)
    action.1 action.2.1 action.2.2 ?_
  · filter_upwards [(h.step_reverse ha part).filter_mono sub,supp] with b hb ba ij
    exact hb ba ij.val.1 ij.val.2
  · intro ij ad
    obtain ⟨F,mF,proj⟩ := code ad.val.1 ad.val.2
    filter_upwards [grid.filter_mono sub,h.side.filter_mono sub,supp,
      (h.reindex_at_rev part A mC p q).filter_mono sub] with b gridb hb ba rb
    filter_upwards [(gridb ba).filter_mono sub,h.side.filter_mono sub,supp,
      (rb ba).filter_mono sub] with t gridt ht ta rt
    obtain ⟨η,hp,hq,full,triple⟩ := rt ta (gridt ta)
    exact h.step_transverse ha p q ht hb hp (fun i => (hq i).measurable) full
      ad.val.1 ad.val.2 ij.val.1 ij.val.2 mC mF proj (triple _ _ _ ij.property)
  · intro g
    filter_upwards [(equiv g).filter_mono sub,supp] with b hb ba ij
    exact hb ba ij.val.1 ij.val.2

end Dynamics.JointRotation.Join.Profiles.FixedBase
