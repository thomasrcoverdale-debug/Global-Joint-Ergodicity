import Dynamics.SevenCommonSetting

/-! # Measurable exhaustive enumeration of the actual names

At a given parameter a candidate yields the zero label if it fails
eligibility. The decoder has a left inverse, hence this enumeration
hits every label, including at exceptional parameters. -/
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.GroupField
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q] [MeasurableSpace Y]
    [Fintype I] {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
    {L : N → Y → ℂ} {D : N → Set U} {E : N → I → U → Set Q}
    {A : Set Q} {pos : 0 < ρ A} (b : GroupField ν ρ κ L D E A pos)
    {J H Z : Type} {t : U}

def label (t : U) (n : Option N) : (b.fibre t).G :=
  if h : eligible ρ D E A t n then (b.fibre t).encode ⟨n,h⟩ else 0

theorem exhaustive (t : U) : Function.Surjective (b.label t) := by
  intro l
  refine ⟨((b.fibre t).decode l).val,?_⟩
  unfold label
  rw [dif_pos ((b.fibre t).decode l).property]
  exact (b.fibre t).left l

theorem decode_label (t : U) (n : Option N) :
    ((b.fibre t).decode (b.label t n)).val =
      if t ∈ b.core ∧ eligible ρ D E A t n then n else none := by
  by_cases ht : t ∈ b.core
  · by_cases el : eligible ρ D E A t n
    · rw [if_pos ⟨ht,el⟩,label,dif_pos el,b.right ht]
    · rw [if_neg (fun h => el h.2),label,dif_neg el,(b.fibre t).zero]
  · rw [if_neg (fun h => ht h.1),b.off t ht]

section
variable (name : U → Option N → H)

theorem summability (f : H → ℝ)
    (hp : ∀ l : Fibre ρ D E A t, 0 < f (name t l.val))
    (hs : Summable (fun l : Fibre ρ D E A t => (f (name t l.val)) ^ 2)) :
    (∀ l, 0 < f (b.names name t l)) ∧ Summable (fun l => (f (b.names name t l)) ^ 2) :=
  ⟨fun l => hp ((b.fibre t).decode l), hs.comp_injective (b.fibre t).left.injective⟩

end

variable [MetricSpace H] [AddCommGroup Z] [AddAction Z H] [Nonempty H] [IsIsometricVAdd Z H]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q} [Nonempty I]
    (part : ProfilePartition ν ρ D E S P) (name : U → Option N → H)
    (i : J) (T : J → ℤ → U → U) (shift : J → ℤ →+ Z)
    (v : J → Option (N × S)) (inc : ∀ j, A ≤ᵐ[ρ] commonDomain N P (v j))
    {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
    {π : Kernel Q Q} {W : I → N → Set Q} [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

theorem enumeration [Countable N] [SFinite ρ] (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (hm : ∀ n, Measurable (fun t => name t n)) :
    let d := b.setting part name i T shift v inc
    ∃ a : ∀ t, ℕ → d.I t, (∀ t, Function.Surjective (a t)) ∧
      (∀ j c, Measurable (fun t => dist (d.b j t) c)) ∧
      (∀ j n, Measurable (fun t => dist (d.name t (a t n)) (d.b j t))) := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (Option N)
  have pick (j : J) : Measurable (fun t => name t (part.pick (v j) (inc j) t).val) := by
    simp_rw [part.pick_val]
    have eq (t : U) :
        name t (if t ∈ commonLocal ρ D E S (v j) then (v j).map Prod.fst else none) =
          if t ∈ commonLocal ρ D E S (v j) then name t ((v j).map Prod.fst) else name t none :=
      apply_ite (name t) _ _ _
    simp_rw [eq]
    exact Measurable.ite (part.local_measurable (v j)) (hm _) (hm _)
  have line (n : Option N) : Measurable (fun t => b.names name t (b.label t n)) := by
    simp_rw [names,b.decode_label]
    have eq (t : U) :
        name t (if t ∈ b.core ∧ eligible ρ D E A t n then n else none) =
          if t ∈ b.core ∧ eligible ρ D E A t n then name t n else name t none :=
      apply_ite (name t) _ _ _
    simp_rw [eq]
    exact Measurable.ite (b.meas.inter (eligible_measurable h.sets h.dom ha n)) (hm n) (hm none)
  exact ⟨fun t => b.label t ∘ r,fun t => (b.exhaustive t).comp hr,
    fun j _ => (pick j).dist measurable_const, fun j n => (line (r n)).dist (pick j)⟩

end Dynamics.JointRotation.Join.Profiles.GroupField
