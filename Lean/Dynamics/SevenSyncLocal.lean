import Dynamics.SevenSyncWitness

/-! # A pointwise dictionary at almost every fixed local parameter

The witness here may depend on both codes. Only its list of exact lines
will be used to prove the group laws, so no selection of these witnesses
is needed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}

def listed (D : N → Set U) (E : N → I → U → Set Q) (t : U) (b : Q) (i : I) :
    Option N → Prop
  | none => True
  | some n => t ∈ D n ∧ b ∈ E n i t

structure LocalSystem (ρ : Measure Q) (κ : Kernel U Y) (L : N → Y → ℂ)
    (D : N → Set U) (E : N → I → U → Set Q) (t : U) : Prop where
  inhabited : Nonempty I
  unit : ∀ n y, ‖symbol L n y‖ = 1
  orth : ∀ n m, t ∈ domain D n → t ∈ domain D m →
    (∫ y, ⟪symbol L n y,symbol L m y⟫_ℂ ∂κ t) = if n = m then 1 else 0
  realize : ∀ i, ∀ᵐ b ∂ρ, ∃ σ : Measure (I → Y), ∀ f,
    Appears σ i (κ t) f ↔ ∃ n, listed D E t b i n ∧ LineEq (κ t) f (symbol L n)

theorem FixedBase.local_system (h : FixedBase ν ρ κ ξ e K π L D W E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
    [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q] :
    ∀ᵐ t ∂ν, LocalSystem ρ κ L D E t := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.card)
  have eq (m) : symbol L m = withOne I L r m := by cases m <;> rfl
  have w := ae_all_iff.mpr fun i => h.local_global_witness i (h.cover.and h.appear)
  filter_upwards [w,h.orth.laws] with t ht ho
  refine ⟨⟨r⟩,?_,?_,?_⟩
  · rintro (_|n) y
    · exact norm_one
    · exact h.unit n y
  · intro n m hn hm
    rw [eq n,eq m]
    exact ho r n m hn hm
  intro i
  filter_upwards [ht i] with b hb
  obtain ⟨q,rfl,⟨cov,appear⟩,occ⟩ := hb
  refine ⟨ξ q,fun f => ?_⟩
  constructor
  · rintro ⟨χ,hχ,he⟩
    rcases cov χ hχ i with hc | ⟨m,dm,lm⟩
    · exact ⟨none,trivial,he.trans hc⟩
    · have mem := (appear i m).mpr ⟨dm,χ,hχ,lm.symm⟩
      exact ⟨some m,(occ m).mp mem,he.trans lm⟩
  · rintro ⟨_|m,hm,em⟩
    · exact ⟨fun _ _ => 1,⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,em⟩
    obtain ⟨χ,hχ,he⟩ := ((appear i m).mp ((occ m).mpr hm)).2
    exact ⟨χ,hχ,em.trans he⟩

variable {t : U} {A : Set Q}

omit [MeasurableSpace U] [Fintype I] in
theorem eligible_domain {n : Option N} (hn : eligible ρ D E A t n) :
    t ∈ domain D n := by
  cases n with
  | none => trivial
  | some _ => exact hn.1

omit [MeasurableSpace U] [MeasurableSpace Q] [Fintype I] in
theorem listed_domain {n : Option N} {b : Q} {i : I} (hn : listed D E t b i n) :
    t ∈ domain D n := by
  cases n with
  | none => trivial
  | some _ => exact hn.1

omit [MeasurableSpace U] [Fintype I] in
theorem eligible_listed_iff {n : Option N} (pos : 0 < ρ A) (ex : Nonempty I) :
    eligible ρ D E A t n ↔ ∀ i, ∀ᵐ b ∂ρ, b ∈ A → listed D E t b i n := by
  cases n with
  | none => exact ⟨fun _ _ => ae_of_all _ fun _ _ => trivial,fun _ => trivial⟩
  | some n =>
    constructor
    · intro h i
      filter_upwards [h.2 i] with b hb hA
      exact ⟨h.1,hb hA⟩
    · intro h
      obtain ⟨b,hb,hb'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
        (ae_restrict_of_ae (h ex.some))
      exact ⟨(hb' hb).1,fun i => (h i).mono fun _ step hx => (step hx).2⟩

end Dynamics.JointRotation.Join.Profiles
