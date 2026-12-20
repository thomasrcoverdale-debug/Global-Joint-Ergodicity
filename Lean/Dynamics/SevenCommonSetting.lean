import Dynamics.SevenCommonBundle

/-! # The actual setting of the transport criterion

Its geometric fields are initialized with the empty torus and constant
values. The return criterion constructs the geometry after choosing the
coefficient. The names, actions, labels and marked index here are real. -/
open MeasureTheory ProbabilityTheory Filter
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
    {J H Z : Type} {t s : U}

def names (name : U → Option N → H) (t : U) (l : (b.fibre t).G) : H :=
  name t ((b.fibre t).decode l).val

def rep (t : U) (l : (b.fibre t).G) : Y → ℂ := symbol L ((b.fibre t).decode l).val

theorem lift (ht : t ∈ b.core) (hs : s ∈ b.core)
    (g : LocalSystem ρ κ L D E t) (g' : LocalSystem ρ κ L D E s) :
    letI := g.group pos
    letI := g'.group pos
    ∀ a : Fibre ρ D E A t ≃+ Fibre ρ D E A s, ∃ e : (b.fibre t).G ≃+ (b.fibre s).G, ∀ l,
      (b.fibre s).decode (e l) = a ((b.fibre t).decode l) := by
  letI := g.group pos
  letI := g'.group pos
  intro a
  obtain ⟨i,hi⟩ := b.iso ht g
  obtain ⟨j,hj⟩ := b.iso hs g'
  refine ⟨(i.trans a).trans j.symm,fun l => ?_⟩
  rw [← hj,← hi]
  exact j.apply_symm_apply _

variable [AddCommGroup Z] [AddAction Z H]

theorem carries (name : U → Option N → H) {z : Z}
    (ht : t ∈ b.core) (hs : s ∈ b.core)
    (g : LocalSystem ρ κ L D E t) (g' : LocalSystem ρ κ L D E s) :
    letI := g.group pos
    letI := g'.group pos
    ∀ a : Fibre ρ D E A t ≃+ Fibre ρ D E A s,
      (∀ l, name s (a l).val = z +ᵥ name t l.val) →
      Carries (b.names name t) (b.names name s) z := by
  intro a ha
  obtain ⟨e,he⟩ := b.lift ht hs g g' a
  refine ⟨e,fun l => ?_⟩
  unfold names
  rw [he,ha]

def blank (J : Type) : Coordinates J where
  I _ := Empty
  θ _ _ := 0
  dense _ _ := subset_closure ⟨0,Subsingleton.elim _ _⟩
  d _ := 0
  q _ := 1
  pos _ := by norm_num

variable [MetricSpace H] [Nonempty H] [IsIsometricVAdd Z H]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q} [Nonempty I]
    (part : ProfilePartition ν ρ D E S P) (name : U → Option N → H)
    (i : J) (T : J → ℤ → U → U) (shift : J → ℤ →+ Z)
    (v : J → Option (N × S)) (inc : ∀ j, A ≤ᵐ[ρ] commonDomain N P (v j))

def setting : Setting J U where
  C := blank J
  r _ := 1/8
  hr _ := by norm_num
  hs _ := by norm_num
  i := i
  H := H
  Q := Z
  I t := (b.fibre t).G
  name := b.names name
  T := T
  S := shift
  R _ _ := 0
  b j t := name t (part.pick (v j) (inc j) t).val
  c _ := Classical.arbitrary H
  ε _ := 1
  ep _ := by norm_num
  f _ := 0
  anchor _ := Classical.arbitrary H

end Dynamics.JointRotation.Join.Profiles.GroupField
