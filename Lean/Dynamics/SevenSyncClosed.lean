import Dynamics.SevenSyncLocal

/-! # Closure on every positive global event
A jointly valid symbol has a locally unique representative. A witness
from one global in the event identifies the representative, and at all
other typical globals uniqueness identifies the same index. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.LocalSystem
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ] {L : N → Y → ℂ} {D : N → Set U}
  {E : N → I → U → Set Q} {A : Set Q} {t : U} (h : LocalSystem ρ κ L D E t)
include h

theorem unique {n m : Option N} (hn : t ∈ domain D n) (hm : t ∈ domain D m)
    (eq : LineEq (κ t) (symbol L n) (symbol L m)) : n = m := by
  by_contra ne
  have orth := h.orth n m hn hm
  rw [if_neg ne] at orth
  exact eq.overlap (h.unit n) orth

theorem represented (pos : 0 < ρ A) {f : Y → ℂ}
    (ha : ∀ i, ∀ᵐ b ∂ρ, b ∈ A →
      ∃ n, listed D E t b i n ∧ LineEq (κ t) f (symbol L n)) :
    ∃ n, eligible ρ D E A t n ∧ LineEq (κ t) f (symbol L n) := by
  obtain ⟨b,hb,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae (ha h.inhabited.some))
  obtain ⟨n,hn,eq⟩ := hh hb
  refine ⟨n,(eligible_listed_iff pos h.inhabited).mpr ?_,eq⟩
  intro i
  filter_upwards [ha i] with c hc ac
  obtain ⟨m,hm,em⟩ := hc ac
  exact (h.unique (listed_domain hm) (listed_domain hn) (em.symm.trans eq)) ▸ hm

theorem mul_closed (pos : 0 < ρ A) {n m : Option N}
    (hn : eligible ρ D E A t n) (hm : eligible ρ D E A t m) :
    ∃ k, eligible ρ D E A t k ∧
      LineEq (κ t) (fun y => symbol L n y * symbol L m y) (symbol L k) := by
  apply h.represented pos
  intro i
  filter_upwards [h.realize i,(eligible_listed_iff pos h.inhabited).mp hn i,
    (eligible_listed_iff pos h.inhabited).mp hm i] with b hb ln lm ab
  obtain ⟨σ,hs⟩ := hb
  obtain ⟨a,ha,ea⟩ := (hs (symbol L n)).mpr ⟨n,ln ab,LineEq.refl⟩
  obtain ⟨c,hc,ec⟩ := (hs (symbol L m)).mpr ⟨m,lm ab,LineEq.refl⟩
  exact (hs _).mp ⟨_,ha.mul hc,ea.mul ec⟩

theorem star_closed (pos : 0 < ρ A) {n : Option N}
    (hn : eligible ρ D E A t n) :
    ∃ k, eligible ρ D E A t k ∧
      LineEq (κ t) (fun y => conj (symbol L n y)) (symbol L k) := by
  apply h.represented pos
  intro i
  filter_upwards [h.realize i,(eligible_listed_iff pos h.inhabited).mp hn i] with b hb ln ab
  obtain ⟨σ,hs⟩ := hb
  obtain ⟨a,ha,ea⟩ := (hs (symbol L n)).mpr ⟨n,ln ab,LineEq.refl⟩
  exact (hs _).mp ⟨_,ha.star,ea.star⟩

end Dynamics.JointRotation.Join.Profiles.LocalSystem
