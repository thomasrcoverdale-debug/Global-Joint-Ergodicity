import Dynamics.SevenSyncGroup
import Dynamics.SevenCommonEligible

/-! # Realization and uniqueness of all matched row labelings

A labeling uses actual indices, so it belongs to a fixed countable space.
The group of eligible labels is read at the individual slot value.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Plane.Shared
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {t : I → U} {σ : Measure (I → Y)}

def Assignment (ρ : Measure Q) (L : N → Y → ℂ) (D : N → Set U) (E : N → I → U → Set Q)
    (A : Set Q) (t : I → U) (σ : Measure (I → Y)) (w : I → Option N) : Prop :=
  (∀ j, eligible ρ D E A (t j) (w j)) ∧ ExactProduct σ (fun j => symbol L (w j))

structure MatchingRow (ρ : Measure Q) (κ : Kernel U Y) (L : N → Y → ℂ) (D : N → Set U)
    (E : N → I → U → Set Q) (A : Set Q) (t : I → U) (σ : Measure (I → Y)) : Prop where
  system : ∀ i, LocalSystem ρ κ L D E (t i)
  card : 3 ≤ Fintype.card I
  meas : ∀ l, Measurable (symbol L l)
  marg : ∀ i, MeasurePreserving (fun y => y i) σ (κ (t i))
  proper : ∀ d : Finset I, d ≠ Finset.univ →
      σ.map (fun y => fun j : d => y j.val) = Measure.pi (fun j : d => κ (t j.val))
  cover : ∀ χ, ExactProduct σ χ → ∀ i, LineEq (κ (t i)) (χ i) (fun _ => 1) ∨
      ∃ n, t i ∈ D n ∧ LineEq (κ (t i)) (χ i) (L n)
  matched : ∀ i j, i ≠ j → ∀ χ, ExactProduct σ χ → ∀ n m,
      LineEq (κ (t i)) (χ i) (L n) → LineEq (κ (t j)) (χ j) (L m) →
      ∀ a, E n a (t i) =ᵐ[ρ] E m a (t j)
  active : ∀ i n, eligible ρ D E A (t i) n → Appears σ i (κ (t i)) (symbol L n)

theorem FixedBase.matching_rows
    [Countable N] [StandardBorelSpace U] [StandardBorelSpace Q]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
    {S : Set (Set (N × U))} [Countable S] {P : S → Set Q}
    (h : FixedBase ν ρ κ ξ e K π L D W E) (part : ProfilePartition ν ρ D E S P) (A : Set Q) :
    ∀ᵐ b ∂ρ, b ∈ A → ∀ᵐ q ∂π b, MatchingRow ρ κ L D E A (fun j => e j q) (ξ q) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.card)
  have ms (l) : Measurable (symbol L l) := by
    cases l with
    | none => exact measurable_const
    | some n => exact (h.orth.bm r (some n)).1
  filter_upwards [h.side,h.eligible_appearance part A,
    fibre_transfer h.glob (h.proper.and (h.cover.and h.matched))] with b hb ha hr ab
  filter_upwards [ha ab,hr,ae_all_iff.mpr fun i =>
    (hb i).quasiMeasurePreserving.ae h.local_system] with q hq hq' hs
  exact ⟨hs,h.card,ms,hq'.1.1,hq'.1.2,hq'.2.1,hq'.2.2,hq⟩

namespace MatchingRow
variable (r : MatchingRow ρ κ L D E A t σ)
include r

theorem change_phase {χ : I → Y → ℂ} (hx : ExactProduct σ χ) {w : I → Option N}
    (hw : ∀ j, eligible ρ D E A (t j) (w j))
    (eq : ∀ j, LineEq (κ (t j)) (symbol L (w j)) (χ j)) :
    Assignment ρ L D E A t σ w := by
  choose z hz he using eq
  obtain ⟨c,hc,prod⟩ := hx.2.2
  refine ⟨hw,fun j => r.meas _,fun j => (r.system j).unit _,(∏ j, z j)*c,?_,?_⟩
  · simp [norm_mul,norm_prod,hz,hc]
  · filter_upwards [prod,ae_all_iff.mpr fun j =>
      (r.marg j).quasiMeasurePreserving.ae (he j)] with y hy hy'
    have ep (j) : symbol L (w j) (y j) = z j * χ j (y j) := hy' j
    simp_rw [ep,Finset.prod_mul_distrib,hy]

variable [IsMarkovKernel κ] [IsProbabilityMeasure σ]

theorem unique {v w : I → Option N}
    (hv : Assignment ρ L D E A t σ v) (hw : Assignment ρ L D E A t σ w)
    (i : I) (eq : v i = w i) : v = w := by
  rcases hv.2.partners hw.2 r.card r.marg r.proper with h|h
  · have same : LineEq (κ (t i)) (symbol L (v i)) (symbol L (w i)) := by
      rw [eq]; exact LineEq.refl
    exact (same.overlap ((r.system i).unit _) (h i)).elim
  · funext j
    exact (r.system j).unique (eligible_domain (hv.1 j)) (eligible_domain (hw.1 j))
      (LineEq.symm (h j))

theorem complete (i : I) (n : Fibre ρ D E A (t i)) :
    ∃! w : I → Option N, w i = n.val ∧ Assignment ρ L D E A t σ w := by
  suffices ex : ∃ w : I → Option N, w i = n.val ∧ Assignment ρ L D E A t σ w by
    obtain ⟨w,wi,hw⟩ := ex
    exact ⟨w,⟨wi,hw⟩,fun v hv => r.unique hv.2 hw i (hv.1.trans wi.symm)⟩
  rcases n with ⟨_|l,hl⟩
  · exact ⟨fun _ => none,rfl,fun _ => trivial,fun _ => measurable_const,
      fun _ _ => norm_one,1,norm_one,by simp [symbol]⟩
  obtain ⟨χ,hχ,hi⟩ := r.active i _ hl
  have nc : ¬ LineEq (κ (t i)) (χ i) (fun _ => 1) := by
    intro h
    have eq : some l = (none : Option N) := (r.system i).unique (eligible_domain hl)
      (mem_univ _) (hi.trans h)
    contradiction
  have allnc := hχ.all_nonconstant (η := fun j => κ (t j)) r.card r.marg r.proper nc
  have each (j : I) : ∃ m, eligible ρ D E A (t j) m ∧
      LineEq (κ (t j)) (symbol L m) (χ j) := by
    by_cases ij : i = j
    · subst j; exact ⟨some l,hl,hi⟩
    obtain ⟨m,dm,em⟩ := (r.cover χ hχ j).resolve_left (allnc j)
    exact ⟨some m,eligible_congr hl dm (r.matched i j ij χ hχ l m hi.symm em),em.symm⟩
  choose w hw eq using each
  exact ⟨w,(r.system i).unique (eligible_domain (hw i)) (eligible_domain hl)
    ((eq i).trans hi.symm),r.change_phase hχ hw eq⟩

end MatchingRow
end Dynamics.JointRotation.Join.Profiles
