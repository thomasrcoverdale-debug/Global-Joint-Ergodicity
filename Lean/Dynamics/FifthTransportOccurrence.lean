import Dynamics.FifthTransportProfile
import Dynamics.AdvanceMarkedProfiles

/-! # Reducing vectors of occurrence profiles to a countable family

Each profile vector with a positive chance of a matching partner occurs
on a positive-measure set of states. For some one index its level set has
positive measure, which gives countability directly. The component events
then agree modulo null sets by the conditional slot marginals.
-/
open MeasureTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles

set_option maxHeartbeats 850000
variable {X H J I P B : Type} [MeasurableSpace X] [MeasurableSpace H]
  [MeasurableSingletonClass H] [Countable J] [MeasurableSpace P] [MeasurableSpace B]
  {ν : Measure X} {τ : Measure B} {π : B → Measure P} {q : I → P → X}

def states (D : J → Set X) (tag : J → X → H) (h : H) : Set X :=
  {x | ∃ j, x ∈ D j ∧ tag j x = h}

variable {D : J → Set X} {tag : J → X → H}

theorem states_measurable (hd : ∀ j, MeasurableSet (D j))
    (ht : ∀ j, Measurable (tag j)) (h : H) : MeasurableSet (states D tag h) := by
  unfold states
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun j => (hd j).inter ((ht j) (measurableSet_singleton h))

/-- The countability conclusion needs no weighting of the labels. -/
theorem countable [SFinite ν] (ht : ∀ j, Measurable (tag j)) :
    Set.Countable {h | 0 < ν (states D tag h)} := by
  have c : Set.Countable (⋃ j, {h | 0 < ν {x | tag j x = h}}) :=
    countable_iUnion fun j => Measure.countable_meas_level_set_pos (ht j)
  refine c.mono fun h hh => ?_
  by_contra he
  have hn (j : J) : ∀ᵐ x ∂ν, tag j x ≠ h := by
    have zero : ν {x | tag j x = h} = 0 := by
      by_contra z
      exact he (mem_iUnion.mpr ⟨j,pos_iff_ne_zero.mpr z⟩)
    simpa [ae_iff] using zero
  have no : ∀ᵐ x ∂ν, x ∉ states D tag h := by
    filter_upwards [ae_all_iff.mpr hn] with x hx h'
    obtain ⟨j,_,e⟩ := h'
    exact hx _ e
  exact (ne_of_gt (show 0 < ν (states D tag h) from hh)) (by simpa [ae_iff] using no)

/-- The conditional tuple law at a fixed first state has the original law
at the partner slot. Positive occurrence transfers along that marginal. -/
theorem seen {p : P → X} {ζ : Measure P} (hp : MeasurePreserving p ζ ν)
    {C : Set X} (h : ∃ᶠ y in ae ζ, p y ∈ C) : 0 < ν C := by
  apply pos_iff_ne_zero.mpr
  intro e
  have out : ∀ᵐ x ∂ν, x ∉ C := by simpa [ae_iff] using e
  exact h (hp.quasiMeasurePreserving.ae out)

/-- At fixed global parameter, a matched event visible in every slot
cannot have two different global indicators. -/
theorem agree {C : Set X} (hc : MeasurableSet C) (pos : 0 < ν C)
    {E : I → Set B} (side : ∀ᵐ b ∂τ, ∀ i, MeasurePreserving (q i) (π b) ν)
    (same : ∀ᵐ b ∂τ, ∀ᵐ p ∂π b, ∀ i j,
      (b ∈ E i ∧ q i p ∈ C) ↔ (b ∈ E j ∧ q j p ∈ C)) :
    ∀ᵐ b ∂τ, ∀ i j, b ∈ E i ↔ b ∈ E j := by
  filter_upwards [side,same] with b hq hs
  have imp (i j : I) (hi : b ∈ E i) : b ∈ E j := by
    by_contra hj
    have out : ∀ᵐ p ∂π b, q i p ∉ C :=
      hs.mono fun _ h hp => hj ((h i j).mp ⟨hi,hp⟩).1
    have zero : (π b) (q i ⁻¹' C) = 0 := by simpa [ae_iff] using out
    rw [(hq i).measure_preimage hc.nullMeasurableSet] at zero
    exact pos.ne' zero
  exact fun i j => ⟨imp i j,imp j i⟩

/-- The witnesses may depend on the local state and its index. All
exceptional sets in the resulting profile identities can be discarded
before choosing any finite truncation. -/
theorem common_family [SFinite ν] (hd : ∀ j, MeasurableSet (D j))
    (ht : ∀ j, Measurable (tag j))
    (partner : ∀ᵐ x ∂ν, ∀ j, x ∈ D j →
      ∃ (ζ : Measure P) (p : P → X), MeasurePreserving p ζ ν ∧
        ∃ᶠ y in ae ζ, p y ∈ states D tag (tag j x))
    (E : I → H → Set B) (i₀ : I)
    (side : ∀ᵐ b ∂τ, ∀ i, MeasurePreserving (q i) (π b) ν)
    (same : ∀ h, ∀ᵐ b ∂τ, ∀ᵐ p ∂π b, ∀ i j,
      (b ∈ E i h ∧ q i p ∈ states D tag h) ↔ (b ∈ E j h ∧ q j p ∈ states D tag h)) :
    ∃ S : Set H, S.Countable ∧ (∀ᵐ x ∂ν, ∀ j, x ∈ D j → tag j x ∈ S) ∧
      ∀ᵐ b ∂τ, (∀ h ∈ S, ∀ i, b ∈ E i h ↔ b ∈ E i₀ h) ∧
        RobustProfiles τ (fun h : S => E i₀ h.val) b := by
  let S := {h | 0 < ν (states D tag h)}
  have cs : S.Countable := countable ht
  haveI := cs.to_subtype
  refine ⟨S,cs,?_,?_⟩
  · filter_upwards [partner] with x hx j hj
    obtain ⟨_,_,hp,h⟩ := hx j hj
    exact seen hp h
  · have ag : ∀ᵐ b ∂τ, ∀ h ∈ S, ∀ i, b ∈ E i h ↔ b ∈ E i₀ h := by
      refine (ae_ball_iff cs).mpr fun h hh => ?_
      exact (agree (E := fun i => E i h) (states_measurable hd ht h) hh side (same h)).mono
        fun _ e i => e i i₀
    exact ag.and (ae_robust_profiles τ _)

end Dynamics.JointRotation.Join.Profiles
