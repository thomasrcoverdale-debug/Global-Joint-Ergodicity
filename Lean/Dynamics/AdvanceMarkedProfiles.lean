import Dynamics.AdvanceMarkedCompact

/-! Simultaneous profile selection and stability on actual sampled layouts. -/
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join

variable {A B I K : Type} [Countable I] [MeasurableSpace B] {τ : Measure B}
  [TopologicalSpace K] {q : ℕ → A → ℝ} {u : Ultrafilter ℕ} {g : A → K} {k : K}

/-- The good point may be fixed before the finite truncation of the list of
profiles. Every finite selection of profiles it meets has positive mass. -/
def RobustProfiles (τ : Measure B) (P : I → Set B) (b : B) : Prop :=
  ∀ s : Finset I, (∀ i ∈ s, b ∈ P i) → 0 < τ {y | ∀ i ∈ s, y ∈ P i}

theorem ae_robust_profiles (τ : Measure B) (P : I → Set B) :
    ∀ᵐ b ∂τ, RobustProfiles τ P b := by
  unfold RobustProfiles
  apply ae_all_iff.mpr
  intro s
  by_cases hz : τ {y | ∀ i ∈ s, y ∈ P i} = 0
  · have h : ∀ᵐ b ∂τ, ¬ (∀ i ∈ s, b ∈ P i) := by simpa [ae_iff] using hz
    exact h.mono fun _ hb h' => (hb h').elim
  exact ae_of_all _ fun _ _ => pos_iff_ne_zero.mpr hz

/-- Select a typical point on an arbitrary extension of the law distribution.
The observable and profiles may use all the information on that extension. -/
theorem choose_profile {r : B → K} {L : B → ℂ} (hs : ∀ᵐ b ∂τ, Occurs q u g (r b))
    (hn : (∫ b, L b ∂τ) ≠ 0) {Good : B → Prop} (hG : ∀ᵐ b ∂τ, Good b)
    (P : I → Set B) :
    ∃ b, Good b ∧ Occurs q u g (r b) ∧ L b ≠ 0 ∧ RobustProfiles τ P b := by
  by_contra h
  have hz : L =ᵐ[τ] (fun _ => (0:ℂ)) := by
    filter_upwards [hs,hG,ae_robust_profiles τ P] with b hb hg hp
    by_contra ne
    exact h ⟨b,hg,hb,ne,hp⟩
  exact hn ((integral_congr_ae hz).trans (by simp))

/-- A test chosen *after* the supporting point, e.g. a projected tensor.
The same positive lower bound works for every layout-wise approximation
with uniform error at most a quarter of the signal. -/
theorem Occurs.robust (hk : Occurs q u g k) (hq : ∀ n, prob (q n))
    {F : K → ℂ} (hc : ContinuousAt F k) (hn : F k ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (u : Filter ℕ),
      ∀ H : A → ℂ, (∀ a, ‖H a - F (g a)‖ ≤ ‖F k‖ / 4) →
        c ≤ Joint.Strip.mass (q n) {a | ‖F k‖ / 4 < ‖H a‖} := by
  let V := {x | ‖F k‖ / 2 < ‖F x‖}
  have hv : V ∈ 𝓝 k := hc.norm (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hn)))
  obtain ⟨c,hc',he⟩ := hk V hv
  refine ⟨c,hc',?_⟩
  filter_upwards [he] with n h H hH
  apply h.trans
  refine Joint.Strip.mass_mono (hq n) ?_ ?_
  · intro a
    by_cases ht : a ∈ g ⁻¹' V <;> simp [ht]
  · intro a ha
    by_cases ht : a ∈ g ⁻¹' V
    · change ‖F k‖ / 2 < ‖F (g a)‖ at ht
      change ‖F k‖ / 4 < ‖H a‖
      have d := norm_sub_norm_le (F (g a)) (H a)
      rw [norm_sub_rev] at d
      linarith [hH a]
    rw [Set.indicator_of_not_mem ht] at ha
    exact (lt_irrefl _ ha).elim

/-- Test the actual layouts against all members of a finite list, retaining
one common set of positive mass. -/
theorem Occurs.simultaneous {J : Type} (hk : Occurs q u g k)
    (s : Finset J) (F : J → K → ℂ) (hc : ∀ j ∈ s, ContinuousAt (F j) k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in (u : Filter ℕ),
      c ≤ Joint.Strip.mass (q n) {a | ∀ j ∈ s, dist (F j (g a)) (F j k) < ε} := by
  apply hk {x | ∀ j ∈ s, dist (F j x) (F j k) < ε}
  apply (Filter.eventually_all_finset s).mpr
  exact fun j hj => (hc j hj) (Metric.ball_mem_nhds _ hε)

end Dynamics.JointRotation.Join
