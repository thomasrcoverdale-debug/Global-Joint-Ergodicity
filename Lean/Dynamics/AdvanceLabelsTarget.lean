import Dynamics.AdvanceLabelsLocal
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! # A route through one fixed target instead of rotation disintegration

On an ergodic component of the whole action, any positive-measure
self-intersection of a fixed patch yields a small motion at almost
every state. Every difference of two such return times yields another
one. This leaves the ordinary one-set recurrence question of finding
return differences containing the prescribed strips.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

variable {U Γ : Type} [MeasurableSpace U] {μ : Measure U}
    [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]

/-- Saturating a set under the entire group only requires ergodicity
of the joint action. The set and the shifts may be chosen one at a time. -/
theorem saturation (Γ : Type) [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddAction Γ U] [MeasurableVAdd Γ U] [ErgodicVAdd Γ U μ]
    {E : Set U} (me : MeasurableSet E) (pe : 0 < μ E) :
    ∀ᵐ u ∂μ, ∃ g : Γ, g +ᵥ u ∈ E := by
  let W := ⋃ g : Γ, (g +ᵥ ·) ⁻¹' E
  have mw : MeasurableSet W := MeasurableSet.iUnion fun g =>
    (measurePreserving_vadd g μ).measurable me
  have inv (g : Γ) : (g +ᵥ ·) ⁻¹' W =ᵐ[μ] W := by
    filter_upwards with u
    apply propext
    change (g +ᵥ u ∈ W) ↔ (u ∈ W)
    constructor
    · intro hu
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨h+g,show (h+g) +ᵥ u ∈ E by rw [add_vadd]; exact hh⟩
    · intro hu
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨h-g,show (h-g) +ᵥ (g +ᵥ u) ∈ E by
        rw [← add_vadd,sub_add_cancel]; exact hh⟩
  rcases eventuallyConst_set.mp
      (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq mw inv) with h|h
  · exact h.mono fun _ hu => Set.mem_iUnion.mp hu
  · have empty : μ W = 0 := by simpa [ae_iff] using h
    exact (pe.ne' (measure_mono_null (show E ⊆ W from fun u hu =>
      Set.mem_iUnion.mpr ⟨0,show (0:Γ) +ᵥ u ∈ E by rwa [zero_vadd]⟩) empty)).elim

namespace Setting
variable {J : Type} (D : Setting J U)

def Hit (μ : Measure U) (E : Set U) (j : J) (t : ℤ) : Prop :=
  0 < μ (E ∩ D.T j t ⁻¹' E)

/-- A target at a positive intersection can be transported back to
the original state. We never choose a measurable family of maps. -/
theorem from_hit
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {E : Set U} (me : MeasurableSet E)
    (target : ∀ᵐ u ∂μ, u ∈ E → ∃ p : D.Q, Carries (D.name u) w p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80)
    (j : J) (t : ℤ) (mp : MeasurePreserving (D.T j t) μ μ)
    (commute : ∀ (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (hit : D.Hit μ E j t) :
    ∀ᵐ u ∂μ, ∃ p : D.Q, Carries (D.name u) (D.name (D.T j t u)) p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 40 := by
  have both (g : Γ) := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae
    (target.and (mp.quasiMeasurePreserving.ae target))
  have flow (g : Γ) := (acts g).and (mp.quasiMeasurePreserving.ae (acts g))
  filter_upwards [saturation Γ (me.inter (mp.measurable me)) hit,ae_all_iff.mpr both,
    ae_all_iff.mpr flow] with u hu bt fl
  obtain ⟨g,hg,hg'⟩ := hu
  obtain ⟨p,hp,sp⟩ := (bt g).1 hg
  obtain ⟨q,hq,sq⟩ := (bt g).2 hg'
  rw [commute] at hq
  have h := (((fl g).1.compose hp).compose hq.back).compose (fl g).2.back
  rw [show -B g + (-q + (p + B g)) = p-q by abel] at h
  refine ⟨p-q,h,fun k => ?_⟩
  rw [← dist_vadd q,← add_vadd, add_sub_cancel]
  linarith [sp k,sq k,dist_triangle (p +ᵥ D.c k) (D.c k) (q +ᵥ D.c k),
    dist_comm (D.c k) (q +ᵥ D.c k)]

variable [Fintype J]

/-- It suffices to find a single common target and one patch whose
positive self-return times have pairwise differences covering each
strip. The resulting pointwise corrections can vary with the state. -/
theorem geometry_of_target
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (mp : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    (add : ∀ j k n u, D.T j (k+n) u = D.T j n (D.T j k u))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {E : Set U} (me : MeasurableSet E)
    (target : ∀ᵐ u ∂μ, u ∈ E → ∃ p : D.Q, Carries (D.name u) w p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80)
    (diff : ∀ j v, D.strip j v → ∃ a b, D.Hit μ E j a ∧ D.Hit μ E j b ∧
      D.C.q j * v.1 + b = a) : D.LocalGeometry μ := by
  refine ⟨mp,add,coord,shift,?_⟩
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro v
  by_cases hv : D.strip j v
  · obtain ⟨a,b,ha,hb,eq⟩ := diff j v hv
    let t := D.C.q j * v.1
    have move k := D.from_hit B acts w me target j k (mp j k) (commute j k)
    filter_upwards [move a ha,(mp j t).quasiMeasurePreserving.ae (move b hb)]
      with u hu hu' _
    obtain ⟨p,hp,sp⟩ := hu
    obtain ⟨q,hq,sq⟩ := hu'
    change Carries _ (D.name (D.T j b (D.T j t u))) q at hq
    rw [← add,show t+b = a from eq] at hq
    have h := hp.compose hq.back
    rw [add_comm,← sub_eq_add_neg] at h
    refine ⟨p-q,h,fun k => ?_⟩
    rw [← dist_vadd q,← add_vadd,add_sub_cancel]
    linarith [sp k,sq k,dist_triangle (p +ᵥ D.c k) (D.c k) (q +ᵥ D.c k),
      dist_comm (D.c k) (q +ᵥ D.c k)]
  exact ae_of_all _ fun _ h => (hv h).elim

end Setting
end Dynamics.Joint.Strip.Labels
