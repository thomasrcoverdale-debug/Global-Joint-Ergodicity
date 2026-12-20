import Dynamics.SixthLatticeEnd
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

variable {U Γ : Type} [MeasurableSpace U] {μ : Measure U}
    [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ] [AddAction Γ U]
    [MeasurableVAdd Γ U] [VAddInvariantMeasure Γ U μ]

namespace Setting
variable {J : Type} (D : Setting J U)

/-- A target at a positive intersection can be transported back to
the original state. We never choose a measurable family of maps. -/
private theorem from_cell_hit
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {E : Set U}
    (target : ∀ᵐ u ∂μ, u ∈ E → ∃ p : D.Q, Carries (D.name u) w p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80)
    (j : J) (t : ℤ) (mp : MeasurePreserving (D.T j t) μ μ)
    (commute : ∀ (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (hit : ∀ᵐ u ∂μ, ∃ g : Γ, g +ᵥ u ∈ E ∩ D.T j t ⁻¹' E) :
    ∀ᵐ u ∂μ, ∃ p : D.Q, Carries (D.name u) (D.name (D.T j t u)) p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 40 := by
  have both (g : Γ) := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae
    (target.and (mp.quasiMeasurePreserving.ae target))
  have flow (g : Γ) := (acts g).and (mp.quasiMeasurePreserving.ae (acts g))
  filter_upwards [hit,ae_all_iff.mpr both,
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
private theorem geometry_of_cell_target
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (mp : ∀ j n, MeasurePreserving (D.T j n) μ μ)
    (add : ∀ j k n u, D.T j (k+n) u = D.T j n (D.T j k u))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    {L : Type} [AddCommGroup L] (w : L → D.H)
    {E : Set U}
    (target : ∀ᵐ u ∂μ, u ∈ E → ∃ p : D.Q, Carries (D.name u) w p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80)
    (sat : ∀ j t, D.Hit μ E j t → ∀ᵐ u ∂μ, ∃ g : Γ, g +ᵥ u ∈ E ∩ D.T j t ⁻¹' E)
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
    have move k := D.from_cell_hit B acts w target j k (mp j k) (commute j k)
    filter_upwards [move a (sat j a ha),(mp j t).quasiMeasurePreserving.ae (move b (sat j b hb))]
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



variable [IsProbabilityMeasure μ]

theorem geometry_of_cell
    (B : Γ → D.Q)
    (acts : ∀ g, ∀ᵐ u ∂μ, Carries (D.name u) (D.name (g +ᵥ u)) (B g))
    (T : J → Equiv.Perm U) (pres : ∀ j, JointRotation.Pres μ (T j))
    (ident : ∀ j n, D.T j n = ⇑((T j)^n))
    (commute : ∀ j t (g : Γ) u, D.T j t (g +ᵥ u) = g +ᵥ D.T j t u)
    (coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
      Summable (fun a => (h (D.name u a)) ^ 2))
    (shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    {L : Type} [AddCommGroup L] (t : L → D.H)
    {E : Set U} (mE : MeasurableSet E) (pE : 0 < μ E)
    (ht : ∀ u ∈ E, ∃ p : D.Q, Carries (D.name u) t p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 80)
    (sat : ∀ j n, D.Hit μ E j n → ∀ᵐ u ∂μ, ∃ g : Γ, g +ᵥ u ∈ E ∩ D.T j n ⁻¹' E) :
    ∃ (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4),
      (D.adjust C r hr hs D.R).LocalGeometry μ := by
  choose S z V hv hit using fun j => bohr_returns μ (T j) (pres j) mE pE
  choose I fin θ q r hq dense hr hs inside using fun j =>
    choose_strip finite_parametrization (z j) (hv j)
  let C : Coordinates J := @Coordinates.mk J I fin θ dense D.C.d q hq
  have presT (j n) : MeasurePreserving (D.T j n) μ μ := by rw [ident]; exact pres j n
  have add (j k n u) : D.T j (k+n) u = D.T j n (D.T j k u) := by
    rw [ident,ident,ident,add_comm,zpow_add,Equiv.Perm.mul_apply]
  refine ⟨C,r,hr,hs,(D.adjust C r hr hs D.R).geometry_of_cell_target B acts presT add commute
    coord shift t (ae_of_all μ ht) sat ?_⟩
  intro j a ha
  obtain ⟨m,n,hm,hn,e⟩ := hit j _ (inside j a ha)
  refine ⟨m,n,?_,?_,e⟩
  · change 0 < μ (E ∩ D.T j m ⁻¹' E)
    rw [ident]
    exact hm
  · change 0 < μ (E ∩ D.T j n ⁻¹' E)
    rw [ident]
    exact hn

end Setting
end Dynamics.Joint.Strip.Labels
