import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-! Normalization and commutation of the polar parts in Appendix A.3.
The argument holds in any Hausdorff topological group, including the
unitary group with the strong operator topology. -/
namespace Dynamics.JointRotation.Plane

variable {G : Type} [Group G]

theorem normalize_rect {u v c e u₀ v₀ c₀ e₀ : G} (h : u * e = c * v)
    (h₀ : u₀ * e₀ = c₀ * v₀) :
    (u * u₀⁻¹) * (u₀ * e * (u₀ * e₀)⁻¹) = (c * c₀⁻¹) * (c₀ * v * (c₀ * v₀)⁻¹) := by
  rw [h₀]
  calc
    _ = (u * e) * (c₀ * v₀)⁻¹ := by group
    _ = _ := by rw [h]; group

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem commute_close {A : Set G} {u : G} (h : ∀ a ∈ A, Commute a u) :
    ∀ a ∈ closure A, Commute a u := by
  have cl : IsClosed {a | a * u = u * a} := isClosed_eq
    (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  exact fun _ ha => closure_minimal (fun a ha => (h a ha).eq) cl ha

/-- At the reference conditional fibre the supports are diagonal, and
all horizontal and vertical support values commute across the two axes. -/
theorem reference {R S : Set (G × G)} (hR : (1,1) ∈ R) (hS : (1,1) ∈ S)
    (cross : ∀ p ∈ R, ∀ q ∈ S, p.1*q.2 = q.1*p.2) :
    (∀ p ∈ R, p.1 = p.2) ∧ (∀ q ∈ S, q.1 = q.2) ∧
    ∀ a ∈ closure (Prod.fst '' R), ∀ b ∈ closure (Prod.fst '' S), Commute a b := by
  have h₁ (p) (hp : p ∈ R) : p.1 = p.2 := by simpa using cross p hp _ hS
  have h₂ (q) (hq : q ∈ S) : q.1 = q.2 := by simpa using (cross _ hR q hq).symm
  refine ⟨h₁,h₂,fun a ha b hb => ?_⟩
  refine commute_close ?_ _ ha
  rintro _ ⟨p,hp,rfl⟩
  apply Commute.symm
  refine commute_close ?_ _ hb
  rintro _ ⟨q,hq,rfl⟩
  have e := (cross p hp q hq).symm
  rw [← h₁ p hp,← h₂ q hq] at e
  exact e

omit [T2Space G] in
private theorem quotient_limit {Ω : Type} {u v : Ω → G} {a : G}
    (h : (a,1) ∈ closure (Set.range (fun w => (u w,v w)))) :
    a ∈ closure (Set.range (fun w => u w * (v w)⁻¹)) := by
  have hc : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have he := mem_closure_image hc.continuousAt h
  rw [← Set.range_comp] at he
  simpa only [Function.comp_def,inv_one,mul_one] using he

/-- Return to the entire square. Only the support at (a,1) and (b,1)
of the two independent pairs is needed. No four-way product law is used. -/
theorem commuting_family {Ω : Type} {A B : Set G} {u v c e : Ω → G}
    (ha : ∀ a ∈ A, (a,1) ∈ closure (Set.range (fun w => (u w,v w))))
    (hb : ∀ b ∈ B, (b,1) ∈ closure (Set.range (fun w => (c w,e w))))
    (ranges : ∀ w, u w ∈ A ∧ v w ∈ A ∧ c w ∈ B ∧ e w ∈ B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (law : ∀ w, u w * e w = c w * v w) :
    (∀ w, u w * (v w)⁻¹ = c w * (e w)⁻¹) ∧
    (∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, Commute a b) := by
  have eq (w : Ω) : u w * (v w)⁻¹ = c w * (e w)⁻¹ := by
    obtain ⟨-,hv,-,he⟩ := ranges w
    have hv' := (cross _ hv _ he).inv_left
    calc
      _ = (u w * e w) * (v w)⁻¹ * (e w)⁻¹ := by
        rw [mul_assoc (u w),← hv'.eq]; group
      _ = _ := by rw [law]; group
  have inside (a) (h : a ∈ A ∪ B) :
      a ∈ closure (Set.range (fun w => u w * (v w)⁻¹)) := by
    rcases h with h|h
    · exact quotient_limit (ha a h)
    · rw [funext eq]; exact quotient_limit (hb a h)
  refine ⟨eq,fun a ha' b hb' => commute_close ?_ _ (inside a ha')⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨hu,hv,hc,he⟩ := ranges w
  rcases hb' with h|h
  · change Commute (u w * (v w)⁻¹) b
    rw [eq]
    exact ((cross _ h _ hc).mul_right (cross _ h _ he).inv_right).symm
  · exact (cross _ hu _ h).mul_left (cross _ hv _ h).inv_left

end Dynamics.JointRotation.Plane
