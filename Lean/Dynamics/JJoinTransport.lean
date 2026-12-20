import Dynamics.JJoinCube
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! # Correcting translations by small displacements
Lemma 8.2 on a fixed rotation fibre. The correction need not be
additive. We use isolation on one representative per orbit and
commutation on names, with no commutation hypothesis on labels. -/
noncomputable section
namespace Dynamics.Joint.Strip

section Motion
variable {H Q : Type*} [MetricSpace H] [AddCommGroup Q] [AddAction Q H]
    [IsIsometricVAdd Q H]

private theorem motion_sub (p q : Q) (b : H) :
    dist ((p-q) +ᵥ b) b = dist (p +ᵥ b) (q +ᵥ b) := by
  rw [← dist_vadd q ((p-q) +ᵥ b) b, ← add_vadd, add_sub_cancel]

private theorem plus_bound (p q : Q) (b : H) :
    dist ((p+q) +ᵥ b) b ≤ dist (p +ᵥ b) b + dist (q +ᵥ b) b := by
  rw [add_comm p q, add_vadd]
  exact (dist_triangle _ (q +ᵥ b) _).trans (by rw [dist_vadd])

/-- A near-identity translation preserving the name lists identifies
the selected names on overlaps (Section 8.4). -/
theorem overlap {s : Set H} {b c b' : H} {η : ℝ} (p : Q)
    (hb : dist b c < η/20) (hb' : dist b' c < η/20)
    (hm : dist (p +ᵥ c) c < η/20)
    (hs : p +ᵥ b ∈ s) (hi : ∀ v ∈ s, dist v b' < η → v = b') :
    p +ᵥ b = b' := by
  apply hi _ hs
  have h := dist_triangle (p +ᵥ b) (p +ᵥ c) b'
  rw [dist_vadd] at h
  linarith [dist_triangle (p +ᵥ c) c b', dist_comm c b', dist_nonneg (x := b) (y := c)]

private theorem three_bound (p q u : Q) (b c : H) :
    dist ((p-(q+u)) +ᵥ b) b ≤
      dist (p +ᵥ c) c + dist (q +ᵥ c) c + dist (u +ᵥ c) c + 2 * dist b c := by
  let a := p - (q+u)
  have h := dist_triangle (a +ᵥ b) (a +ᵥ c) b
  rw [dist_vadd] at h
  have h' := dist_triangle (a +ᵥ c) c b
  have h'' := motion_sub p (q+u) c
  change dist (a +ᵥ c) c = _ at h''
  change dist (a +ᵥ b) b ≤ _
  linarith [dist_triangle (p +ᵥ c) c ((q+u) +ᵥ c), dist_comm c ((q+u) +ᵥ c),
    dist_comm b c, plus_bound q u c]
end Motion

variable {A E P B Q H : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup P] [AddAction P B] [AddCommGroup Q] [MetricSpace H]
    [AddAction Q H] [IsIsometricVAdd Q H]

/-- Data at a typical rotation coordinate. The sign convention is
W = S - R, including when applied to inverse return times. -/
structure Motion (t : A →+ E) (r : ℝ) (w : A → P) (name : B → H)
    (s : A →+ Q) (R : A → Q) : Prop where
  implements : ∀ x, ‖t x‖ < r → ∀ b, name (w x +ᵥ b) = (s x - R x) +ᵥ name b
  cover : ∀ b, ∃ (a : B) (p : P) (c : H) (η : ℝ),
    b = p +ᵥ a ∧ 0 < η ∧ dist (name a) c < η/20 ∧
    (∀ d, dist (name d) (name a) < η → d = a) ∧
    (∀ x, ‖t x‖ < r → dist (R x +ᵥ c) c < η/20)

variable {t : A →+ E} {r : ℝ} {w : A → P} {name : B → H}
    {s : A →+ Q} {R : A → Q}

omit [IsIsometricVAdd Q H] [NormedSpace ℝ E] in
private theorem apply_sub (m : Motion t r w name s R) (x : A)
    (hx : ‖t x‖ < r) (b : B) :
    name (-w x +ᵥ b) = -(s x - R x) +ᵥ name b := by
  have he := m.implements x hx (-w x +ᵥ b)
  rw [← add_vadd, add_neg_cancel, zero_vadd] at he
  rw [he, ← add_vadd, neg_add_cancel, zero_vadd]

omit [NormedSpace ℝ E] in
theorem Motion.local_add [FaithfulVAdd P B] (m : Motion t r w name s R) :
    Local t r w := by
  intro x y hx hy hxy
  refine eq_of_vadd_eq_vadd (P := B) ?_
  intro b
  obtain ⟨a,p,c,η,rfl,pos,close,sep,near⟩ := m.cover b
  let d := (w x + w y) - w (x+y)
  have ident : name (d +ᵥ a) = (R (x+y) - (R x + R y)) +ᵥ name a := by
    dsimp [d]
    rw [sub_eq_add_neg, add_vadd, add_vadd, m.implements x hx, m.implements y hy,
      apply_sub m (x+y) hxy, ← add_vadd, ← add_vadd, map_add]
    congr 1
    abel
  have fixed : d +ᵥ a = a := by
    apply sep
    rw [ident]
    linarith only [pos,close,near x hx,near y hy,near (x+y) hxy,three_bound (R (x+y)) (R x) (R y)
      (name a) c]
  have fixed' : d +ᵥ (p +ᵥ a) = p +ᵥ a := by
    rw [← add_vadd, add_comm, add_vadd, fixed]
  calc
    _ = w (x+y) +ᵥ (d +ᵥ (p +ᵥ a)) := by rw [fixed']
    _ = _ := by rw [← add_vadd, show w (x+y) + d = w x + w y by unfold d; abel]

theorem Motion.extension [FaithfulVAdd P B] (m : Motion t r w name s R)
    (ht : DenseRange t) (hr : 0 < r) :
    ∃! g : A →+ P, ∀ x, ‖t x‖ < r → g x = w x := by
  obtain ⟨g,h⟩ := extend ht hr m.local_add
  exact ⟨g,h,fun g' h' => extension_unique ht hr (fun x hx => (h' x hx).trans (h x hx).symm)⟩

end Dynamics.Joint.Strip
