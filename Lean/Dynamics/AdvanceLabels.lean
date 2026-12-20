import Dynamics.JJoinFinal
import Dynamics.JJoinDisplace
import Mathlib.GroupTheory.Congruence.Hom

/-! # Passing from names to the single faithful block action of §8

We work with the group of all name translations induced by some label
automorphism. The commutation hypothesis concerns the isometries of the
name space only. We quotient out the kernel on the selected orbits.
This avoids choosing a simultaneous lift of any permutations of labels.
-/
noncomputable section
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

/-- The action on a selected union of orbits may have a nontrivial kernel. -/
theorem faithful_factor (G B : Type) [AddCommGroup G] [AddAction G B] :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : AddAction P B) (_ : FaithfulVAdd P B)
      (π : G →+ P), ∀ g : G, ∀ b : B, π g +ᵥ b = g +ᵥ b := by
  let c : AddCon G := {
    r := fun x y => ∀ b : B, x +ᵥ b = y +ᵥ b
    iseqv := ⟨fun _ _ => rfl, fun h b => (h b).symm, fun h k b => (h b).trans (k b)⟩
    add' := by
      intro x y z t h k b
      rw [add_vadd, add_vadd, k b, h]
  }
  letI : AddAction c.Quotient B := {
    vadd := fun q b => AddCon.liftOn q (fun x : G => x +ᵥ b) (fun _ _ h => h b)
    zero_vadd := fun b => zero_vadd G b
    add_vadd := fun p q b => AddCon.induction_on₂ p q fun x y => add_vadd x y b
  }
  refine ⟨c.Quotient, inferInstance, inferInstance, ⟨?_⟩, c.mk', fun _ _ => rfl⟩
  intro p q
  exact AddCon.induction_on₂ p q fun _ _ h => c.eq.mpr h

variable {J Q L H : Type} [AddCommGroup Q] [AddCommGroup L] [AddAction Q H]

/-- All translations on names which can be realized on the labels. -/
def realizable (Q : Type) [AddCommGroup Q] [AddAction Q H] (u : L → H) : AddSubgroup Q where
  carrier := {p | ∃ e : L ≃+ L, ∀ x, u (e x) = p +ᵥ u x}
  zero_mem' := ⟨AddEquiv.refl L,fun _ => (zero_vadd Q _).symm⟩
  add_mem' := by
    rintro p q ⟨e,he⟩ ⟨f,hf⟩
    refine ⟨f.trans e, fun x => ?_⟩
    change u (e (f x)) = _
    rw [he,hf,add_vadd]
  neg_mem' := by
    rintro p ⟨e,he⟩
    refine ⟨e.symm, fun x => ?_⟩
    have h := he (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [h,← add_vadd,neg_add_cancel,zero_vadd]

variable (u : L → H) (b : J → H)

/-- We only need to control the orbits of the finitely many chosen initial names. -/
def Selected (Q : Type) [AddCommGroup Q] [AddAction Q H] (u : L → H) (b : J → H) :=
  {h : H // ∃ j, ∃ p : realizable Q u, p.val +ᵥ b j = h}

instance : AddAction (realizable Q u) (Selected Q u b) where
  vadd p x := ⟨p.val +ᵥ x.val, by
    obtain ⟨j,q,hq⟩ := x.property
    exact ⟨j,p + q,by rw [AddSubgroup.coe_add,add_vadd,hq]⟩⟩
  zero_vadd x := Subtype.ext (zero_vadd Q x.val)
  add_vadd p q x := Subtype.ext (add_vadd p.val q.val x.val)

/-- All selected names are realized by actual labels. -/
theorem selected_mem (hb : ∀ j, b j ∈ Set.range u) (x : Selected Q u b) :
    x.val ∈ Set.range u := by
  obtain ⟨j,p,hp⟩ := x.property
  obtain ⟨e,he⟩ := p.property
  obtain ⟨a,ha⟩ := hb j
  exact ⟨e a, by rw [he,ha,hp]⟩

def fiber (x : Selected Q u b) : Set L := {a | u a = x.val}

theorem fiber_lift {P : Type} [AddCommGroup P] [AddAction P (Selected Q u b)]
    (p : P) (g : realizable Q u) (agree : ∀ x : Selected Q u b, p +ᵥ x = g +ᵥ x) :
    Lifts (fiber (Q := Q) u b) p := by
  obtain ⟨e,he⟩ := g.property
  refine ⟨e, fun x => ?_⟩
  rw [agree]
  ext a
  constructor
  · rintro ⟨a,ha,rfl⟩
    change u a = x.val at ha
    change u (e a) = g.val +ᵥ x.val
    rw [he,ha]
  · intro ha
    change u a = g.val +ᵥ x.val at ha
    refine ⟨e.symm a,?_,e.apply_symm_apply _⟩
    have h := he (e.symm a)
    rw [e.apply_symm_apply,ha] at h
    change u (e.symm a) = x.val
    simpa only [← add_vadd, neg_add_cancel, zero_vadd] using
      congrArg (fun y => -g.val +ᵥ y) h.symm

end Dynamics.Joint.Strip.Labels

namespace Dynamics.Joint.Strip.Labels
variable {X J Q L H : Type} [Fintype J] [AddCommGroup Q] [AddCommGroup L]
    [MetricSpace H] [AddAction Q H] [IsIsometricVAdd Q H]

omit [AddCommGroup L] in
theorem finite_fibers (u : L → H) (f : H → ℝ) (hf : Continuous f)
    (pos : ∀ a, 0 < f (u a)) (summ : Summable (fun a => (f (u a))^2)) (h : H) :
    {a | u a = h}.Finite := by
  by_cases hh : h ∈ Set.range u
  · obtain ⟨a,rfl⟩ := hh
    exact (isolate u f hf pos summ a).1
  · exact Set.finite_empty.subset (fun a ha => (hh ⟨a,ha⟩).elim)

/-- Obtain `Transported` with no given block set, permutation group, lift,
local homomorphism or action on the labels. The last assumption concerns
only the names of labels which occur in an actual zero sum. -/
theorem transport_of_isolated (time : X → J → ℤ) (support : Set X)
    (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4)
    (u : L → H) (b c : J → H) (η : J → ℝ) (anchor : H)
    (fin : ∀ h, {a | u a = h}.Finite)
    (hb : ∀ j, b j ∈ Set.range u)
    (pos : ∀ j, 0 < η j) (near : ∀ j, dist (b j) (c j) < η j / 20)
    (sep : ∀ j, ∀ h ∈ Set.range u, dist h (b j) < η j → h = b j)
    (s : ∀ j, Lattice (C.I j) →+ Q) (R : ∀ j, Lattice (C.I j) → Q)
    (impl : ∀ j v, ‖stripMap (C.θ j) v‖ < r j → s j v - R j v ∈ realizable Q u)
    (small : ∀ j v, ‖stripMap (C.θ j) v‖ < r j →
      ∀ k, dist (R j v +ᵥ c k) (c k) < η k / 20)
    (i : J) (marked : ((fun v => (s i v - R i v) +ᵥ b i) ''
      {v | ‖stripMap (C.θ i) v‖ < r i}).Infinite)
    (point : ∀ n ∈ support, ∃ v : ∀ j, Lattice (C.I j),
      (∀ j, time n j = C.d j + C.q j * (v j).1) ∧
      (∀ j, ‖stripMap (C.θ j) (v j)‖ < r j) ∧
      ∃ z : L, ∃ ℓ : J → L, u z = anchor ∧
        (∀ j, u (ℓ j) = (s j (v j) - R j (v j)) +ᵥ b j) ∧ z + ∑ j, ℓ j = 0) :
    Transported time support := by
  obtain ⟨P,comm,act,faith,π,hπ⟩ := faithful_factor (realizable Q u) (Selected Q u b)
  let init : J → Selected Q u b := fun j => ⟨b j,j,0,zero_vadd Q _⟩
  let g : ∀ j, Lattice (C.I j) → realizable Q u := fun j v =>
    if hv : ‖stripMap (C.θ j) v‖ < r j then ⟨_,impl j v hv⟩ else 0
  let w : ∀ j, Lattice (C.I j) → P := fun j v => π (g j v)
  have eval (j : J) (v : Lattice (C.I j)) (hv : ‖stripMap (C.θ j) v‖ < r j)
      (x : Selected Q u b) :
      (w j v +ᵥ x).val = (s j v - R j v) +ᵥ x.val := by
    unfold w
    rw [hπ]
    change (g j v).val +ᵥ x.val = _
    simp only [g,dif_pos hv]
  have mov (j : J) : Motion (stripMap (C.θ j)) (r j) (w j)
      (fun x : Selected Q u b => x.val) (s j) (R j) := by
    refine ⟨eval j,fun x => ?_⟩
    obtain ⟨k,p,hp⟩ := x.property
    refine ⟨init k,π p,c k,η k,?_,pos k,near k,?_,fun v hv => small j v hv k⟩
    · rw [hπ]
      exact Subtype.ext hp.symm
    · exact fun y hy => Subtype.ext (sep k _ (selected_mem u b hb y) hy)
  let N : Names J := {
    coords := C
    B := Selected Q u b
    P := P
    L := L
    blocks := fiber (Q := Q) u b
    finite := fun x => fin x.val
    nonempty := fun x => selected_mem u b hb x
    disjoint := fun x y h => Set.disjoint_left.mpr fun _ hx hy =>
      h (Subtype.ext (Eq.trans (Eq.symm hx) hy))
    anchor := {a | u a = anchor}
    ancfin := fin anchor
    init := init
    i := i
  }
  refine Transported.mk N r hr hs w (fun x : Selected Q u b => x.val) s R mov
    (fun j v _ => fiber_lift u b (w j v) (g j v) (hπ _)) ?_ ?_
  · intro h
    apply marked
    apply (h.image (fun x : Selected Q u b => x.val)).subset
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨w i v +ᵥ init i,⟨v,hv,rfl⟩,eval i v hv (init i)⟩
  · intro n hn
    obtain ⟨v,he,hv,z,ℓ,hz,hℓ,zero⟩ := point n hn
    refine ⟨v,he,hv,L,inferInstance,AddEquiv.refl L,z,ℓ,hz,?_,zero⟩
    intro j
    exact (hℓ j).trans (eval j (v j) (hv j) (init j)).symm

end Dynamics.Joint.Strip.Labels
