import Dynamics.AdvanceLabels

/-! # The fixed rotation fibre in Sections 8.4–8.8

For each slot and integer time we allow a different group of labels.
An ordinary time shift and a small displacement go from the base group
to the same target group. Their quotient acts on the base fibre. We
also compare sections at two different translates to transfer the
actual zero sum. Neither a choice of label permutations forming an
action nor a compatible system of small displacements is required.
-/
noncomputable section
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

variable {Q H L G : Type} [AddCommGroup Q] [AddCommGroup L] [AddCommGroup G]
  [AddAction Q H]

/-- A map of names can be realized by an isomorphism on labels. -/
def Carries (u : L → H) (v : G → H) (p : Q) : Prop :=
  ∃ e : L ≃+ G, ∀ a, v (e a) = p +ᵥ u a

theorem Carries.maps {u : L → H} {v : G → H} {p : Q}
    (h : Carries u v p) {x : H} (hx : x ∈ Set.range u) : p +ᵥ x ∈ Set.range v := by
  obtain ⟨e,he⟩ := h
  obtain ⟨a,rfl⟩ := hx
  exact ⟨e a, he a⟩

theorem Carries.back {u : L → H} {v : G → H} {p : Q}
    (h : Carries u v p) : Carries v u (-p) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun a => ?_⟩
  have h' := he (e.symm a)
  rw [e.apply_symm_apply] at h'
  rw [h',← add_vadd,neg_add_cancel,zero_vadd]

theorem Carries.diff {u : L → H} {v : G → H} {p q : Q}
    (h : Carries u v p) (k : Carries u v q) : p - q ∈ realizable Q u := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k.back
  refine ⟨e.trans f,fun a => ?_⟩
  change u (f (e a)) = _
  rw [hf, he, ← add_vadd, add_comm, ← sub_eq_add_neg]

variable [MetricSpace H] [IsIsometricVAdd Q H]

omit [AddCommGroup G] [AddCommGroup L] in
private theorem back_near (d p : Q) (x : H) :
    dist (-p +ᵥ (-d +ᵥ x)) (-d +ᵥ x) = dist (p +ᵥ x) x := by
  rw [← add_vadd, add_comm (-p), add_vadd, dist_vadd, dist_comm,
    ← dist_vadd p x (-p +ᵥ x), ← add_vadd, add_neg_cancel, zero_vadd]

theorem Carries.isolated {u : L → H} {v : G → H} {p : Q} (h : Carries u v p)
    {x : H} {η : ℝ} (iso : ∀ y ∈ Set.range v, dist y x < η → y = x) :
    ∀ y ∈ Set.range u, dist y (-p +ᵥ x) < η → y = -p +ᵥ x := by
  intro y hy hd
  rw [← dist_vadd p, ← add_vadd, add_neg_cancel, zero_vadd] at hd
  have he := iso _ (h.maps hy) hd
  rw [← he,← add_vadd,neg_add_cancel,zero_vadd]

variable {J X : Type} [Fintype J]

/-- A section is chosen at a translate. The same radius isolates it
at all translated points on the retained piece. -/
structure SectionAt (u : L → H) (b c : H) (η : ℝ) : Prop where
  mem : b ∈ Set.range u
  near : dist b c < η/20
  sep : ∀ y ∈ Set.range u, dist y b < η → y = b

/-- The actual fibre is allowed to depend on the layout. Its
identification with the fixed rotation fibre must preserve names. -/
def Actual (u : L → H) (anchor : H) (pulled : J → H) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (v : F → H) (e : F ≃+ L),
    (∀ a, u (e a) = v a) ∧ ∃ z : F, ∃ ℓ : J → F,
      v z = anchor ∧ (∀ j, v (ℓ j) = pulled j) ∧ z + ∑ j, ℓ j = 0

/-- Before block permutations. The common time action is written
additively on the space of names. The small correction acts between
two fibres, and is tested only on the finitely many selected centres.
Marked names are tested over the whole return strip at the translated
point, independently of the sample support. -/
inductive RotationData (time : X → J → ℤ) (support : Set X) : Prop where
  | mk (C : Coordinates J) (r : J → ℝ) (hr : ∀ j, 0 < r j) (hs : ∀ j, r j < 1/4)
    {L H Q : Type} [AddCommGroup L] [MetricSpace H] [AddCommGroup Q]
    [AddAction Q H] [IsIsometricVAdd Q H] (u : L → H)
    (f : H → ℝ) (hf : Continuous f) (pos : ∀ a, 0 < f (u a))
    (summ : Summable (fun a => (f (u a))^2))
    (G : J → ℤ → Type) [∀ j n, AddCommGroup (G j n)] (w : ∀ j n, G j n → H)
    (S : J → ℤ →+ Q) (R : J → ℤ → Q)
    (shift : ∀ j n, Carries u (w j n) (S j n))
    (b : J → ℤ → H) (c : J → H) (η : J → ℝ) (ep : ∀ j, 0 < η j)
    (base : ∀ j, SectionAt (w j (C.d j)) (b j (C.d j)) (c j) (η j))
    (correct : ∀ j v, ‖stripMap (C.θ j) v‖ < r j →
      let t := C.q j * v.1
      Carries u (w j t) (R j t) ∧
      Carries (w j (C.d j)) (w j (C.d j + t)) (R j t) ∧
      ∀ k, dist (R j t +ᵥ c k) (c k) < η k / 20)
    (i : J) (marked :
      ((fun m : ℤ => (R i (C.q i * m) - S i (C.q i * m)) +ᵥ b i (C.d i)) ''
        {m | ∃ a, ‖stripMap (C.θ i) (m,a)‖ < r i}).Infinite)
    (anchor : H)
    (layouts : ∀ n ∈ support, ∃ v : ∀ j, Lattice (C.I j),
      (∀ j, time n j = C.d j + C.q j * (v j).1) ∧
      (∀ j, ‖stripMap (C.θ j) (v j)‖ < r j) ∧
      (∀ j, SectionAt (w j (time n j)) (b j (time n j)) (c j) (η j)) ∧
      Actual u anchor (fun j => -S j (time n j) +ᵥ b j (time n j)))

private def inverseShift {I : Type} (S : ℤ →+ Q) (q : ℤ) : Lattice I →+ Q where
  toFun v := -S (q * v.1)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,mul_add,map_add,neg_add]

omit [AddCommGroup G] [AddCommGroup L] [MetricSpace H] [IsIsometricVAdd Q H] in
private theorem back_shift (S : ℤ →+ Q) (p : Q) (d t : ℤ) (b : H) :
    -S (d+t) +ᵥ (p +ᵥ b) = (-S t - -p) +ᵥ (-S d +ᵥ b) := by
  rw [← add_vadd,← add_vadd,map_add]
  congr 1
  abel

/-- Derive the transport data needed by the earlier lattice theorems. -/
theorem RotationData.transported {time : X → J → ℤ} {support : Set X}
    (h : RotationData time support) : Transported time support := by
  cases h with
  | @mk C r hr hs L H Q _ _ _ _ _ u f hf pos summ G _ w S R shift b c η ep base
        correct i marked anchor layouts =>
    let s : ∀ j, Lattice (C.I j) →+ Q := fun j => inverseShift (S j) (C.q j)
    let T : ∀ j, Lattice (C.I j) → Q := fun j v => -R j (C.q j * v.1)
    let init : J → H := fun j => -S j (C.d j) +ᵥ b j (C.d j)
    let centre : J → H := fun j => -S j (C.d j) +ᵥ c j
    refine transport_of_isolated time support C r hr hs u init centre η anchor
      (finite_fibers u f hf pos summ)
      (fun j => (shift j _).back.maps (base j).mem) ep
      (fun j => by unfold init centre; rw [dist_vadd]; exact (base j).near)
      (fun j => (shift j _).isolated (base j).sep) s T ?_ ?_ i ?_ ?_
    · intro j v hv
      change -S j (C.q j * v.1) - -R j (C.q j * v.1) ∈ _
      rw [neg_sub_neg]
      exact (correct j v hv).1.diff (shift j _)
    · intro j v hv k
      unfold T centre
      rw [back_near]
      exact (correct j v hv).2.2 k
    · intro hfin
      apply marked
      apply (hfin.image (fun x => S i (C.d i) +ᵥ x)).subset
      rintro _ ⟨m,⟨a,ha⟩,rfl⟩
      refine ⟨_,⟨(m,a),ha,rfl⟩,?_⟩
      change S i (C.d i) +ᵥ ((-S i (C.q i*m) - -R i (C.q i*m)) +ᵥ
        (-S i (C.d i) +ᵥ b i (C.d i))) = _
      rw [neg_sub_neg,← add_vadd,add_comm,add_vadd,← add_vadd (S i _),add_neg_cancel,zero_vadd]
    · intro n hn
      obtain ⟨v,eq,valid,selected,F,_,names,e,pres,z,ℓ,hz,hℓ,zero⟩ := layouts n hn
      refine ⟨v,eq,valid,e z,fun j => e (ℓ j),(pres _).trans hz,?_,?_⟩
      · intro j
        have cm := (correct j (v j) (valid j)).2.1.maps (base j).mem
        have close := (correct j (v j) (valid j)).2.2 j
        rw [← eq j] at cm
        have he := overlap (R j (C.q j * (v j).1)) (base j).near
          (selected j).near close cm (selected j).sep
        rw [pres,hℓ]
        dsimp only
        rw [← he,eq j]
        exact back_shift (S j) _ _ _ _
      · simpa only [map_add,map_sum,map_zero] using congrArg e zero

end Dynamics.Joint.Strip.Labels
