import Dynamics.FifthSaturationRoll
import Dynamics.AdvanceExtensionTime

/-! Concrete ordered faces. Deleting an axis records its frozen slot.
Composition substitutes one such word into another and keeps the order.
Freezing all deleted axes at the same reference slot gives the map of
global labels, independently of the frozen slots of the states. -/

open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered

inductive Cut (I : Type) : ℕ → ℕ → Type
  | nil : Cut I 0 0
  | keep {n m} : Cut I n m → Cut I (n+1) (m+1)
  | fix {n m} : Cut I n m → I → Cut I (n+1) m

namespace Cut
variable {I : Type} {i j k : ℕ}

def identity : (n : ℕ) → Cut I n n
  | 0 => nil
  | n+1 => keep (identity n)

def comp : {i j k : ℕ} → Cut I i j → Cut I j k → Cut I i k
  | _,_,_,nil,nil => nil
  | _,_,_,keep f,keep g => keep (comp f g)
  | _,_,_,keep f,fix g c => fix (comp f g) c
  | _,_,_,fix f c,g => fix (comp f g) c

def lift : {i j : ℕ} → Cut I i j → Cut I (i+1) (j+1)
  | _,_,nil => keep nil
  | _,_,keep f => keep (lift f)
  | _,_,fix f c => fix (lift f) c

def first : (n : ℕ) → I → Cut I (n+1) n
  | 0,c => fix nil c
  | n+1,c => keep (first n c)

def vertex : (n : ℕ) → (Fin n → I) → Cut I n 0
  | 0,_ => nil
  | n+1,w => fix (vertex n (Fin.init w)) (w (Fin.last n))

def freeze (c : I) : {i j : ℕ} → Cut I i j → Cut I i j
  | _,_,nil => nil
  | _,_,keep f => keep (freeze c f)
  | _,_,fix f _ => fix (freeze c f) c

theorem liftId (n : ℕ) : (identity (I := I) n).lift = identity (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg keep ih

theorem liftComp (f : Cut I i j) (g : Cut I j k) :
    (f.comp g).lift = f.lift.comp g.lift := by
  induction f generalizing k with
  | nil => cases g; rfl
  | keep f ih =>
    cases g with
    | keep g => exact congrArg keep (ih g)
    | fix g c => exact congrArg (fun r => fix r c) (ih g)
  | fix f c ih => exact congrArg (fun r => fix r c) (ih g)

theorem commute (f : Cut I i j) (c : I) :
    (first i c).comp f = f.lift.comp (first j c) := by
  induction f with
  | nil => rfl
  | keep f ih => exact congrArg keep ih
  | fix f b ih => exact congrArg (fun r => fix r b) ih

theorem freezeLift (c : I) (f : Cut I i j) : f.lift.freeze c = (f.freeze c).lift := by
  induction f with
  | nil => rfl
  | keep f ih => exact congrArg keep ih
  | fix f _ ih => exact congrArg (fun r => fix r c) ih

theorem liftVertex (n : ℕ) (w : Fin (n+1) → I) :
    ∃ v c, vertex (n+1) w = (vertex n v).lift.comp (first 0 c) := by
  induction n with
  | zero => exact ⟨Fin.elim0,w (Fin.last 0),rfl⟩
  | succ n ih =>
    obtain ⟨v,c,hv⟩ := ih (Fin.init w)
    refine ⟨Fin.snoc v (w (Fin.last (n+1))),c,?_⟩
    rw [vertex,hv]
    conv_rhs => rw [vertex,Fin.init_snoc,Fin.snoc_last]
    rfl

def insert : {i j : ℕ} → Cut I i j → (Fin j → I) → (Fin i → I)
  | _,_,nil,_ => Fin.elim0
  | _,_,keep f,w => Fin.snoc (insert f (Fin.init w)) (w (Fin.last _))
  | _,_,fix f c,w => Fin.snoc (insert f w) c

theorem identity_insert (w : Fin i → I) : (identity i).insert w = w := by
  induction i with
  | zero => exact Subsingleton.elim _ _
  | succ i ih => rw [identity, insert,ih, Fin.snoc_init_self]

theorem vertex_insert (w : Fin i → I) (v : Fin 0 → I) : (vertex i w).insert v = w := by
  induction i with
  | zero => exact Subsingleton.elim _ _
  | succ i ih => rw [vertex,insert,ih,Fin.snoc_init_self]

theorem comp_insert (f : Cut I i j) (g : Cut I j k) (w : Fin k → I) :
    (f.comp g).insert w = f.insert (g.insert w) := by
  induction f generalizing k with
  | nil => cases g; rfl
  | keep f ih => cases g <;> simp only [comp,insert,Fin.init_snoc,Fin.snoc_last,ih]
  | fix f c ih => rw [comp,insert,insert,ih]

theorem freezeComp (c : I) (f : Cut I i j) (g : Cut I j k) :
    (f.comp g).freeze c = (f.freeze c).comp (g.freeze c) := by
  induction f generalizing k with
  | nil => cases g; rfl
  | keep f ih => cases g <;> simp only [comp,freeze,ih]
  | fix f b ih => exact congrArg (fun r => fix r c) (ih g)

theorem freezeId (c : I) (n : ℕ) : (identity n).freeze c = identity n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg keep ih

end Cut

/-- On time arrows we use the convention that `g * f` acts by `f` first. -/
structure Ground (I Γ : Type) [Monoid Γ] where
  L : ℕ → Level
  [std : ∀ i, StandardBorelSpace (L i).X]
  support : Finset I
  ref : I
  face : ∀ {i j}, Cut I i j → Γ → (L i).X → (L j).X
  preserve : ∀ {i j} (f : Cut I i j) t, MeasurePreserving (face f t) (L i).μ (L j).μ
  refl : ∀ i x, face (Cut.identity i) 1 x = x
  comp : ∀ {i j k} (f : Cut I i j) (g : Cut I j k) t u x,
    face (f.comp g) (u*t) x = face g u (face f t x)

attribute [instance] Ground.std

namespace Ground
variable {I Γ : Type} [Monoid Γ] (A : Ground I Γ)

def diagram : Scheme where
  ground := A.L
  edge i j := Cut I i j × Γ
  id i := (Cut.identity i,1)
  comp f g := (f.1.comp g.1,g.2*f.2)
  fieldMap _ := False
  boxes _ _ _ _ := False
  joins _ _ _ _ _ _ := False
  fixed _ _ _ := False

def root : A.diagram.Model where
  L := A.L
  std i := A.std i
  observe _ := id
  original _ := MeasurePreserving.id _
  face f := A.face f.1 f.2
  preserve f := A.preserve f.1 f.2
  refl i := A.refl i
  compose f g := A.comp f.1 g.1 f.2 g.2
  respects _ h := False.elim h
  boxes_meas _ _ _ _ h := False.elim h
  product _ _ _ _ h := False.elim h
  generates _ _ _ _ _ _ h := False.elim h
  reg _ _ _ h := False.elim h

abbrev Tests := ∀ {i}, Field A.diagram i → ((A.L i).X → ℝ) → ((A.L i).X → ℝ) → Prop

def layout (T : A.Tests) : Layout A.diagram I where
  support := A.support
  reference := A.ref
  last i c := (.fix (.identity i) c,1)
  vertex i w := (.vertex i w,1)
  sameLabel f g := f.1.freeze A.ref = g.1.freeze A.ref
  source f := A.face f.1 f.2
  fixed := T

def axis (T : A.Tests) : Axis (A.layout T) where
  ground_map f := A.preserve f.1 f.2
  bareMap _ := id
  bareBox _ _ _ _ := id
  bareJoin _ _ _ _ _ _ := id
  bareFixed _ _ _ := id
  lift f := (f.1.lift,f.2)
  first i c := (Cut.first i c,1)
  liftId i := Prod.ext (Cut.liftId i) rfl
  liftComp f g := Prod.ext (Cut.liftComp f.1 g.1) rfl
  commute f c := Prod.ext (f.1.commute c) ((mul_one f.2).trans (one_mul f.2).symm)
  liftLast i j := Prod.ext (congrArg (fun e => Cut.fix e j) (Cut.liftId i)) rfl
  firstZero _ := rfl
  liftVertex i w := by
    obtain ⟨v,c,h⟩ := Cut.liftVertex i w
    exact ⟨v,c,Prod.ext h (one_mul _).symm⟩
  same f g h := by
    change f.1.freeze A.ref = g.1.freeze A.ref at h
    change f.1.lift.freeze A.ref = g.1.lift.freeze A.ref
    rw [Cut.freezeLift,Cut.freezeLift,h]

/-- Close any list of original-coordinate tests under arbitrary prefixes.
Extra tests at zero conditioned on the parameter are treated separately. -/
inductive Lifted (T : A.Tests) : A.Tests
  | base {i} (H : Field A.diagram i) F K : T H F K → Lifted T H F K
  | step {i} (H : Field A.diagram i) F K : Lifted T H F K →
      ∀ R c, Lifted T ((A.axis T).reindex R H)
        (F ∘ A.face (Cut.first i c) 1) (K ∘ A.face (Cut.first i c) 1)

def prescribed (T : A.Tests) (Z : ((A.L 0).X → ℝ) → ((A.L 0).X → ℝ) → Prop) :
    A.Tests := fun {i} H F K =>
  A.Lifted T H F K ∨ (∃ h : i = 0, H = Field.param ∧
    StronglyMeasurable F ∧ (∃ b : ℝ, ∀ x, ‖F x‖ ≤ b) ∧
    Z (h ▸ F) (h ▸ K))

theorem reindex_eq (T T' : A.Tests) (R : Finset I) {i} (H : Field A.diagram i) :
    (A.axis T).reindex R H = (A.axis T').reindex R H := by
  induction H with
  | full | label | param => rfl
  | pull _ _ ih => rw [Axis.reindex,Axis.reindex,ih]; rfl
  | sup _ _ ih jh => rw [Axis.reindex,Axis.reindex,ih,jh]
  | all _ ih => simp only [Axis.reindex,ih]

theorem closed (T : A.Tests) (Z : ((A.L 0).X → ℝ) → ((A.L 0).X → ℝ) → Prop) :
    (A.axis (A.prescribed T Z)).ClosedTests := by
  intro i H F K hf
  change A.prescribed T Z H F K at hf
  rcases hf with h|⟨hi,he,hm,hb,_⟩
  · right
    intro R c
    rw [A.reindex_eq (A.prescribed T Z) T]
    exact Or.inl (Lifted.step _ _ _ h R c)
  · exact Or.inl ⟨hi,he,hm,hb⟩
end Ground
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
