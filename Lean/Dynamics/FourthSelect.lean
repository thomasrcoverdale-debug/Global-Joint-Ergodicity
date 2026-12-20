import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Measurable enumeration of partial relations with almost surely unique values. -/
open MeasureTheory
namespace Dynamics.JointRotation.Join

/-- On one common conull set each graph projects injectively onto the
parameter space. Extend its other projection measurably, with arbitrary
values where no point of the graph lies above the parameter. -/
theorem ae_select_unique {J Q C : Type} [MeasurableSpace Q] [StandardBorelSpace Q]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {π : Measure Q}
    (R : J → Q → C → Prop) (hm : ∀ j, MeasurableSet {z : Q × C | R j z.1 z.2})
    (hu : ∀ᵐ q ∂π, ∀ j a b, R j q a → R j q b → a = b) :
    ∃ c : J → Q → C, (∀ j, Measurable (c j)) ∧ ∀ᵐ q ∂π, ∀ j a, R j q a → c j q = a := by
  classical
  obtain ⟨N,sub,mN,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  have unique (q : Q) (hq : q ∉ N) : ∀ j a b, R j q a → R j q b → a = b :=
    Classical.byContradiction fun h => hq (sub h)
  have one (j : J) : ∃ f : Q → C, Measurable f ∧ ∀ q ∉ N, ∀ a, R j q a → f q = a := by
    let G := {z : Q × C | z.1 ∉ N ∧ R j z.1 z.2}
    have mG : MeasurableSet G := (measurable_fst mN.compl).inter (hm j)
    haveI : StandardBorelSpace G := mG.standardBorel
    let p : G → Q := fun z => z.val.1
    have mp : Measurable p := measurable_fst.comp measurable_subtype_coe
    have inj : Function.Injective p := by
      rintro ⟨⟨q,a⟩,h⟩ ⟨⟨r,b⟩,h'⟩ e
      change q = r at e
      subst r
      exact Subtype.ext (Prod.ext rfl (unique q h.1 j a b h.2 h'.2))
    have ms : Measurable (fun z : G => z.val.2) := measurable_snd.comp measurable_subtype_coe
    obtain ⟨f,mf,eq⟩ := (mp.measurableEmbedding inj).exists_measurable_extend ms
      (fun _ => inferInstance)
    exact ⟨f,mf,fun q hq a ha => congrFun eq ⟨(q,a),hq,ha⟩⟩
  choose c mc ec using one
  have good : ∀ᵐ q ∂π, q ∉ N := by simpa [ae_iff] using hN
  exact ⟨c,mc,good.mono fun q hq j => ec j q hq⟩

end Dynamics.JointRotation.Join
