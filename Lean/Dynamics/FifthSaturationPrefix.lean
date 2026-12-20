import Dynamics.FifthSaturationGround
import Dynamics.AdvanceExtensionBlocks

/-! The earlier global is independent of the original suffix label
even in extensions. Prefix tests may use new information. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Join.Ordered
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cut
variable {I : Type} {n p q : ℕ}

inductive Split : {n p q : ℕ} → Cut I n p → Cut I n q → Prop
  | left {p} (g : Cut I p 0) : Split (.identity p) g
  | add {n p q} {f : Cut I n p} {g : Cut I n q} (c : I) :
      Split f g → Split (f.fix c) g.keep

theorem Split.shift {f : Cut I n p} {g : Cut I n q} (h : Split f g) (c : I) :
    Split f.lift ((Cut.first n c).comp g) := by
  induction h with
  | left g => rw [liftId]; exact .left _
  | add _ _ ih => exact .add _ ih

def prefixCut (c : I) (p : ℕ) : (q : ℕ) → Cut I (p+q) p
  | 0 => identity p
  | q+1 => fix (prefixCut c p q) c

def suffixCut (w : Fin p → I) : (q : ℕ) → Cut I (p+q) q
  | 0 => vertex p w
  | q+1 => keep (suffixCut w q)

theorem blocks (c : I) (w : Fin p → I) (q : ℕ) :
    Split (prefixCut c p q) (suffixCut w q) := by
  induction q with
  | zero => exact .left _
  | succ _ ih => exact .add _ ih

theorem identity_mask (p : ℕ) : (identity (I := I) p).mask = Mask.prefix.all p := by
  induction p with
  | zero => rfl
  | succ _ ih => exact congrArg Mask.keep ih

theorem none_mask (f : Cut I p 0) : f.mask = Mask.suffix.none p := by
  induction p with
  | zero => cases f; rfl
  | succ _ ih =>
    cases f with
    | fix g c => exact congrArg Mask.skip (ih g)

theorem Split.masks {f : Cut I n p} {g : Cut I n q} (h : Split f g) :
    n = p+q ∧ HEq f.mask (Mask.prefix p q) ∧ HEq g.mask (Mask.suffix p q) := by
  induction h with
  | left g => exact ⟨rfl,heq_of_eq (identity_mask _),heq_of_eq (none_mask g)⟩
  | add c _ ih =>
    obtain ⟨rfl,hf,hg⟩ := ih
    exact ⟨rfl,heq_of_eq (congrArg Mask.skip (eq_of_heq hf)),
      heq_of_eq (congrArg Mask.keep (eq_of_heq hg))⟩
end Cut

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {n p q : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Data
variable (A : Data μ U ρ code u s)
  {f : Cut (Slots ι) n p} {g : Cut (Slots ι) n q}

abbrev global (f : Cut (Slots ι) n p) : State ι K n → Label ι K p :=
  project (f.freeze A.ref) ∘ Prod.fst

theorem blocks (h : f.Split g) :
    MeasurePreserving (fun x => (A.global f x,A.global g x))
      (initial (A.σ n)) ((A.σ p).prod (A.σ q)) := by
  obtain ⟨e,hf,hg⟩ := h.masks
  subst n
  have fst : MeasurePreserving Prod.fst (initial (A.σ (p+q))) (A.σ (p+q)) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  unfold global
  rw [project_mask A.ref,project_mask A.ref,Cut.mask_freeze,Cut.mask_freeze,
    eq_of_heq hf,eq_of_heq hg]
  exact ((A.dist (p+q)).blocks (A.dist p) (A.dist q) A.hl A.co _ _).comp fst

theorem prefix_ce (h : f.Split g) (F : Label ι K q → ℝ)
    (hm : StronglyMeasurable F) (hb : ∃ b : ℝ, ∀ y, ‖F y‖ ≤ b) :
    (initial (A.σ n))[F ∘ A.global g | MeasurableSpace.comap (A.global f) labelMeas] =ᵐ[
      initial (A.σ n)] fun _ => ∫ y, F y ∂A.σ q := by
  let L : Level :=
    { X := Label ι K p × Label ι K q
      μ := (A.σ p).prod (A.σ q)
      H := globals _ _
      sub := globals_le }
  let J := fun x : State ι K n => (A.global f x,A.global g x)
  have hj : MeasurePreserving J (initial (A.σ n)) L.μ := A.blocks h
  let G := fun z : Label ι K p × Label ι K q => F z.2
  have hg : StronglyMeasurable G := hm.comp_measurable measurable_snd
  obtain ⟨b,hb⟩ := hb
  have hi : Integrable G ((A.σ p).prod (A.σ q)) :=
    (integrable_const b).mono' hg.aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have he : ((A.σ p).prod (A.σ q))[G | globals _ _] =ᵐ[(A.σ p).prod (A.σ q)]
      fun _ => ∫ y, F y ∂A.σ q := by
    rw [← Measure.compProd_const] at hi ⊢
    exact regression hg hi
  have tr := transfer_ce (B := L) hj (H := globals _ _) globals_le hi
  rw [globals,MeasurableSpace.comap_comp] at tr
  exact tr.trans (hj.quasiMeasurePreserving.ae_eq he)

/-- The conditioning field is the entire extended label of the first
block. The response and the regression are original-coordinate functions. -/
def blockTests : A.ground.Tests := fun {n} H F R =>
  ∃ (p q : ℕ) (f : Cut (Slots ι) n p) (g : Cut (Slots ι) n q) (G : Label ι K q → ℝ),
    f.Split g ∧ H = Field.pull (f,1) Field.label ∧ F = G ∘ A.global g ∧
    StronglyMeasurable G ∧ (∃ b : ℝ, ∀ y, ‖G y‖ ≤ b) ∧ R = fun _ => ∫ y, G y ∂A.σ q

theorem block_valid : A.Valid A.blockTests := by
  intro n H F R h
  have good : A.blockTests H F R := by
    induction h with
    | base _ _ _ h => exact h
    | @step n H F R _ U c ih =>
      obtain ⟨p,q,f,g,G,h,rfl,rfl,hm,hb,rfl⟩ := ih
      refine ⟨p+1,q,f.lift,(Cut.first n c).comp g,G,h.shift c,rfl,?_,hm,hb,rfl⟩
      funext x
      change G (project (g.freeze A.ref) (project ((Cut.first n c).freeze A.ref) x.1)) =
        G (project (((Cut.first n c).comp g).freeze A.ref) x.1)
      rw [Cut.freezeComp,project_comp]
  obtain ⟨p,q,f,g,G,hfg,rfl,rfl,hm,hb,rfl⟩ := good
  intro _
  change (initial (A.σ n))[G ∘ A.global g | (globals _ _).comap (A.face f 1)] =ᵐ[
    initial (A.σ n)] _
  rw [globals,MeasurableSpace.comap_comp]
  exact A.prefix_ce hfg G hm hb

theorem prefix_regression (B : Obj A.layout) (h : f.Split g)
    (F : Label ι K q → ℝ) (hm : StronglyMeasurable F) (hb : ∃ b : ℝ, ∀ y, ‖F y‖ ≤ b) :
    (B.val.base.L n).μ[F ∘ A.global g ∘ B.val.base.observe n |
      (B.val.label p).comap (B.val.base.face (f,1))] =ᵐ[(B.val.base.L n).μ]
      fun _ => ∫ y, F y ∂A.σ q := by
  have ht : A.blockTests (Field.pull (f,1) Field.label) (F ∘ A.global g)
      (fun _ => ∫ y, F y ∂A.σ q) :=
    ⟨p,q,f,g,F,h,rfl,rfl,hm,hb,rfl⟩
  obtain ⟨b,hb⟩ := hb
  have hi : Integrable (F ∘ A.global g) (initial (A.σ n)) :=
    (integrable_const b).mono'
      (hm.comp_measurable (A.blocks h).measurable.snd).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  exact B.property.regression _ _ _ (A.valid_mem A.block_valid ht) hi

end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
