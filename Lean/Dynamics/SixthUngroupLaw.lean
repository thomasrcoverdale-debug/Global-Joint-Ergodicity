import Dynamics.FourthPhase

/-! # Proper marginals for every singleton splitting of a retained tuple
The other coordinates have their entire product law. On deleting one
of them, the marked coordinate is independent of the remaining block. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical InnerProductSpace ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {I K Ω : Type} [Fintype I] [MeasurableSpace K] [MeasurableSpace Ω]
  {ρ : Measure (I → K)} {η : I → Measure K} {ν : Measure Ω}
  {p : Ω → I → K}

abbrev Others (i : I) := {j : I // j ≠ i}

def others (i : I) (y : I → K) (j : Others i) := y j.val

omit [Fintype I] in
theorem others_meas (i : I) : Measurable (others (K := K) i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.val

def eraseEquiv (i : I) : ↥(univ.erase i) ≃ Others i where
  toFun j := ⟨j.val,(mem_erase.mp j.property).1⟩
  invFun j := ⟨j.val,mem_erase.mpr ⟨j.property,mem_univ _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nontrivial_others (hk : 3 ≤ Fintype.card I) (i : I) : Nontrivial (Others i) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [← Fintype.card_congr (eraseEquiv i), Fintype.card_coe, Finset.card_erase_of_mem
    (mem_univ _),card_univ]
  omega

variable [∀ j, IsProbabilityMeasure (η j)]

/-- Pass from the proper finite projection laws to the complement
indexed by a logical inequality. -/
theorem others_product
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (hp : MeasurePreserving p ν ρ) (i : I) :
    MeasurePreserving (others i ∘ p) ν (Measure.pi fun j : Others i => η j.val) := by
  let u := fun y : I → K => fun j : ↥(univ.erase i) => y j.val
  have hu : MeasurePreserving u ρ (Measure.pi fun j : ↥(univ.erase i) => η j.val) := by
    refine ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),proper _ ?_⟩
    intro e
    exact (mem_erase.mp (show i ∈ univ.erase i by rw [e]; exact mem_univ i)).1 rfl
  let e := eraseEquiv i
  have h := measurePreserving_piCongrLeft (fun j : Others i => η j.val) e
  have eq : others i = MeasurableEquiv.piCongrLeft (fun _ : Others i => K) e ∘ u := by
    funext y j
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [eq]
  exact (h.comp hu).comp hp

/-- The proper family omitting j still contains the isolated coordinate
i. Insert a dummy value for j to view any test that ignores j on this
proper family, then split off i by the product law. -/
theorem others_marginals
    (proper : ∀ t : Finset I, t ≠ univ →
      ρ.map (fun y => fun i : t => y i.val) = Measure.pi (fun i : t => η i.val))
    (hp : MeasurePreserving p ν ρ) (i : I)
    {z : Ω → K} (hz : ∀ᵐ ω ∂ν, z ω = p ω i) :
    ProperMarginals ν z (others i ∘ p) := by
  intro j g h mg mh ih
  let k : Others j.val := ⟨i,j.property.symm⟩
  let dummy : K := (ae_of_all (η i) fun _ => trivial).exists.choose
  let fill := fun (y : Others j.val → K) (l : Others i) =>
    if e : l.val = j.val then dummy else y ⟨l.val,e⟩
  have mo : Measurable fill := by
    refine measurable_pi_lambda _ fun l => ?_
    by_cases e : l.val = j.val
    · simp only [fill,dif_pos e]
      exact measurable_const
    · simp only [fill,dif_neg e]
      exact measurable_pi_apply _
  have homit (y y' : Others j.val → K) (e : ∀ l, l ≠ k → y l = y' l) :
      (h ∘ fill) y = (h ∘ fill) y' := by
    apply congrArg h
    funext l
    unfold fill
    split
    · rfl
    · exact e _ fun u => l.property (congrArg Subtype.val u)
  have eq (ω : Ω) : h ((others i ∘ p) ω) = (h ∘ fill) ((others j.val ∘ p) ω) := by
    apply ih
    intro l hl
    have e : l.val ≠ j.val := fun h' => hl (Subtype.ext h')
    simp only [Function.comp_apply,fill,dif_neg e,others]
  have split := product_split (others_product proper hp j.val) k mg (mh.comp mo) homit
  refine Eq.trans (integral_congr_ae ?_) (split.trans (congrArg₂ (· * ·)
    (integral_congr_ae ?_) (integral_congr_ae ?_)))
  · filter_upwards [hz] with ω hω
    rw [hω,eq]
    rfl
  · filter_upwards [hz] with ω hω
    rw [hω]
    rfl
  · exact ae_of_all _ fun ω => (eq ω).symm

end Dynamics.JointRotation.Join
