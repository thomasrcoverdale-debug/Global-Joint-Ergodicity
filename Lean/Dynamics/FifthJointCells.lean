import Dynamics.FifthMaximalCells
import Dynamics.FifthMeanRetain
import Dynamics.FifthSaturationSignal
import Dynamics.FourthEnumerate

/-! # Joint conditional laws on the enlarged local states

The parameter space is the entire level, with the kernels evaluated
at its points. This keeps an ambient standard Borel indexing space
even when the conditioning field is only countably generated modulo
null sets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation
open Inverse
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 1024

def Level.posterior (L : Level) [StandardBorelSpace L.X] : Kernel L.X L.X :=
  (condExpKernel L.μ L.H).comap id (measurable_id'' L.sub)

instance (L : Level) [StandardBorelSpace L.X] : IsMarkovKernel L.posterior := by
  unfold Level.posterior
  infer_instance

namespace Inverse.Ordered
variable {S : Scheme} {I : Type} {D : Layout S I}
    (B : Obj D) (n : ℕ)

def slots (x : (B.val.base.L (n+1)).X) (j : D.support) : (B.val.base.L n).X :=
  B.val.base.face (D.last n j.val) x

theorem slots_meas : Measurable (slots B n) :=
  measurable_pi_lambda _ fun j => (B.val.base.preserve (D.last n j.val)).measurable

def joint : Kernel (B.val.base.L (n+1)).X (D.support → (B.val.base.L n).X) :=
  (B.val.base.L (n+1)).posterior.map (slots B n)

def localCell (j : D.support) : Kernel (B.val.base.L (n+1)).X (B.val.base.L n).X :=
  (B.val.base.L n).posterior.comap (B.val.base.face (D.last n j.val))
    (B.val.base.preserve _).measurable

instance joint_markov : IsMarkovKernel (joint B n) :=
  Kernel.IsMarkovKernel.map _ (slots_meas B n)

instance localCell_markov (j : D.support) : IsMarkovKernel (localCell B n j) := by
  unfold localCell
  infer_instance

theorem joint_map (x) : joint B n x =
    (condExpKernel (B.val.base.L (n+1)).μ (B.val.base.L (n+1)).H x).map (slots B n) :=
  Kernel.map_apply _ (slots_meas B n) _

theorem joint_face {J : Type} [Fintype J] (a : J → D.support) (inj : Function.Injective a)
    (miss : ∃ j, ∀ i, a i ≠ j) :
    ∀ᵐ x ∂(B.val.base.L (n+1)).μ, (joint B n x).map (fun y i => y (a i)) =
      Measure.pi (fun i => localCell B n (a i) x) := by
  let f (i) := (a i).val
  let t := univ.image f
  have sub : t ⊂ D.support := by
    refine ⟨fun j hj => ?_, fun h' => ?_⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (a i).property
    · obtain ⟨j,hj⟩ := miss
      obtain ⟨i,_,he⟩ := mem_image.mp (h' j.property)
      exact hj i (Subtype.ext he)
  let b : J → t := fun i => ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective b := by
    refine ⟨fun i j he => inj (Subtype.ext (congrArg (fun z : t => z.val) he)), ?_⟩
    intro j
    obtain ⟨i,_,he⟩ := mem_image.mp j.property
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective b bij
  have law := (B.property.upper n t sub).reindex e
  have box := Relative.ProductLaw.to_condKernel (B.val.base.L (n+1)) (B.val.base.L n)
    (fun i => B.val.base.face (D.last n (f i))) (fun _ => B.val.base.preserve _) law
  filter_upwards [box] with x hx
  rw [joint_map,Measure.map_map (measurable_pi_lambda _ (fun i => measurable_pi_apply (a i)))
    (slots_meas B n)]
  exact hx

theorem joint_all (size : 2 ≤ Fintype.card D.support) :
    ∀ᵐ x ∂(B.val.base.L (n+1)).μ, AllProper (joint B n) (localCell B n) x := by
  have side (i : D.support) : ∀ᵐ x ∂(B.val.base.L (n+1)).μ,
      MeasurePreserving (fun y => y i) (joint B n x) (localCell B n i x) := by
    haveI : Nontrivial (↥D.support) := Fintype.one_lt_card_iff_nontrivial.mp size
    obtain ⟨j,hj⟩ := exists_ne i
    have e := joint_face B n (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
      ⟨j,fun _ => hj.symm⟩
    filter_upwards [e] with x hx
    refine ⟨measurable_pi_apply _,?_⟩
    ext s hs
    have h := congrArg (fun m : Measure (Unit → (B.val.base.L n).X) =>
      m (Set.pi Set.univ (fun _ => s))) hx
    dsimp only at h
    rw [Measure.map_apply (measurable_pi_lambda _ (fun _ => measurable_pi_apply i))
      (MeasurableSet.univ_pi fun _ => hs), Measure.pi_pi,Fintype.prod_unique] at h
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    simpa only [Set.preimage,Set.mem_pi,Set.mem_univ,true_implies,forall_const] using h
  refine (ae_all_iff.mpr side).and (ae_all_iff.mpr fun t => ?_)
  by_cases hu : t = univ
  · exact ae_of_all _ fun _ h => (h hu).elim
  have m : ∃ j, ∀ i : t, i.val ≠ j := by
    obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_of_forall hu)
    exact ⟨j, fun i h => hj (h ▸ i.property)⟩
  exact (joint_face B n (fun i : t => i.val) Subtype.val_injective m).mono fun _ h _ => h

end Inverse.Ordered
end Dynamics.JointRotation.Join.Saturation

