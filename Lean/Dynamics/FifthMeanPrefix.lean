import Dynamics.FifthSaturationGround
import Dynamics.NextRegression

/-! # The suffix kernel for a new first axis

All slot choices use the same projected global label. Equality with
the global label obtained by freezing at the selected row holds almost
surely on the ordered distributions.
-/
open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
open Dynamics.JointRotation.Join.Ordered
open Dynamics.JointRotation.Join.Ordered.Regression
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

namespace Cut
variable {I : Type} {n m : ℕ}

private theorem snoc_heq {v : Fin n → I} {u : Fin m → I} (e : n = m) (h : HEq v u) (c : I) :
    HEq (Fin.snoc v c : Fin (n+1) → I) (Fin.snoc u c : Fin (m+1) → I) := by
  subst m
  rw [eq_of_heq h]

theorem first_cat (n : ℕ) (c : I) (w : Fin n → I) :
    HEq ((first n c).insert w) (cat (fun _ : Fin 1 => c) n w) := by
  induction n with
  | zero =>
    apply heq_of_eq
    funext j
    have : j = Fin.last 0 := by apply Fin.ext; simp
    rw [this,first,insert,cat,Fin.snoc_last]
  | succ n ih =>
    rw [first,insert,cat]
    exact snoc_heq (Nat.add_comm n 1) (ih (Fin.init w)) _

theorem first_surj (n : ℕ) (u : Fin (n+1) → I) :
    ∃ c w, (first n c).insert w = u := by
  induction n with
  | zero =>
    refine ⟨u (Fin.last 0),Fin.elim0,?_⟩
    funext j
    have : j = Fin.last 0 := by apply Fin.ext; simp
    rw [this,first,insert,Fin.snoc_last]
  | succ n ih =>
    obtain ⟨c,w,hw⟩ := ih (Fin.init u)
    refine ⟨c, Fin.snoc w (u (Fin.last _)), ?_⟩
    simp only [first,insert,Fin.init_snoc,Fin.snoc_last,hw,Fin.snoc_init_self]

theorem lift_first (f : Cut I n m) (c : I) (w : Fin m → I) :
    f.lift.insert ((first m c).insert w) = (first n c).insert (f.insert w) := by
  rw [← comp_insert,← comp_insert,commute]

end Cut

variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {n m : ℕ}
attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

namespace Data
variable (A : Data μ U ρ code u s)

def translate : Regression.Action U code where
  act g := A.action g
  cont := A.cont
  one x := by rw [map_one]; rfl
  equiv := A.equiv

/-- Real-valued suffix regression from the existing sections construction. -/
theorem suffix_real (z : Fin (m+n) → Slots ι) (J : Set (Fin n → Slots ι))
    {F : State ι K n → ℝ} (hF : Integrable F (initial (A.σ n))) :
    (initial (A.σ (m+n)))[F ∘ Regression.row (m := m) z|
      MeasurableSpace.comap (Regression.observed (K := K) m J) inferInstance] =ᵐ[initial (A.σ (m+n))]
      ((initial (A.σ n))[F|MeasurableSpace.comap (Regression.observedRow (K := K) J)
        inferInstance]) ∘ Regression.row (m := m) z := by
  let T := A.translate
  have h : Sections (mB := MeasurableSpace.comap (Regression.observedRow (K := K) J) inferInstance)
      (initial (A.σ (m+n))) (initial (A.σ n)) (Regression.row (m := m) z)
      (Regression.observed (K := K) m J) (T.sectionMap ((Mask.prefix m n).select z)) :=
    ⟨(observedRow_cont J).measurable.comap_le,
      (A.dist _).face (A.dist _) A.hl A.co (Mask.suffix m n) z,
      row_cont z, observed_cont m J, row_meas z J, T.right z, T.local_obs J _,
      T.states_bound (A.dist _) (A.dist _) A.hl A.co z⟩
  exact h.real hF

theorem face_eq (f : Cut (Slots ι) m n) :
    A.face f 1 =ᵐ[initial (A.σ m)] Prod.map (project f) (select f) := by
  have fst : MeasurePreserving Prod.fst (initial (A.σ m)) (A.σ m) :=
    ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have he : project (K := K) (f.freeze A.ref) =ᵐ[A.σ m] project f := by
    rw [project_mask A.ref,project_mask A.ref f,Cut.mask_freeze]
    exact (A.dist _).on_atoms (Mask.project_cont _ _) (Mask.project_cont _ _)
      (fun _ => by rw [Mask.project_atom A.co, Mask.project_atom A.co])
  filter_upwards [fst.quasiMeasurePreserving.ae he] with x hx
  unfold face
  rw [map_one]
  exact Prod.ext hx rfl

end Data
end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered
