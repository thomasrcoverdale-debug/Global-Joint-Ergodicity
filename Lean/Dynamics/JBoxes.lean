import Dynamics.JFlagship
import Dynamics.JSepSmall
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

open Dynamics.Joint.Strip
open scoped Classical Function
variable {G K : Type} [Fintype G] [Group G] [MeasurableSpace K] {μ : Measure K}
  [IsProbabilityMeasure μ]

theorem box_bound {V : G → Set K} (dis : Pairwise (Disjoint on V))
    (meas : ∀ i, MeasurableSet (V i)) (eq : ∀ i, μ.real (V i) = μ.real (V 1))
    (t : Finset G) (H C : ℕ) (card : H*t.card ≤ C*Fintype.card G)
    {ε : ℝ} (he : 0 < ε) (hH : (C:ℝ) / ε < H) :
    μ.real (⋃ i ∈ t, V i) < ε := by
  have ub : (Fintype.card G : ℝ) * μ.real (V 1) ≤ 1 := by
    have le := measureReal_mono (μ := μ) (Set.subset_univ (⋃ i, V i))
    rw [measureReal_iUnion_fintype dis meas] at le
    simpa [eq] using le
  have hcard : (H:ℝ) * t.card ≤ C * (Fintype.card G : ℝ) := by exact_mod_cast card
  have lt := (div_lt_iff₀ he).mp hH
  have pos : (0:ℝ) < H := lt_of_le_of_lt (by positivity) hH
  refine (measureReal_biUnion_finset_le t V).trans_lt ?_
  simp only [eq, Finset.sum_const,nsmul_eq_mul]
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← mul_assoc]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right hcard measureReal_nonneg).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) ub)) lt

variable {J : Type} [Fintype J]
abbrev Grid (c : Coordinates J) := Multiplicative (∀ j, Joint.Strip.Lattice (c.I j))
def Narrow (c : Coordinates J) (e : J ↪ ι ⊕ ι) (n : PairTimes ι) (v : Grid c) :=
  (∀ j, readSlots e n j = c.d j + c.q j * ((Multiplicative.toAdd v) j).1) ∧
  (∀ j, ‖stripMap (c.θ j) ((Multiplicative.toAdd v) j)‖ < 1/4)

def Boxes (c : Coordinates J) (e : J ↪ ι ⊕ ι) : Prop :=
  ∀ {G : Type} [Group G] [Fintype G] (q : Grid c →* G), Function.Surjective q →
    ∃ (K : Type) (_ : CommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (μ : Measure K) (_ : IsProbabilityMeasure μ) (_ : μ.IsMulLeftInvariant)
      (a b : ι → K) (F V : G → Set K),
      separates K ∧ DenseRange (walk a b) ∧ (∀ i, IsClosed (F i)) ∧
        (∀ i, IsOpen (V i)) ∧ (∀ i, F i ⊆ V i) ∧ Pairwise (Disjoint on V) ∧
        (∀ i, μ.real (V i) = μ.real (V 1)) ∧
        ∀ n v, Narrow c e n v → walk a b n ∈ F (q v)


omit [Fintype J] in
theorem boxes_small {c : Coordinates J} {e : J ↪ ι ⊕ ι} (h : Boxes c e)
    {R : Set (Grid c)} {C : ℕ} (tests : Joint.HasTests R C)
    {S : Set (PairTimes ι)} (cover : ∀ n ∈ S, ∃ v ∈ R, Narrow c e n v) :
    SmallEvent S := by
  intro ε he
  obtain ⟨H,hH⟩ := exists_nat_gt ((C:ℝ)/ε)
  obtain ⟨G,g,fg,q,t,sur,sub,card⟩ := tests H
  obtain ⟨K,k,tk,ik,ck,tk2,m,bm,μ,mp,mh,a,b,F,V,sep,hd,hF,hV,inc,dis,eq,read⟩ := h q sur
  refine ⟨K,k,tk,ik,ck,tk2,m,bm,μ,mp,mh,a,b,⋃ i ∈ t, F i,⋃ i ∈ t, V i,sep,hd,
    t.finite_toSet.isClosed_biUnion (fun i _ => hF i),
    isOpen_biUnion (fun i _ => hV i),?_,
    box_bound dis (fun i => (hV i).measurableSet) eq t H C card he hH,?_⟩
  · exact Set.iUnion₂_mono fun i _ => inc i
  · intro n hn
    obtain ⟨v,hv,vn⟩ := cover n hn
    exact Set.mem_iUnion₂.mpr ⟨q v,sub v hv,read n v vn⟩
end Dynamics.JointRotation


