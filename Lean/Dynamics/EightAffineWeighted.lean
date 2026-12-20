import Dynamics.EightAffineWeak
import Dynamics.EightAffinePoints
import Dynamics.JSepImage
import Dynamics.JLabels
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Doubled profinite tests for pairs of sampling times -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine

open Joint Joint.Strip
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2200

abbrev Integers (ι : Type) := Multiplicative (Times ι)
abbrev Completion (ι : Type) := Hat (Integers ι)
def embed {ι : Type} (x : Times ι) : Completion ι := intoHat _ (Multiplicative.ofAdd x)

variable {ι : Type} [Fintype ι]

instance levels : Countable (Level (Integers ι)) := by
  have fg (N : Level (Integers ι)) : N.val.FG := by
    let A : AddSubgroup (Times ι) := Subgroup.toAddSubgroup' N.val
    have gen : Module.Finite ℤ A.toIntSubmodule := by infer_instance
    exact (Group.fg_iff_subgroup_fg N.val).mp
      (AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp gen))
  letI : Countable (Integers ι) := (Multiplicative.toAdd : Integers ι ≃ Times ι).injective.countable
  choose s hs using fg
  apply Function.Injective.countable (f := s)
  intro a b e
  apply Subtype.ext
  rw [← hs,← hs,e]

instance complete_second : SecondCountableTopology (Completion ι) := by
  letI : Countable (Level (Integers ι)) := levels
  letI : ∀ x : Level (Integers ι), SecondCountableTopology (Joint.Res (Integers ι) x) :=
    fun x => Finite.toSecondCountableTopology
  letI : SecondCountableTopology (∀ x, Joint.Res (Integers ι) x) := by infer_instance
  exact TopologicalSpace.secondCountableTopology_induced _ _ _

theorem product_extension {S G : Type} [CommGroup S] [Group G] [Fintype G]
    (q : S × S →* G) (sur : Function.Surjective q) :
    ∃ p : Hat S × Hat S →* G, (∀ x : S × S, p (intoHat S x.1,intoHat S x.2) = q x) ∧
      ∀ g, IsClosed (p ⁻¹' {g}) := by
  letI : CommGroup G := { (inferInstance : Group G) with
    mul_comm := by
      intro a b
      obtain ⟨a,rfl⟩ := sur a
      obtain ⟨b,rfl⟩ := sur b
      rw [← map_mul,← map_mul,mul_comm a b] }
  obtain ⟨u,hu,cu⟩ := intoHat_extends S G (q.comp (MonoidHom.inl S S))
  obtain ⟨v,hv,cv⟩ := intoHat_extends S G (q.comp (MonoidHom.inr S S))
  let p : Hat S × Hat S →* G :=
    (u.comp (MonoidHom.fst _ _)) * (v.comp (MonoidHom.snd _ _))
  refine ⟨p,?_,?_⟩
  · rintro ⟨x,y⟩
    change u (intoHat S x) * v (intoHat S y) = q (x,y)
    rw [hu,hv]
    change q (x,1) * q (1,y) = q (x,y)
    rw [← map_mul]
    simp
  · intro z
    rw [show p ⁻¹' {z} = ⋃ a : G, (u ⁻¹' {a}) ×ˢ (v ⁻¹' {a⁻¹*z}) from ?_]
    · exact isClosed_iUnion_of_finite fun a => (cu a).prod (cv _)
    ext ⟨x,y⟩
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_prod]
    change u x * v y = z ↔ ∃ a, u x = a ∧ v y = a⁻¹ * z
    rw [exists_eq_left',eq_inv_mul_iff_mul_eq]

theorem doubled_null {S : Set (PairTimes ι)} {C : ℕ}
    (hs : HasTests ((Prod.map Multiplicative.ofAdd Multiplicative.ofAdd) '' S) C) :
    ((hatHaar (Integers ι)).prod (hatHaar (Integers ι)))
      (closure ((Prod.map embed embed) '' S)) = 0 := by
  let μ := (hatHaar (Integers ι)).prod (hatHaar (Integers ι))
  let E := (Prod.map embed embed) '' S
  have hb (H : ℕ) (hH : 0 < H) : μ.real (closure E) ≤ (C : ℝ) / H := by
    obtain ⟨G,g,i,q,t,sur,sub,b⟩ := hs H
    obtain ⟨π,hπ,hc⟩ := product_extension q sur
    have hp : Function.Surjective π := by
      intro y
      obtain ⟨x,rfl⟩ := sur y
      exact ⟨_,hπ x⟩
    have hbound := closure_le_residue_mass μ π hc E t (by
      rintro _ ⟨x,hx,rfl⟩
      let y : Integers ι × Integers ι := (Multiplicative.ofAdd x.1,Multiplicative.ofAdd x.2)
      change π (intoHat _ y.1,intoHat _ y.2) ∈ t
      rw [hπ]
      exact sub y ⟨x,hx,rfl⟩)
    rw [haar_uniform μ π hp hc,mass_uniform] at hbound
    refine hbound.trans ?_
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hH),mul_comm]
    exact_mod_cast b
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  change μ.real (closure E) = 0
  refine le_antisymm (le_of_not_gt ?_) measureReal_nonneg
  intro hpos
  obtain ⟨H,hH⟩ := exists_nat_gt ((C : ℝ) / μ.real (closure E))
  have hp : (0 : ℝ) < H := (div_nonneg (Nat.cast_nonneg _) hpos.le).trans_lt hH
  have hlt := (div_lt_iff₀ hpos).mp hH
  rw [mul_comm] at hlt
  exact (not_lt_of_ge (hb H (Nat.cast_pos.mp hp))) ((div_lt_iff₀ hp).mpr hlt)

end Dynamics.JointRotation.Affine


/-! # Collision sets for a moving character are null on the actual
product of the profinite completions of the two time lattices. -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Joint Joint.Strip

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000

variable {ι : Type} [Fintype ι]

def pairGrid : Integers ι × Integers ι →* Grid (integralCoords (ι ⊕ ι)) where
  toFun p := Multiplicative.ofAdd fun j => (slot (p.1.toAdd,p.2.toAdd) j,0)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    cases j <;> rfl
  map_mul' _ _ := by
    apply Multiplicative.toAdd.injective
    funext j
    apply Prod.ext
    · cases j <;> rfl
    · exact funext fun (x : Empty) => x.elim

omit [Fintype ι] in
theorem pairGrid_surjective : Function.Surjective (pairGrid (ι := ι)) := by
  intro v
  refine ⟨(Multiplicative.ofAdd (fun j => (v.toAdd (.inl j)).1),
    Multiplicative.ofAdd (fun j => (v.toAdd (.inr j)).1)),?_⟩
  apply Multiplicative.toAdd.injective
  funext j
  apply Prod.ext
  · cases j <;> rfl
  · exact funext fun (x : Empty) => x.elim

variable {G M : Type} [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]

theorem label_tests (a : ι ⊕ ι → G) (z : ι ⊕ ι → M) (i : ι ⊕ ι)
    (inf : (Set.range fun n : ℤ => (a i ^ n) • z i).Infinite)
    {S : Set (PairTimes ι)} (rel : ∀ p ∈ S, ∑ j, (a j ^ slot p j) • z j = 0) :
    ∃ C, HasTests ((Prod.map Multiplicative.ofAdd Multiplicative.ofAdd) '' S) C := by
  letI : DecidableEq (ι ⊕ ι) := fun _ _ => Classical.propDecidable _
  let N := individualNames G z i
  let g : ∀ j, Joint.Strip.Lattice (N.coords.I j) →+ N.P := fun j => oneGenerator (G := G) (a j)
  have one (b : N.B) : (N.blocks b).Subsingleton := Set.subsingleton_singleton
  have lifting (v : ∀ j, Joint.Strip.Lattice (N.coords.I j)) : Lifts N.blocks (combine g v) := by
    let u : Additive G := combine g v
    refine ⟨DistribMulAction.toAddEquiv M u.toMul,fun b => ?_⟩
    exact Set.image_singleton
  have marked : (Set.range fun v => combine g (Pi.single N.i v) +ᵥ N.init N.i).Infinite := by
    apply inf.mono
    rintro _ ⟨m,rfl⟩
    refine ⟨(show Joint.Strip.Lattice Empty from (m,0)),?_⟩
    dsimp only
    rw [combine_single]
    rfl
  obtain ⟨C,test⟩ := singleton_grid_tests N g one lifting marked
  refine ⟨C,?_⟩
  intro H
  obtain ⟨B,grp,fin,q,t,sur,sub,bd⟩ := test H
  refine ⟨B,grp,fin,q.comp pairGrid,t,sur.comp pairGrid_surjective,?_,bd⟩
  rintro _ ⟨p,hp,rfl⟩
  apply sub
  exact ⟨(0 : M),rfl,fun j => (a j ^ slot p j) • z j,fun j => rfl,
    (zero_add _).trans (rel p hp)⟩

def collision (a : ι → G) (u : ι → M) : Set (PairTimes ι) :=
  {p | (∑ j, (a j ^ p.1 j) • u j) = ∑ j, (a j ^ p.2 j) • u j}

theorem collision_null (a : ι → G) (u : ι → M) (i : ι)
    (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite) :
    ((hatHaar (Integers ι)).prod (hatHaar (Integers ι)))
      (closure ((Prod.map embed embed) '' collision a u)) = 0 := by
  have h : ∀ p ∈ collision a u,
      ∑ j, (Sum.elim a a j ^ slot p j) • (Sum.elim u (fun j => -u j) j) = 0 := by
    intro p hp
    change (∑ j, (a j ^ p.1 j) • u j) = ∑ j, (a j ^ p.2 j) • u j at hp
    simp only [Fintype.sum_sum_type,slot,Sum.elim_inl,Sum.elim_inr,smul_neg,
      Finset.sum_neg_distrib,hp,add_neg_cancel]
  obtain ⟨_,ht⟩ := label_tests (Sum.elim a a) (Sum.elim u (fun j => -u j)) (Sum.inl i) inf h
  exact doubled_null ht

end Dynamics.JointRotation.Affine


/-! # Uniform weighted affine cancellation on the moving character tensors

The only sampling limit requirement here concerns the full profinite
completion of the time lattice. Neither Fourier cancellation on the
whole torus nor ergodicity of the affine maps is required. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Affine
open Offset

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2400

variable {ι : Type} [Fintype ι] {ρ : ℕ → Times ι → ℝ}

def ProfiniteAC {J : Type} (q : ℕ → Times J → ℝ) :=
  AC embed q (Joint.hatHaar (Integers J))

variable {G M : Type} [CommGroup G] [AddCommGroup M] [DistribMulAction G M] [FaithfulSMul G M]

theorem collision_limit (hl : ∀ n, Law (ρ n)) (ac : ProfiniteAC ρ)
    (a : ι → G) (u : ι → M) (i : ι)
    (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite) :
    Tendsto (fun n => mass (twice (ρ n)) (collision a u)) atTop (𝓝 0) := by
  have bounds : ∀ p, ((collision a u).indicator (fun _ => (1:ℝ))) p ∈ Set.Icc (0:ℝ) 1 := by
    intro p
    by_cases h : p ∈ collision a u <;> simp [h]
  apply Joint.Strip.not_positive _
    (fun n => (Joint.Strip.weighted (double_prob (q := ρ n) (hl n)) bounds).2.1)
  rintro ⟨δ,hδ,bad⟩
  choose s hs using fun j => (bad.and_eventually (eventually_ge_atTop j)).exists
  have sl : Tendsto s atTop atTop := tendsto_atTop_mono (fun j => (hs j).2) tendsto_id
  obtain ⟨t,ν,tl,pν,hf⟩ := weak_extract embed (ρ := fun j => ρ (s j)) (fun j => hl (s j))
  have ha := ac (s ∘ t) (sl.comp tl) ν hf
  have limit := flat_null (fun j => double_prob (q := ρ (s (t j))) (hl _))
    (double_flat (fun j => hl (s (t j))) hf) ((ha.prod ha) (collision_null a u i inf))
  exact (not_lt_of_ge (ge_of_tendsto' limit (fun j => (hs (t j)).1))) hδ

theorem weights_of_labels {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hl : ∀ n, Law (ρ n)) (ac : ProfiniteAC ρ)
    {F : Times ι → X → ℂ} (hf : ∀ m, Measurable (F m)) (hb : ∀ m x, ‖F m x‖ ≤ 1)
    (a : ι → G) (u : ι → M) (i : ι)
    (inf : (Set.range fun n : ℤ => (a i ^ n) • u i).Infinite)
    (orth : ∀ p : PairTimes ι, p ∉ collision a u → covariance μ F 0 p = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Times ι → ℂ, (∀ m, ‖w m‖ ≤ 1) → wError μ (ρ n) F w < ε := by
  have bound (p) : ‖covariance μ F 0 p‖ ^ 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (corr_norm hb p).2⟩
  apply uniform_weights (ρ := ρ) (fun n => hl n) hf hb _ ε hε
  refine squeeze_zero (fun n => (Joint.Strip.weighted
    (double_prob (q := ρ n) (hl n)) bound).2.1) (fun n => ?_) (collision_limit hl ac a u i inf)
  apply Joint.Strip.mass_mono (double_prob (q := ρ n) (hl n)) bound
  intro p hp
  by_contra h
  rw [orth p h] at hp
  simp at hp

theorem weighted_characters (hl : ∀ n, Law (ρ n)) (ac : ProfiniteAC ρ)
    {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [T2Space K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm K) (A : ι → K ≃ₜ+ K) (b : ι → K)
    (aff : ∀ i x, U i x = A i x + b i) (co : ∀ i j x, A i (A j x) = A j (A i x))
    (u : ι → D K) (i : ι) (inf : (Set.range fun n : ℤ => (lift (A i) ^ n) • u i).Infinite)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l : Times ι → ℂ, (∀ x, ‖l x‖ ≤ ρ n x) →
      Real.sqrt (∫ x, ‖complexAverage l U (fun j y => (eval (u j) y : ℂ)) x‖ ^ 2 ∂μ) < ε := by
  letI : CommGroup (lifts A) := commLifts A co
  have hu (j) := preserve μ (U j) (A j) (b j) (aff j)
  have pos (j) : Measurable ⇑(U j) := by simpa using (hu j 1).measurable
  have neg (j) : Measurable ⇑(U j)⁻¹ := by simpa using (hu j (-1)).measurable
  have inf' : (Set.range fun n : ℤ => (generator A i ^ n) • u i).Infinite := by
    have e (n : ℤ) : (generator A i ^ n) • u i = (lift (A i) ^ n) • u i := by
      change (((generator A i ^ n : lifts A) : AddAut (D K)) • u i) = _
      rw [Subgroup.coe_zpow]
      rfl
    simp_rw [e]
    exact inf
  have h := weights_of_labels hl ac
    (tensor_measurable pos neg (fun j => (cont (u j)).measurable))
    (tensor_bound (fun j x => (Circle.norm_coe (eval (u j) x)).le)) (generator A) u i inf'
    (covariance_of_affine μ (χ := eval) value label sep (a := generator A)
      (A := fun j => (A j).toAddEquiv) (b := b)
      (fun j x => (aff j x).trans (add_comm _ _)) (fun j => dual (A j)) u)
    (ε^2) (by positivity)
  filter_upwards [h] with n hn l hl'
  obtain ⟨w,hw,eq⟩ := dominated_weight hl'
  have hw' := hn w hw
  apply (Real.sqrt_lt' hε).mpr
  simpa only [complexAverage,eq,mul_assoc,wError,expect] using hw'

end Dynamics.JointRotation.Affine
