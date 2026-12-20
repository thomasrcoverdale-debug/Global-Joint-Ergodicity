import Dynamics.SixthLatticeAtBase
import Dynamics.SixthLocalNames
import Dynamics.SixthSignalRich

/-! # Constructing the actual dictionary and response on the direct law -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 2200
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
open Profiles
open scoped InnerProductSpace
open Diagonal Saturation.Inverse.Relative LocalChart
namespace Single.Failure
variable {moving : Set ι}
variable {o : Failure μ U ρ moving} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  (A : Data μ U ρ (encode U o.hb) o.u o.s)
  (B : Obj A.layout)
theorem exists_readable (extn : Nonempty (Map A.raw B.val))
    (gen : A.gen = modelTime U o.R o.i) :
    ∃ (d : (B.val.base.L 0).X → ℕ → Bool) (r : Model U o.R → ℕ → Bool),
      FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d ∧
      FactorCode (μ.map (encode U o.hb)) (centerField o) r ∧
      Measurable[MeasurableSpace.comap d inferInstance,MeasurableSpace.comap r inferInstance]
        (A.originalZero B) := by
  obtain ⟨u⟩ := extn
  haveI : IsProbabilityMeasure (μ.map (encode U o.hb)) := isProbabilityMeasure_map o.hc.aemeasurable
  obtain ⟨r,hr⟩ := exists_factorCode (μ.map (encode U o.hb)) (show centerField o ≤ _ from distalField_le _ _)
  have hm : Measurable[(B.val.base.L 0).H,centerField o] (A.originalZero B) := by
    have hp : Measurable[parameters (A.σ 0) A.gen,distalField (μ.map (encode U o.hb)) A.gen]
        (Data.root (ι := ι) (K := Model U o.R)) :=
      Measurable.of_comap_le (distalField_comap_le (T := stateAction ι 0 A.gen)
        A.root_pres A.gen_pres (fun _ => rfl))
    have eq : B.val.base.observe 0 = (u.arrow.proj 0).map := funext fun w => (u.arrow.obs 0 w).symm
    unfold centerField Data.originalZero
    rw [← gen,eq]
    exact hp.comp (u.arrow.proj 0).field
  obtain ⟨d,hd,e⟩ := extend_code (B.val.base.L 0).μ (B.val.base.L 0).sub (hr.measurable.comp hm)
  refine ⟨d,r,hd,hr,Measurable.of_comap_le ?_⟩
  rw [MeasurableSpace.comap_comp]
  exact e.comap_le

variable {d : (B.val.base.L 0).X → ℕ → Bool}

/-- No measurability assumption on the predicate of a parameter is required. -/
theorem transfer_bottom (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    {p : (ℕ → Bool) → Prop} (h : ∀ᵐ t ∂(B.val.base.L 0).μ.map d, p t) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ᵐ t ∂(A.bottom B z).map d, p t := by
  have hm : Measurable d := hd.measurable.mono hd.le le_rfl
  have hp := ae_inside (B.val.sub 0) (ae_of_ae_map hm.aemeasurable h)
  filter_upwards [(B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae hp] with z hz
  exact lift_ae_on_code hm hz

variable [Nonempty (B.val.base.L 0).X]
  {J : Type} [Countable J] {P : J → Set (B.val.base.L 1).X}
  {χ : o.s → J → (B.val.base.L 0).X → ℂ}

theorem names_transfer (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d)
    (hP : ∀ j, MeasurableSet (P j)) (bm : ∀ i j, BM (χ i j))
    (ident : ∀ i, ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1)
    (orth : ∀ i j l, j ≠ l → ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0)
    (normal : ∀ i j, ∀ᵐ t ∂(B.val.base.L 0).μ.map d,
      (∀ᵐ y ∂cells (B.val.base.L 0).μ d t, χ i j y = 0) ∨
      (∫ y, ⟪χ i j y,χ i j y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 1)
    (named : ∀ᵐ w ∂(B.val.base.L 1).μ,
      NamedAt (cells (B.val.base.L 0).μ d) (joint B 0)
        (fun i => d ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, NamesOver A B d z P χ := by
  have ho : ∀ᵐ z ∂(B.val.base.L 1).μ, ∀ i j l, j ≠ l → ∀ᵐ t ∂(A.bottom B z).map d,
      (∫ y, ⟪χ i j y,χ i l y⟫_ℂ ∂cells (B.val.base.L 0).μ d t) = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => ?_
    by_cases neq : j ≠ l
    · exact (transfer_bottom A B hd (orth i j l neq)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (neq h).elim
  have hn := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => transfer_bottom A B hd (normal i j)
  filter_upwards [ho,hn,ae_inside (Field.sub B.val (A.layout.earlier 0)) named] with z h1 h2 h3
  exact ⟨hP,bm,ident,h1,h2,(ae_robust_profiles (baseFibre A B z) P).and h3⟩

variable {u : (B.val.base.L 0).X → ℕ → Bool}
theorem fibre_responses (sat : Rich A.layout B)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    (sp : ∀ i : o.s, ∀ᵐ x ∂(B.val.base.L 2).μ, A.axis.BlockSpans B i i x) :
    ∀ᵐ w ∂(B.val.base.L 1).μ, ∀ {J : Type} (P : J → Set (B.val.base.L 1).X)
      (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      Profiles.NamedAt (cells (B.val.base.L 0).μ u) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w →
      FibreResponse (A.globalLaw B 1 w) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (cells (B.val.base.L 0).μ u)
        (A.originalZero B) χ P w := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have good (i : o.s) := A.axis.local_regressions B i sat A.closed
    (A.legal_empty i.property) card hu (sp i)
  filter_upwards [ae_all_iff.mpr fun i => ae_inside (B.val.sub 1) (good i)] with w hw
  intro J P χ names
  exact SignalTest.response (A.originalZero_pres B).measurable hw names

theorem rich_responses (sat : Rich A.layout B)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u)
    :
    ∀ᵐ w ∂(B.val.base.L 1).μ, ∀ {J : Type} (P : J → Set (B.val.base.L 1).X)
      (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      Profiles.NamedAt (cells (B.val.base.L 0).μ u) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (A.globalLaw B 1) P χ w →
      FibreResponse (A.globalLaw B 1 w) (joint B 0)
        (fun i => u ∘ (fun z => slots B 0 z i)) (cells (B.val.base.L 0).μ u)
        (A.originalZero B) χ P w := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  apply fibre_responses A B sat hu
  intro i
  have ok := A.legal_empty i.property
  exact ae_all_iff.mpr fun l => ae_all_iff.mpr fun t =>
    A.axis.block_pair B i i t l sat.sat A.closed ok ok card


theorem profiles [Nonempty (B.val.base.L 1).X] (sat : Rich A.layout B)
    (hu : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H u) :
    ∀ᵐ z ∂(B.val.base.L 1).μ, ∃ (J : Type) (_ : Countable J)
      (P : J → Set (B.val.base.L 1).X) (χ : o.s → J → (B.val.base.L 0).X → ℂ),
      NamesOver A B u z P χ := by
  have card : 3 ≤ Fintype.card o.s := by simpa using o.minimal.2.1
  have ok (i : o.s) := A.legal_empty i.property
  obtain ⟨L,F,E,W,⟨r,_,_⟩,hp,hn⟩ := A.axis.local_names B sat A.closed ok card hu
  have sys := A.axis.draw_system B sat A.closed ok card hu
  obtain ⟨bm,orth,normal⟩ := Dictionary.sections_valid sys r
  let P := presence (A.globalLaw B 1) W
  let χ := sections u L F
  have ident (i : o.s) : ∃ j, P j = Set.univ ∧ χ i j = fun _ => 1 :=
    ⟨none,rfl,rfl⟩
  have ae := names_transfer A B hu (P := P) (χ := χ) hp bm ident orth normal hn
  exact ae.mono fun z hz => ⟨_,inferInstance,P,χ,hz⟩

end Single.Failure
end Dynamics.JointRotation.Join
