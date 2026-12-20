import Dynamics.AdvanceExtensionInitial
import Dynamics.AdvanceExtensionTransfer

/-! Conversion of the joint Borel law into the conditional-expectation form
used by inverse-limit saturation. Each test can use its entire plane and
the shared earlier label. -/

open MeasureTheory Filter Topology TopologicalSpace ProbabilityTheory Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Ordered
open Saturation Saturation.Inverse

variable {A B I : Type} [Fintype I] [mA : MeasurableSpace A] [MeasurableSpace B]

def globals (A B : Type) [m : MeasurableSpace A] : MeasurableSpace (A × B) := m.comap Prod.fst

theorem globals_le : globals A B ≤ inferInstanceAs (MeasurableSpace (A × B)) := measurable_fst.comap_le

/-- Conditioning on the label in a kernel product is integration against
the kernel for that label. -/
theorem regression {ν : Measure A} [IsFiniteMeasure ν] {κ : Kernel A B} [IsMarkovKernel κ]
    {F : A × B → ℝ} (hm : StronglyMeasurable F) (hf : Integrable F (ν ⊗ₘ κ)) :
    (ν ⊗ₘ κ)[F|globals A B] =ᵐ[ν ⊗ₘ κ] fun z => ∫ y, F (z.1,y) ∂κ z.1 := by
  have h : MeasurePreserving Prod.fst (ν ⊗ₘ κ) ν := ⟨measurable_fst,Measure.fst_compProd ν κ⟩
  let G (x : A) := ∫ y, F (x,y) ∂κ x
  have hG : StronglyMeasurable G := hm.integral_kernel_prod_right'
  have h0 : Measurable[globals A B,mA] (@Prod.fst A B) := fun s hs => ⟨s,hs,rfl⟩
  have hi : Integrable G ν :=
    ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).2.mono'
      hG.aestronglyMeasurable (ae_of_all _ fun _ => norm_integral_le_integral_norm _)
  have hj : Integrable (G ∘ Prod.fst) (ν ⊗ₘ κ) :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving h)
  refine (ae_eq_condExp_of_forall_setIntegral_eq globals_le hf
    (fun _ _ _ => hj.integrableOn) ?_ (hG.comp_measurable h0).aestronglyMeasurable).symm
  rintro _ ⟨s,hs,rfl⟩ _
  rw [show (@Prod.fst A B) ⁻¹' s = s ×ˢ Set.univ by ext; simp]
  rw [Measure.setIntegral_compProd hs MeasurableSet.univ hj.integrableOn,
    Measure.setIntegral_compProd hs MeasurableSet.univ hf.integrableOn]
  simp [G]

variable [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] [CompactSpace A]
  [pA : MeasurableSpace (ProbabilityMeasure A)] [BorelSpace (ProbabilityMeasure A)]

theorem replicate_test_real (θ : ProbabilityMeasure A) (F : I → A → ℝ) :
    (∫ z, ∏ i, F i (z i) ∂replicate I θ) = ∏ i, ∫ y, F i y ∂(θ : Measure A) := by
  letI : MeasureSpace A := ⟨(θ : Measure A)⟩
  haveI : SigmaFinite (volume : Measure A) :=
    show SigmaFinite (θ : Measure A) from inferInstance
  exact integral_fintype_prod_eq_prod I F

theorem replicate_single (θ : ProbabilityMeasure A) (i : I) (F : A → ℝ) :
    (∫ z, F (z i) ∂replicate I θ) = ∫ y, F y ∂(θ : Measure A) := by
  let T (j : I) (x : A) := if j = i then F x else 1
  have he (z : I → A) : (∏ j, T j (z j)) = F (z i) := by
    rw [prod_eq_single i]
    · simp [T]
    · intro j _ hj
      simp [T,hj]
    · simp
  have h := replicate_test_real θ T
  simp only [he] at h
  rw [h,prod_eq_single i]
  · simp [T]
  · intro j _ hj
    simp [T,hj]
  · simp

def single (i : I) (z : ProbabilityMeasure A × (I → A)) : ProbabilityMeasure A × A :=
  (z.1,z.2 i)

def singleField (A : Type) [MeasurableSpace A] [MeasurableSpace (ProbabilityMeasure A)]
    (i : I) : MeasurableSpace (ProbabilityMeasure A × (I → A)) :=
  MeasurableSpace.comap (single i) inferInstance

omit [TopologicalSpace A] [MetrizableSpace A] [BorelSpace A] [CompactSpace A]
    [BorelSpace (ProbabilityMeasure A)] [Fintype I] in
theorem single_le (i : I) : singleField A i ≤ inferInstanceAs (MeasurableSpace (ProbabilityMeasure A × (I → A))) :=
  (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).comap_le

/-- A kernel of finite independent draws has the exact conditional
factorization required by the saturation scheme. -/
theorem replicate_law (ν : Measure (ProbabilityMeasure A)) [IsProbabilityMeasure ν] :
    ProductLaw (ν ⊗ₘ replicate I) (globals _ _) (singleField A) (fun _ => globals _ _) := by
  intro F hm hb
  choose G hg he using fun i =>
    StronglyMeasurable.exists_eq_measurable_comp (mY := inferInstance) (f := single i) (hm i)
  choose C hC using hb
  have fm (i : I) : StronglyMeasurable (F i) := (hm i).mono (single_le i)
  have fi (i : I) : Integrable (F i) (ν ⊗ₘ replicate I) :=
    (integrable_const (C i)).mono' (fm i).aestronglyMeasurable (hC i)
  have pm : StronglyMeasurable (∏ i, F i) :=
    Finset.stronglyMeasurable_prod' _ (fun i _ => fm i)
  have pi : Integrable (∏ i, F i) (ν ⊗ₘ replicate I) := by
    refine (integrable_const (∏ i, C i)).mono' pm.aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.mpr hC] with z hz
    rw [Finset.prod_apply,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hz i)
  refine (regression pm pi).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => regression (fm i) (fi i))] with z hz
  simp only [Finset.prod_apply,hz]
  simp only [he,Function.comp_apply,single]
  rw [replicate_test_real z.1 (fun i y => G i (z.1,y))]
  exact prod_congr rfl fun i _ => (replicate_single z.1 i (fun y => G i (z.1,y))).symm



variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} {d : ℕ}

attribute [local instance high] labelMeas labelBorel labelCompact labelMetric

variable {hu : ∀ i, Pres μ (U i)} {hc : Measurable code}
    {σ : Measure (Label ι K (d+1))} {τ : Measure (Label ι K d)}

/-- The first product law for the genuine initial arrays, in the fields
and conditional expectations used by the saturation diagram. -/
theorem Dist.proper_product (hσ : Dist hu hc ρ u σ) (hτ : Dist hu hc ρ u τ)
    (hs : Minimal μ U ρ u s) {t : Finset (Slots ι)} (ht : t ⊂ s) (j₀ : Slots ι) :
    ProductLaw (initial σ) ((globals _ _).comap (planes t j₀))
      (fun j : t => (singleField (Cube ι K d) j).comap (planes t j₀))
      (fun _ => (globals _ _).comap (planes t j₀)) := by
  haveI := hσ.1
  haveI := hτ.1
  let D : Level :=
    { X := Label ι K d × (t → Cube ι K d)
      μ := τ ⊗ₘ replicate t
      H := globals _ _
      sub := globals_le }
  exact ProductLaw.pull (B := D) (hσ.proper_law hτ hs ht j₀)
    globals_le (fun j => single_le j) (fun _ => globals_le) (replicate_law τ)

end Dynamics.JointRotation.Join.Ordered

