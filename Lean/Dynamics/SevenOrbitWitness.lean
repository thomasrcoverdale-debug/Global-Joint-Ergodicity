import Dynamics.SevenOrbitMotion

/-! # Paired witnesses over exactly the same global parameter

Use one sampled pair (b,q) and its image (b,R q) inside the mixture.
The argument applies simultaneously to all lines, including those
chosen after disintegration of the joint event. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1900
variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}

private theorem witness_line {q b : Q}
    (cov : ∀ χ, ExactProduct (ξ q) χ → ∀ i,
      LineEq (κ (e i q)) (χ i) (fun _ => 1) ∨
      ∃ n, e i q ∈ D n ∧ LineEq (κ (e i q)) (χ i) (L n))
    (appear : ∀ i n, q ∈ W i n ↔
      e i q ∈ D n ∧ Appears (ξ q) i (κ (e i q)) (L n))
    (occ : ∀ i n, q ∈ W i n ↔ e i q ∈ D n ∧ b ∈ E n i (e i q)) (i : I) (f : Y → ℂ) :
    ListedLine κ L D E (e i q) b i f ↔ Appears (ξ q) i (κ (e i q)) f := by
  constructor
  · rintro ⟨_|m,hm,em⟩
    · exact ⟨fun _ _ => 1,⟨fun _ => measurable_const,fun _ _ => norm_one,1,norm_one,by simp⟩,em⟩
    obtain ⟨χ,hχ,he⟩ := ((appear i m).mp ((occ i m).mpr hm)).2
    exact ⟨χ,hχ,em.trans he⟩
  · rintro ⟨χ,hχ,he⟩
    rcases cov χ hχ i with hc | ⟨m,dm,lm⟩
    · exact ⟨none,trivial,he.trans hc⟩
    · have mem := (appear i m).mpr ⟨dm,χ,hχ,lm.symm⟩
      exact ⟨some m,(occ i m).mp mem,he.trans lm⟩

variable [IsProbabilityMeasure ρ] [IsMarkovKernel π]

omit [MeasurableSpace U] [MeasurableSpace Y] [Fintype I] in
theorem fixed_global_pair {R : Q → Q} (mR : Measurable R)
    (keep : ∀ᵐ b ∂ρ, MeasurePreserving R (π b) (π b)) :
    MeasurePreserving (fun z : Q × Q => (z.1,R z.2)) (ρ ⊗ₘ π) (ρ ⊗ₘ π) := by
  have m : Measurable (fun z : Q × Q => (z.1,R z.2)) := measurable_fst.prodMk (mR.comp measurable_snd)
  refine ⟨m,?_⟩
  ext s hs
  rw [Measure.map_apply m hs,Measure.compProd_apply (m hs),Measure.compProd_apply hs]
  refine lintegral_congr_ae ?_
  filter_upwards [keep] with b hb
  exact hb.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

variable [IsProbabilityMeasure ν] [StandardBorelSpace Q] [StandardBorelSpace U] [Countable N]

theorem FixedBase.motion (h : FixedBase ν ρ κ ξ e K π L D W E)
    {R : Q → Q} {P : U → U} {T : Y ≃ᵐ Y}
    (mR : Measurable R) (keep : ∀ᵐ b ∂ρ, MeasurePreserving R (π b) (π b))
    (mp : MeasurePreserving P ν ν)
    (mt : ∀ᵐ t ∂ν, MeasurePreserving T (κ t) (κ (P t)))
    (link : ∀ᵐ q ∂ρ, ∀ i, e i (R q) = P (e i q) ∧
      ∀ f, Appears (ξ q) i (κ (e i q)) (fun y => f (T y)) ↔
        Appears (ξ (R q)) i (κ (e i (R q))) f) :
    ∀ᵐ t ∂ν, Motion ρ κ L D E t (P t) T := by
  have snd : (ρ ⊗ₘ π).map Prod.snd = ρ := (Measure.snd_compProd ρ π).trans h.glob.symm
  have good := h.cover.and (h.appear.and link)
  have sampled := (show MeasurePreserving Prod.snd (ρ ⊗ₘ π) ρ from
    ⟨measurable_snd,snd⟩).quasiMeasurePreserving.ae good
  have both := sampled.and h.sampled_binary
  have shifted := (fixed_global_pair mR keep).quasiMeasurePreserving.ae both
  have test (i : I) := Plane.ae_sections (f := fun z : Q × Q => (e i z.2,z.1))
    (((h.meas i).comp measurable_snd).prodMk measurable_fst) (both.and shifted)
  have pair (i : I) := Measure.ae_ae_of_ae_prod
    (show ∀ᵐ z ∂ν.prod ρ, _ from h.local_global_law i ▸ test i)
  filter_upwards [h.local_system,mp.quasiMeasurePreserving.ae h.local_system,
    mt,ae_all_iff.mpr pair] with t hs hd hm hp
  refine ⟨hs,hd,hm,fun i => ?_⟩
  filter_upwards [hp i] with b hb f
  obtain ⟨⟨b',q⟩,eq,⟨⟨cov,appear,hq⟩,occ⟩,⟨cov',appear',_⟩,occ'⟩ := hb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have e' := witness_line cov' appear' occ' i f
  have e := witness_line cov appear occ i (fun x => f (T x))
  have a := (hq i).2 f
  rw [← (hq i).1]
  exact e'.trans (a.symm.trans e.symm)

end Dynamics.JointRotation.Join.Profiles
