import Dynamics.FifthColumnLaw
import Dynamics.AdvanceSquareSelection

/-! # Realizations and binary occurrence on the integrated extension
Disintegrate arbitrary conull assertions over the parameter of the row
and the one common column label. -/
open MeasureTheory ProbabilityTheory Filter
open Dynamics.JointRotation.Plane.Shared
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1536

theorem keep_code {Ω P : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace P] [StandardBorelSpace P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hh : H ≤ m)
    {p : Ω → P} (hp : Measurable[H] p) {good : Ω → Prop} (hg : ∀ᵐ x ∂μ, good x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ H x, p y = p x ∧ good y := by
  have hdiag : ∀ᵐ z ∂(μ.trim hh) ⊗ₘ condExpKernel μ H, p z.2 = p z.1 := by
    rw [compProd_trim_condExpKernel hh]
    have h : @Measurable Ω (Ω × Ω) m (H.prod m) (fun x => (id x,id x)) :=
      (measurable_id'' hh).prodMk measurable_id
    apply (ae_map_iff (mβ := H.prod m) (p := fun z : Ω × Ω => p z.2 = p z.1) (μ := μ) (f := fun x => (id x,id x)) ⟨_,h,EventuallyEq.rfl⟩ ?_).mpr
    · exact ae_of_all _ fun _ => rfl
    · letI := upgradeStandardBorel P
      have f : @Measurable (Ω × Ω) P (H.prod m) _ (fun z => p z.2) :=
        (hp.mono hh le_rfl).comp (@measurable_snd Ω Ω H m)
      have g : @Measurable (Ω × Ω) P (H.prod m) _ (fun z => p z.1) :=
        hp.comp (@measurable_fst Ω Ω H m)
      exact f.stronglyMeasurable.measurableSet_eq_fun g.stronglyMeasurable
  have g : ∀ᵐ y ∂condExpKernel μ H ∘ₘ (μ.trim hh), good y := by
    rw [condExpKernel_comp_trim hh]
    exact hg
  exact ae_of_ae_trim hh ((Measure.ae_ae_of_ae_compProd hdiag).and
    (Measure.ae_ae_of_ae_comp g) |>.mono fun _ h => h.1.and h.2)

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (X : Obj D) (n : ℕ) (c : I) (J : Finset I)
  {W : Type} [MeasurableSpace W] [StandardBorelSpace W]
  (d : (X.val.base.L (n+1)).X → W)

def draws (x : (X.val.base.L (n+2)).X) (j : J) :=
  (condExpKernel (X.val.base.L (n+1)).μ (a.localInfo X n c)
    (X.val.base.face (D.last (n+1) j) x)).map d

def observedCols (x : (X.val.base.L (n+2)).X) (j : J) :=
  d (X.val.base.face (D.last (n+1) j) x)

theorem column_samples (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c)
    (hj : J ⊂ D.support) (hd : Measurable[(X.val.base.L (n+1)).H] d)
    {good : (X.val.base.L (n+2)).X → Prop} (hg : ∀ᵐ x ∂(X.val.base.L (n+2)).μ, good x) :
    ∀ᵐ x ∂(X.val.base.L (n+2)).μ, ∀ᵐ q ∂Measure.pi (a.draws X n c J d x),
      ∃ y, d (a.row X (n+1) c y) = d (a.row X (n+1) c x) ∧
        observedCols X n J d y = q ∧ good y := by
  have rm : a.rowP X n c ≤ (X.val.base.L (n+2)).m :=
    (MeasurableSpace.comap_mono (X.val.base.L (n+1)).sub).trans
      (X.val.base.preserve (a.first (n+1) c)).measurable.comap_le
  have bm : commonLabel X n ≤ (X.val.base.L (n+2)).m :=
    (X.property.restrictLabel (D.last (n+1) D.reference)).trans
      ((X.property.included _).trans (X.val.base.L _).sub)
  have mr : Measurable[commonLabel X n ⊔ a.rowP X n c] (d ∘ a.row X (n+1) c) :=
    hd.comp (Measurable.of_comap_le le_sup_right)
  have mo : Measurable (observedCols X n J d) := measurable_pi_lambda _ fun j =>
    (hd.mono (X.val.base.L (n+1)).sub le_rfl).comp (X.val.base.preserve _).measurable
  filter_upwards [(a.column_law X n c J h closed ok hj false d hd).2,
    keep_code (sup_le bm rm) mr hg] with x ex gx
  unfold draws
  rw [← ex]
  filter_upwards [Plane.ae_sections mo gx] with q hq
  obtain ⟨y,eq,r,g⟩ := hq
  exact ⟨y,r,eq,g⟩

theorem binary_occurrence (h : Rich D X) (closed : a.ClosedTests) (ok : Legal D ∅ c)
    (hj : J ⊂ D.support) (hd : Measurable[(X.val.base.L (n+1)).H] d)
    {T : Type} (E : T → W → J → Set W) (me : ∀ t w i, MeasurableSet (E t w i))
    (matched : ∀ᵐ x ∂(X.val.base.L (n+2)).μ, ∀ t i j,
      observedCols X n J d x i ∈ E t (d (a.row X (n+1) c x)) i ↔
      observedCols X n J d x j ∈ E t (d (a.row X (n+1) c x)) j) :
    ∀ᵐ x ∂(X.val.base.L (n+2)).μ, ∀ t i j, i ≠ j →
      let r := d (a.row X (n+1) c x)
      let k := a.draws X n c J d x
      k i (E t r i) = k j (E t r j) ∧ (k i (E t r i) = 0 ∨ k i (E t r i) = 1) := by
  filter_upwards [a.column_samples X n c J d h closed ok hj hd matched] with x hx
  intro t i j ne r k
  haveI : ∀ i, IsProbabilityMeasure (k i) := fun i =>
    isProbabilityMeasure_map (hd.mono (X.val.base.L (n+1)).sub le_rfl).aemeasurable
  apply pi_coincidence k ne (me t r i) (me t r j)
  filter_upwards [hx] with q hq
  obtain ⟨y,er,eq,hy⟩ := hq
  specialize hy t i j
  rw [er,eq] at hy
  exact hy

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
