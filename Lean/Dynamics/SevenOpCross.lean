import Dynamics.SevenOpColumns

/-! # Both ends of a counted edge, after independent column draws
The transverse transition may depend only on a projection of the
sampled column. This lets the square law live on parameter codes. -/
open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
open Dynamics.Joint.Support Dynamics.JointRotation.Join
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2400

variable {U Q N B R : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace N] [MeasurableSpace B] [MeasurableSpace R]
  {F : R × N → U × N} {Y : Q × N → U × N}

def corner (F : R × N → U × N) (Y : Q × N → U × N) (p : Q × R × R) (n : N) :=
  (F (p.2.1,n),F (p.2.2,(Y (p.1,n)).2))

theorem corner_meas (mF : Measurable F) (mY : Measurable Y) :
    Measurable (Function.uncurry (corner F Y)) :=
  (mF.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk
    (mF.comp (measurable_fst.snd.snd.prodMk
      (mY.comp (measurable_fst.fst.prodMk measurable_snd)).snd))

variable [StandardBorelSpace Q] [Nonempty Q] [StandardBorelSpace U]
  [Countable N] [MeasurableSingletonClass N] {D : N → Set U}
  {ν : Measure U} {x y u : Q → U} {C : Q → R}
  {π : Kernel B Q} [IsMarkovKernel π] {b t : B} {W : Q × N → U × N}

theorem cross (md : ∀ n, MeasurableSet (D n))
    (mx : Measurable x) (my : Measurable y) (mu : Measurable u) (mC : Measurable C)
    (mY : Measurable Y) (mW : Measurable W) (mF : Measurable F)
    (fst : ∀ p n, (Y (p,n)).1 = y p)
    (proj : ∀ p n, W (p,n) = F (C p,n))
    (hx : MeasurePreserving x (π t) ν) (hy : MeasurePreserving y (π t) ν)
    (hu : MeasurePreserving u (π b) ν) :
    both (atGlobal (globalMove π mu mW) b) ∘ₘ
      (law ν D ⊗ₘ atGlobal (globalMove π mx mY) t) =
    (law (π t) (pull D x) ⊗ₘ
      (columns (π b) u mx my mC).comap Prod.fst measurable_fst).map
        (fun w => corner F Y (w.1.1,w.2) w.1.2) := by
  have mp := (source_meas mx).prodMk mY
  have me := (corner_meas mF mY).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have eq := givenAt_cells π b mu
  rw [hu.map_eq] at eq
  have ac : ∀ᵐ z ∂law (π t) (pull D x),
      givenAt π mu (b,x z.1) = cells (π b) u (x z.1) ∧
      givenAt π mu (b,y z.1) = cells (π b) u (y z.1) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae
      ((hx.quasiMeasurePreserving.ae eq).and (hy.quasiMeasurePreserving.ae eq)))
  rw [Measure.compProd_congr (globalMove_eq π _ mx mY t hx),move_pair md hx mY]
  apply Measure.ext_of_lintegral
  intro f mf
  have mf' : Measurable (fun w : (Q × N) × R × R => f (corner F Y (w.1.1,w.2) w.1.2)) :=
    mf.comp me
  have mf0 : Measurable (fun z => ∫⁻ w, f w ∂both (atGlobal (globalMove π mu mW) b) z) :=
    mf.lintegral_kernel
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable,
    lintegral_map mf0 mp,
    lintegral_map mf (show Measurable (fun w : (Q × N) × R × R =>
      corner F Y (w.1.1,w.2) w.1.2) from me),Measure.lintegral_compProd mf']
  apply lintegral_congr_ae
  filter_upwards [ac] with z hz
  have mw (n : N) : Measurable (fun p => W (p,n)) := mW.comp measurable_prodMk_right
  have mr : Measurable (fun r => f (corner F Y (z.1,r) z.2)) := mf'.comp measurable_prodMk_left
  dsimp only [source]
  rw [both_apply,atGlobal,Kernel.comap_apply,Kernel.comap_apply,
    globalMove_apply,globalMove_apply,fst,hz.1,hz.2,Kernel.comap_apply,columns_apply,
    Measure.map_prod_map _ _ (mw _) (mw _),
    Measure.map_prod_map _ _ mC mC,
    lintegral_map mf ((mw _).prodMap (mw _)),
    lintegral_map mr (mC.prodMap mC)]
  apply lintegral_congr
  intro r
  simp only [Prod.map_apply,Function.comp_apply,corner,proj]
  rfl

end Dynamics.Joint.Strip.Labels.Counted
