import Dynamics.SevenLiftCountPair

/-! # Disintegration of triples with a counted label on the first coordinate
A law of three projected variables is lifted to the counted measure
before the two transverse coordinates are drawn. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.Joint.Strip.Labels.Counted
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2200

variable {U Q R N Z Ω : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace N] [MeasurableSingletonClass N] [Countable N]
  {D : N → Set U} {x : Q → U} {p : Ω → Q} {s t : Ω → R}
  {γ : Measure Ω} {μ : Measure Q} [SigmaFinite μ]
  {P : Kernel Q (R × R)} [IsMarkovKernel P]

theorem map_triple (md : ∀ n, MeasurableSet (D n)) (mx : Measurable x)
    (mp : Measurable p) (ms : Measurable s) (mt : Measurable t)
    (h : γ.map (fun w => (p w,s w,t w)) = μ ⊗ₘ P)
    (F : Q × R × R → N → Z) (mf : Measurable (Function.uncurry F)) :
    (law γ (pull D (x ∘ p))).map (fun w => F (p w.1,s w.1,t w.1) w.2) =
      (law μ (pull D x) ⊗ₘ P.comap (Prod.fst : Q × N → Q) measurable_fst).map
        (fun w => F (w.1.1,w.2) w.1.2) := by
  let T (w : Ω) := (p w,s w,t w)
  have ht : MeasurePreserving T γ (μ ⊗ₘ P) := ⟨mp.prodMk (ms.prodMk mt),h⟩
  let D' : N → Set (Q × R × R) := pull D (x ∘ Prod.fst)
  have md' : ∀ n, MeasurableSet (D' n) := fun n => (mx.comp measurable_fst) (md n)
  have base := (source_pres md' ht).map_eq
  trans (law (μ ⊗ₘ P) D').map (Function.uncurry F)
  · rw [← base,Measure.map_map mf (source_meas ht.measurable)]
    rfl
  have mg : Measurable (fun w : (Q × N) × R × R => F (w.1.1,w.2) w.1.2) :=
    mf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  apply Measure.ext_of_lintegral
  intro f mf'
  have mi : Measurable (fun z => f (Function.uncurry F z)) := mf'.comp mf
  have mj : Measurable (fun w : (Q × N) × R × R => f (F (w.1.1,w.2) w.1.2)) := mf'.comp mg
  have sum := measurable_sum md' mi
  have integ := Measurable.lintegral_kernel_prod_right'
    (κ := P.comap (Prod.fst : Q × N → Q) measurable_fst) mj
  rw [lintegral_map mf' mf,lintegral_map mf' mg,
    lintegral_law _ md' mi,Measure.lintegral_compProd sum,
    Measure.lintegral_compProd mj,lintegral_law _ (D := pull D x) (fun n => mx (md n)) integ]
  apply lintegral_congr
  intro q
  have meas (n : Fibre D (x q)) :
      Measurable (fun r : R × R => f (F (q,r) n.val)) :=
    mi.comp (measurable_prodMk_left.prodMk measurable_const)
  exact lintegral_tsum (μ := P q) (fun n => (meas n).aemeasurable)

end Dynamics.Joint.Strip.Labels.Counted
