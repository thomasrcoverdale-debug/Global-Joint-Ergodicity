import Dynamics.SevenOrbitLabels

/-! # The action laws on the counted label space -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
open Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1200
variable {U Q Y I N Γ : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I] [AddCommGroup Γ]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {P : Γ → U → U} {T : Γ → Y ≃ᵐ Y}

theorem Motion.index_zero {t : U} (h : Motion ρ κ L D E t (P 0 t) (T 0))
    (p : P 0 t = t) (r : ∀ y, T 0 y = y) {n : Option N} (hn : eligible ρ D E A t n) :
    timeLabel ρ κ L D E A (P 0) (T 0) (t,n) = (t,n) := by
  refine Prod.ext p (h.index_eq (A := A) (n := n) ?_ ?_)
  · rwa [p]
  · simp only [r]
    exact LineEq.refl

theorem Motion.index_add {t : U} {g k : Γ} (pos : 0 < ρ A)
    (h : Motion ρ κ L D E t (P (g+k) t) (T (g+k)))
    (hk : Motion ρ κ L D E t (P k t) (T k))
    (hg : Motion ρ κ L D E (P k t) (P g (P k t)) (T g))
    (p : P (g+k) t = P g (P k t)) (r : ∀ y, T (g+k) y = T g (T k y))
    {n : Option N} (hn : eligible ρ D E A t n) :
    timeLabel ρ κ L D E A (P (g+k)) (T (g+k)) (t,n) =
      timeLabel ρ κ L D E A (P g) (T g) (timeLabel ρ κ L D E A (P k) (T k) (t,n)) := by
  obtain ⟨hm,em⟩ := hk.index_line pos hn
  obtain ⟨hl,el⟩ := hg.index_line pos hm
  refine Prod.ext p (h.index_eq (A := A) (n := n) ?_ ?_)
  · rw [p]
    exact hl
  · simp only [r]
    exact (el.pull hk.map).trans em

variable [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)] [SFinite ρ]

theorem FixedBase.timeLabel_laws (h : FixedBase ν ρ κ ξ e K π L D W E)
    (ha : MeasurableSet A) (pos : 0 < ρ A) (mp : ∀ g, MeasurePreserving (P g) ν ν)
    (motion : ∀ᵐ t ∂ν, ∀ g, Motion ρ κ L D E t (P g t) (T g))
    (po : ∀ t, P 0 t = t) (tz : ∀ y, T 0 y = y)
    (pa : ∀ g k t, P (g+k) t = P g (P k t)) (ta : ∀ g k y, T (g+k) y = T g (T k y)) :
    let M := Counted.law ν (domains ρ D E A)
    let σ := fun g => timeLabel ρ κ L D E A (P g) (T g)
    (∀ g, MeasurePreserving (σ g) M M) ∧ (∀ᵐ z ∂M, σ 0 z = z) ∧
      ∀ g k, ∀ᵐ z ∂M, σ (g+k) z = σ g (σ k z) := by
  have md : ∀ n, MeasurableSet (domains ρ D E A n) := eligible_measurable h.sets h.dom ha
  have lift {p : U → Prop} (hp : ∀ᵐ t ∂ν, p t) :
      ∀ᵐ z ∂Counted.law ν (domains ρ D E A), p z.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hp)
  refine ⟨fun g => h.timeLabel_pres ha pos (mp g) (motion.mono fun _ ht => ht g),?_,?_⟩
  · filter_upwards [lift motion,Counted.supported ν md] with z hz hn
    exact Motion.index_zero (P := P) (T := T) (hz 0) (po _) tz hn
  · intro g k
    filter_upwards [lift motion,lift ((mp k).quasiMeasurePreserving.ae motion),Counted.supported ν md]
      with z hz hs hn
    exact Motion.index_add (P := P) (T := T) (g := g) (k := k) pos (hz _) (hz k) (hs g) (pa _ _ _) (ta _ _) hn

end Dynamics.JointRotation.Join.Profiles
