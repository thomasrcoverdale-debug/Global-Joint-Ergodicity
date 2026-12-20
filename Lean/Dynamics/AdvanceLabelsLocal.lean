import Dynamics.AdvanceLabelsFree

/-! # Pointwise, rather than simultaneous, existence of corrections

The small motion can depend on the actual state. It need not have
the same value on other states or even be measurable. Commutativity
of the name actions transports it from the base to the reference
translate in each slot. The tests on the time strip can be chosen
before selecting any actual state.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped Classical
namespace Dynamics.Joint.Strip.Labels

theorem Carries.compose {A B C Q H : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup Q] [AddAction Q H]
    {u : A → H} {v : B → H} {w : C → H} {p q : Q}
    (h : Carries u v p) (k : Carries v w q) : Carries u w (q+p) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨e.trans f,fun a => ?_⟩
  change w (f (e a)) = _
  rw [hf,he,add_vadd]

namespace Setting
variable {J U : Type} [MeasurableSpace U] (D : Setting J U) (μ : Measure U)

/-- No displacement field is supplied. The isomorphism and the
correction can vary with the state and time. -/
structure LocalGeometry : Prop where
  mp : ∀ j n, MeasurePreserving (D.T j n) μ μ
  add : ∀ j k n u, D.T j (k+n) u = D.T j n (D.T j k u)
  coord : ∀ᵐ u ∂μ, ∃ h : D.H → ℝ, Continuous h ∧ (∀ a, 0 < h (D.name u a)) ∧
    Summable (fun a => (h (D.name u a)) ^ 2)
  shift : ∀ᵐ u ∂μ, ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n)
  localMotion : ∀ᵐ u ∂μ, ∀ j v, D.strip j v →
    let t := D.C.q j * v.1
    ∃ p : D.Q, Carries (D.name u) (D.name (D.T j t u)) p ∧
      ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 20

theorem local_of_geometry (h : D.Geometry μ) : D.LocalGeometry μ := by
  refine ⟨h.mp,h.add,h.good.mono (fun _ hu => hu.coord),
    h.good.mono (fun _ hu => hu.shift),?_⟩
  filter_upwards [h.good] with u hu j v hv
  exact ⟨D.R j _,hu.correct j v hv⟩

omit [MeasurableSpace U] in
/-- Closing a parallelogram transports any correction to the other
base point with no assumption on the chosen isomorphisms on labels. -/
private theorem move_correction (u : U)
    (sh : ∀ j n, Carries (D.name u) (D.name (D.T j n u)) (D.S j n))
    (j : J) (d t : ℤ) (p : D.Q) (h : Carries (D.name u) (D.name (D.T j t u)) p) :
    Carries (D.name (D.T j d u)) (D.name (D.T j (d+t) u)) p := by
  have hc := ((sh j d).back.compose h).compose ((sh j t).back.compose (sh j (d+t)))
  rwa [map_add,show D.S j d + D.S j t + -D.S j t + (p + -D.S j d) = p by abel] at hc

variable [Fintype J] [IsProbabilityMeasure μ]

/-- No reference shifts, rotation coordinate or state-independent
small motions occur among the inputs. -/
theorem local_colors {X : Type} (time : X → J → ℤ)
    (geo : D.LocalGeometry μ) (mark : D.Analytic μ) :
    ∃ (A : Type) (_ : Fintype A) (color : X → A), ∀ᵐ u ∂μ, ∀ a, ∀ support : Set X,
      support.Nonempty → (∀ x ∈ support, color x = a ∧ D.Sample u (time x)) →
      RotationData time support := by
  obtain ⟨A,fin,color,good⟩ := D.classes
  refine ⟨A,fin,fun x => color (time x),?_⟩
  have ff : ∀ᵐ u ∂μ, ∀ h, {i | D.name u i = h}.Finite := by
    filter_upwards [geo.coord] with u hu
    obtain ⟨h,m,p,s⟩ := hu
    exact finite_fibers _ h m p s
  have inf := D.packed_mark μ mark (geo.mp D.i) (geo.add D.i) ff
  have translated := ae_all_iff.mpr fun n => (geo.mp D.i n).quasiMeasurePreserving.ae inf
  filter_upwards [geo.coord,geo.shift,geo.localMotion,translated] with u hc sh loc hi a
    support hs sample
  obtain ⟨x,hx⟩ := hs
  let d := time x
  obtain ⟨base,pos,_⟩ := (sample x hx).2
  obtain ⟨h,cont,positive,summ⟩ := hc
  have select (j : J) (t : ℤ) : ∃ p : D.Q,
      (∃ v, D.strip j v ∧ t = D.C.q j * v.1) →
        Carries (D.name u) (D.name (D.T j t u)) p ∧
          ∀ k, dist (p +ᵥ D.c k) (D.c k) < D.ε k / 20 := by
    by_cases ht : ∃ v, D.strip j v ∧ t = D.C.q j * v.1
    · obtain ⟨v,hv,rfl⟩ := ht
      obtain ⟨p,hp⟩ := loc j v hv
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose R hr using select
  have corr (j : J) (v : Lattice (D.C.I j)) (hv : D.strip j v) :=
    hr j _ ⟨v,hv,rfl⟩
  refine RotationData.mk (D.rebase d).C D.r D.hr D.hs (D.name u) h cont positive summ
    (fun j n => D.I (D.T j n u)) (fun j n => D.name (D.T j n u))
    D.S R sh (fun j n => D.b j (D.T j n u)) D.c D.ε D.ep base ?_ D.i ?_ (D.anchor u) ?_
  · intro j v hv
    have he := corr j v hv
    exact ⟨he.1,D.move_correction u sh j (d j) _ _ he.1,he.2⟩
  · exact hi (d D.i) pos (R D.i) (fun v hv => (corr _ v hv).2 D.i)
  · intro y hy
    obtain ⟨v,he,valid,_,piece,_,z,l,hz,hl,zero⟩ := good _ d
      ((sample y hy).1.trans (sample x hx).1.symm) u (sample y hy).2 (sample x hx).2
    refine ⟨v,he,valid,piece,D.I u,inferInstance,D.name u,AddEquiv.refl _,
      fun _ => rfl,z,l,hz,?_,zero⟩
    intro j
    change D.name u (l j) = -D.S j (time y j) +ᵥ D.b j (D.T j (time y j) u)
    have e : D.S j (time y j) +ᵥ D.name u (l j) = D.b j (D.T j (time y j) u) := hl j
    rw [← e,← add_vadd,neg_add_cancel,zero_vadd]

end Setting
end Dynamics.Joint.Strip.Labels
