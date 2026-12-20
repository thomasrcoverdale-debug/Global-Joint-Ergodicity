import Dynamics.SixthLatticeIndependent

/-! # Treat a pinned member of the retained family as the anchor

Keep the marked position. Restriction preserves the original fibre groups
and the marked square and places no new condition on the coefficient
of the pinned function. -/
open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped Classical
noncomputable section

namespace Dynamics.JointRotation.Join
open Dynamics.Joint.Strip Dynamics.Joint.Strip.Labels
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 1400

namespace Pin
variable {J U Y : Type} [Fintype J] (D : Setting J U)

abbrev Rest (a : J) := ↥((univ : Finset J).erase a)

def drop (a : J) (h : D.i ≠ a) : Setting (Rest a) U where
  C := {
    I := fun j => D.C.I j
    finite := fun j => D.C.finite j
    θ := fun j => D.C.θ j
    dense := fun j => D.C.dense j
    d := fun j => D.C.d j
    q := fun j => D.C.q j
    pos := fun j => D.C.pos j }
  r := fun j => D.r j
  hr := fun j => D.hr j
  hs := fun j => D.hs j
  i := ⟨D.i,mem_erase.mpr ⟨h,mem_univ _⟩⟩
  H := D.H
  Q := D.Q
  I := D.I
  metric := D.metric
  comm := D.comm
  label := D.label
  act := D.act
  iso := D.iso
  name := D.name
  T := fun j => D.T j
  S := fun j => D.S j
  R := fun j => D.R j
  b := fun j => D.b j
  c := fun j => D.c j
  ε := fun j => D.ε j
  ep := fun j => D.ep j
  f := D.f
  anchor := D.anchor

variable [MeasurableSpace U] [MeasurableSpace Y]
    {μ : Measure U} {κ : Kernel U Y} {u : Y → U}
    {χ f : J → Y → ℂ} {R : J → ℤ → Y ≃ᵐ Y}
    (d : FibreTransport D μ κ u χ f R)

def restTransport (a : J) (h : D.i ≠ a) :
    FibreTransport (drop D a h) μ κ u (fun j => χ j.val) (fun j => f j.val)
      (fun j => R j.val) where
  read := d.read
  rep := d.rep
  pick := fun j => d.pick j.val
  meas := d.meas
  bnd := d.bnd
  unit := d.unit
  mul := d.mul
  center := d.center
  zero := fun j => d.zero j.val
  selected := d.selected.mono fun _ h j => h j.val
  move := d.move.mono fun _ h j => h j.val

include d in
theorem anchor (a : J) (h : D.i ≠ a) :
    (restTransport D d a h).Anchor (lineProjection κ u (χ a) (f a)) (d.pick a) := by
  filter_upwards [d.read,d.selected] with v hv sel
  by_cases z : lineCoefficient κ (χ a) (f a) v = 0
  · refine ⟨0,?_⟩
    filter_upwards [hv] with y hy
    rw [lineProjection,hy,z,zero_mul,zero_mul]
  · obtain ⟨c,_,eq⟩ := (sel a z).2
    refine ⟨lineCoefficient κ (χ a) (f a) v * c,?_⟩
    filter_upwards [hv,eq] with y hy he
    rw [lineProjection,hy,he,mul_assoc]
    rfl

end Pin
end Dynamics.JointRotation.Join
