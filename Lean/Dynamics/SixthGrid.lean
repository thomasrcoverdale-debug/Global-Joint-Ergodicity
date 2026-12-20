import Dynamics.SixthOutside
import Dynamics.SixthPolarEnd
import Dynamics.SixthPolarCross
import Dynamics.SixthRange
import Dynamics.SixthUngroupGrid

/-! # Two orderings of one conditioned square
Use coordinates with the marked entry in the corner. In the second
ordering the marked entry lies at the intersection of the two edge
operators, with the same variables and underlying measure. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Plane.Shared
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
variable {Ω I J C D X Y Z T V : Type}
  [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace T] [MeasurableSpace V]

def frame (i : Ω → I) (j : Ω → J) (c : Ω → C) (d : Ω → D) (w : Ω) :=
  ((i w,j w),(c w,d w))

theorem frame_meas {i : Ω → I} {j : Ω → J} {c : Ω → C} {d : Ω → D}
    (hi : Measurable i) (hj : Measurable j) (hc : Measurable c) (hd : Measurable d) :
    Measurable (frame i j c d) := (hi.prodMk hj).prodMk (hc.prodMk hd)

def GridOrder (μ : Measure Ω) (i : Ω → I) (j : Ω → J) (c : Ω → C) (d : Ω → D)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (t : Ω → T) (r : Ω → V) : Prop :=
  OperatorSquare μ (frame i j c d) (fun u => u.1.1) (fun u => u.1.2)
    (fun u => u.2.1) (fun u => u.2.2) x y z t ∧ Cut.OutsideLaw μ i j c d r

def TwoOrders (μ : Measure Ω) (i : Ω → I) (j : Ω → J) (c : Ω → C) (d : Ω → D)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (t : Ω → T) (r : Ω → V) : Prop :=
  GridOrder μ i j c d x y z t r ∧ GridOrder μ c x j t r d i y z ∧
  Stationary.ProductLaw μ x y ∧ Stationary.ProductLaw μ i y ∧ Stationary.ProductLaw μ d t

end Dynamics.JointRotation.Plane.Shared
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1900
set_option synthInstance.maxHeartbeats 130000

theorem Groups.cycle {M : Type} {s P A B : Finset M} (h : Groups s P A B) :
    Groups s B P A :=
  ⟨h.pb.symm,h.ab.symm,h.pa,by rw [Finset.union_comm]; exact h.upb,
    by rw [Finset.union_comm]; exact h.uab,h.upa⟩

theorem Groups.flip {M : Type} {s P A B : Finset M} (h : Groups s P A B) :
    Groups s A P B :=
  ⟨h.pa.symm,h.ab,h.pb,by rw [Finset.union_comm]; exact h.upa,h.uab,h.upb⟩

variable {M : Type} {S : Scheme} {D : Layout S M} (a : Axis D) (X : Obj D) (n : ℕ)
   {I J C E W Y Z T V : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C]
   [MeasurableSpace E] [MeasurableSpace W] [MeasurableSpace Y] [MeasurableSpace Z]
   [MeasurableSpace T] [MeasurableSpace V]
   [StandardBorelSpace I] [StandardBorelSpace J] [StandardBorelSpace C] [StandardBorelSpace E]
   [StandardBorelSpace W] [StandardBorelSpace Y] [StandardBorelSpace Z] [StandardBorelSpace T]
   [StandardBorelSpace V]
   {i : (X.val.base.L (n+2)).X → I} {j : (X.val.base.L (n+2)).X → J}
   {c : (X.val.base.L (n+2)).X → C} {d : (X.val.base.L (n+2)).X → E}
   {x : (X.val.base.L (n+2)).X → W} {y : (X.val.base.L (n+2)).X → Y}
   {z : (X.val.base.L (n+2)).X → Z} {t : (X.val.base.L (n+2)).X → T}
   {r : (X.val.base.L (n+2)).X → V} {P A B R L N : Finset M}
   (sat : Saturated D X) (closed : a.ClosedTests)
   (rows : Groups D.support P A B) (cols : Groups D.support R L N)
   (hi : Measurable i) (hj : Measurable j) (hc : Measurable c) (hd : Measurable d)
   (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (ht : Measurable t)
   (hr : Measurable r)
   (ei : obs i = a.entry X n A R) (ej : obs j = a.entry X n B R)
   (ec : obs c = a.entry X n P L) (ed : obs d = a.entry X n P N)
   (ex : obs x = a.entry X n A L) (ey : obs y = a.entry X n A N)
   (ez : obs z = a.entry X n B L) (et : obs t = a.entry X n B N)
   (er : obs r = a.entry X n P R)

private theorem info_full (P : Finset M) : obs (a.fullRows X n P) = block (a.slice X (n+1)) P := by
  have m : Measurable[obs (a.fullRows X n P)] (a.fullRows X n P) :=
    Measurable.of_comap_le le_rfl
  refine le_antisymm (Measurable.comap_le ?_) (iSup_le fun j => ((measurable_pi_apply j).comp m).comap_le)
  letI : MeasurableSpace (X.val.base.L (n+2)).X := block (a.slice X (n+1)) P
  exact measurable_pi_lambda _ fun j => Measurable.of_comap_le (le_iSup (fun k : P => a.slice X (n+1) k) j)

include sat closed rows cols hi hj hc hd hx hy hz ht hr ei ej ec ed ex ey ez et er in
theorem grid_order :
    ∀ᵐ w ∂(X.val.base.L (n+2)).μ,
      GridOrder ((X.val.base.L (n+2)).posterior w) i j c d x y z t r := by
  letI : Nonempty (X.val.base.L (n+2)).X :=
    ⟨(ae_of_all (X.val.base.L (n+2)).μ fun _ => trivial).exists.choose⟩
  letI : Nonempty W := Nonempty.map x inferInstance
  letI : Nonempty Y := Nonempty.map y inferInstance
  letI : Nonempty Z := Nonempty.map z inferInstance
  letI : Nonempty T := Nonempty.map t inferInstance
  have op : ∀ᵐ w ∂(X.val.base.L (n+2)).μ, OperatorSquare
      (condExpKernel (X.val.base.L (n+2)).μ (X.val.base.L (n+2)).H w)
      (frame i j c d) (fun u => u.1.1) (fun u => u.1.2)
      (fun u => u.2.1) (fun u => u.2.2) x y z t := by
    apply condition_field (μ := (X.val.base.L (n+2)).μ)
      (P := fun ν => OperatorSquare ν (frame i j c d) (fun u => u.1.1) (fun u => u.1.2)
        (fun u => u.2.1) (fun u => u.2.2) x y z t) (X.val.base.L (n+2)).sub
    intro Q mQ q hq full
    have outside : obs (frame i j c d) ≤ a.exterior X n P R := by
      unfold frame
      simp only [obs_pair,ei,ej,ec,ed]
      exact sup_le (sup_le (a.entry_column X n A R) (a.entry_column X n B R) |>.trans le_sup_right)
        ((sup_le (a.entry_row X n P L) (a.entry_row X n P N)).trans
          (le_sup_right.trans le_sup_left))
    exact fixed_grouped_square (a := a) (X := X) (n := n) sat closed rows cols hq
      (frame_meas hi hj hc hd) measurable_fst.fst measurable_fst.snd
      measurable_snd.fst measurable_snd.snd hx hy hz ht (a.fullRows_meas X n P)
      (restrictRows_meas X n P R) full outside (a.info_full X n P) (a.packed_obs X n P R)
      ei ej ec ed ex ey ez et
  exact op.and (a.outside_law X n sat closed rows cols hi hj hc hd hr ei ej ec ed er)

include sat closed rows cols hi hj hc hd hx hy hz ht hr ei ej ec ed ex ey ez et er in
theorem full_grid :
    ∀ᵐ w ∂(X.val.base.L (n+2)).μ,
      TwoOrders ((X.val.base.L (n+2)).posterior w) i j c d x y z t r := by
  letI : Nonempty (X.val.base.L (n+2)).X :=
    ⟨(ae_of_all (X.val.base.L (n+2)).μ fun _ => trivial).exists.choose⟩
  have pairs : ∀ᵐ w ∂(X.val.base.L (n+2)).μ,
      let ν := condExpKernel (X.val.base.L (n+2)).μ (X.val.base.L (n+2)).H w
      Stationary.ProductLaw ν x y ∧ Stationary.ProductLaw ν i y ∧ Stationary.ProductLaw ν d t := by
    apply condition_field (μ := (X.val.base.L (n+2)).μ)
      (P := fun ν => Stationary.ProductLaw ν x y ∧ Stationary.ProductLaw ν i y ∧
        Stationary.ProductLaw ν d t) (X.val.base.L (n+2)).sub
    intro Q mQ q hq full
    have xy : a.Separated X n (obs x) (obs y) := by
      rw [ex,ey]; exact a.separated_col X n A cols.ab cols.uab
    have iy : a.Separated X n (obs i) (obs y) := by
      rw [ei,ey]; exact a.separated_col X n A cols.pb cols.upb
    have dt : a.Separated X n (obs d) (obs t) := by
      rw [ed,et]; exact a.separated_row X n N rows.pb rows.upb
    exact (xy.pair sat closed hq full hx hy).and
      ((iy.pair sat closed hq full hi hy).and (dt.pair sat closed hq full hd ht))
  have normal := a.grid_order X n sat closed rows cols hi hj hc hd hx hy hz ht hr ei ej ec ed ex ey ez et er
  have swapped := a.grid_order X n sat closed rows.cycle cols.flip hc hx hj ht hr hd hi hy hz
    ec ex ej et er ed ei ey ez
  exact normal.and (swapped.and pairs)

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
