import Dynamics.SixthGrid
import Dynamics.SixthUngroupProjection
import Dynamics.SixthUngroupSupport

/-! # Both operator orderings on the actual singleton grid -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
open Plane Plane.Shared
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

variable {I : Type} {S : Scheme} {D : Layout S I}
  (a : Axis D) (B : Obj D) (i j : D.support) (t : Others i) (l : Others j)

theorem grid_two_orders (sat : Saturated D B) (closed : a.ClosedTests)
    (card : 3 ≤ Fintype.card D.support) :
    ∀ᵐ w ∂(B.val.base.L 2).μ,
      TwoOrders ((B.val.base.L 2).posterior w)
        (a.grid_i B i j t l) (a.grid_j B i j t l) (a.grid_c B i j t l) (a.grid_d B i j t l)
        (a.grid_x B i j t l) (a.grid_y B i j t l) (a.grid_z B i j t l) (a.grid_t B i j t l)
        (a.grid_corner B i j t l) := by
  obtain ⟨hi,hj,hc,hd,hx,hy,hz,ht,hr,ei,ej,ec,ed,ex,ey,ez,et,er⟩ := a.grid B i j t l
  exact a.full_grid B 0 sat closed (remainder_groups' card t) (remainder_groups' card l)
    hi hj hc hd hx hy hz ht hr ei ej ec ed ex ey ez et er

end Dynamics.JointRotation.Join.Saturation.Inverse.Ordered.Axis
