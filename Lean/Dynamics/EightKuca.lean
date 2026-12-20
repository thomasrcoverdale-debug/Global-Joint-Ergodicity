import Dynamics.EightEigenLimit
import Dynamics.EightEigenNecessary
import Dynamics.EightProblems
import Dynamics.EightAEQuestions

/-! # Kuca Problem 1 in the eigenfunction definition of equidistribution
The right side tests nonergodic eigenfunctions on all commuting systems.
The left side only tests individually ergodic transformations. -/
namespace Dynamics.JointRotation.Sequences
variable {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ)

/-- Global equidistribution is equivalent to the full real exponential test. -/
theorem equidistribution_iff : GoodForEquidistribution a ↔ AllPhases a :=
  (show GoodForEquidistribution a ↔ Fourier a from
    ⟨good_necessary,good_sufficient⟩).trans (allPhases_iff a).symm

/-- Kuca Problem 1 with Definitions 1.10(ii), 2.3 and B.1. -/
theorem kuca_problem_1 : ClassCommuting a ↔ GoodForEquidistribution a :=
  (kuca_problem_1_phases a).trans (equidistribution_iff a).symm

/-- Equivalent formulation using all probability spaces for the joint
test and only almost-everywhere inverse and commutation identities. -/
theorem kuca_problem_1_ae : AECommuting a ↔ GoodForEquidistribution a :=
  (kuca_ae a).trans (equidistribution_iff a).symm

end Dynamics.JointRotation.Sequences
