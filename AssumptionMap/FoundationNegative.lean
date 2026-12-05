import AssumptionMap.Record
import AssumptionMap.Foundation

/-! `#same_physics` must reject a derivation that reaches the result through a different
unproved step, here an axiom that simply asserts it. -/

noncomputable section
open Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation

namespace Found.NegativeTest

axiom Admitted.q_lambdaCDM_shortcut (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight)
    (Fm Fr : CosmicFluid) (t : Time)
    (hE : Assume.Gravity.einstein M Λ G c) (hhom : Assume.Symmetry.homogeneous M)
    (hiso : Assume.Symmetry.isotropic M) (hpf : Assume.Content.perfectFluid M)
    (hC : Assume.Content.dustAndRadiation M Fm Fr c) :
    decelerationParameter (frw M).a t = 1 / 2 * ((frw M).densityParameter Fm G t
      + 2 * (frw M).densityParameter Fr G t - 2 * (frw M).lambdaDensityParameter Λ c t)

theorem Route.q_shortcut (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight)
    (Fm Fr : CosmicFluid) (t : Time)
    (hE : Assume.Gravity.einstein M Λ G c) (hhom : Assume.Symmetry.homogeneous M)
    (hiso : Assume.Symmetry.isotropic M) (hpf : Assume.Content.perfectFluid M)
    (hC : Assume.Content.dustAndRadiation M Fm Fr c)
    (_ht : Regular.inDomain M t) (_hG : Regular.gravityNonzero G)
    (_hH : Regular.hubbleNonzero M t) :
    decelerationParameter (frw M).a t = 1 / 2 * ((frw M).densityParameter Fm G t
      + 2 * (frw M).densityParameter Fr G t - 2 * (frw M).lambdaDensityParameter Λ c t) :=
  Admitted.q_lambdaCDM_shortcut M Λ G c Fm Fr t hE hhom hiso hpf hC

end Found.NegativeTest

open Found

/--
error: #same_physics FAILED for Found.Route.q_lambdaCDM_direct vs Found.NegativeTest.Route.q_shortcut:
  unproved steps differ:
    Found.Route.q_lambdaCDM_direct: [Found.Admitted.einstein_to_friedmann]
    Found.NegativeTest.Route.q_shortcut: [Found.NegativeTest.Admitted.q_lambdaCDM_shortcut]
-/
#guard_msgs in
#same_physics Route.q_lambdaCDM_direct NegativeTest.Route.q_shortcut
