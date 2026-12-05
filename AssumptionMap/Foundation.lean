import Physlib.Cosmology.FLRW.FriedmannSolution
import Physlib.Cosmology.FLRW.SpecificCases.RadiationDominated

/-!
The deceleration parameter of a universe with dust, radiation and a cosmological
constant, `q = ½ (Ω_m + 2 Ω_r − 2 Ω_Λ)`, proved in two ways from named assumptions.

Assumptions live in `Assume.<Stage>`, mathematical side conditions in `Regular`.
Physlib has no general relativity, so the step from the Einstein equations to the
Friedmann equations is the axiom `Admitted.einstein_to_friedmann`. Everything after
it is proved by Physlib.
-/

noncomputable section

open Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation

namespace Found

/-- A spacetime with its matter content. -/
opaque Spacetime : Type

instance : Nonempty FLRW := ⟨FLRW.radiationDominated ⟨1⟩ (by norm_num)⟩
instance : Nonempty CosmicFluid := ⟨CosmicFluid.empty⟩

opaque EinsteinEquations : Spacetime → ℝ → ℝ → SpeedOfLight → Prop
opaque Homogeneous : Spacetime → Prop
opaque Isotropic : Spacetime → Prop
opaque PerfectFluid : Spacetime → Prop
/-- The FLRW description of a homogeneous, isotropic spacetime. -/
opaque frw : Spacetime → FLRW
/-- Energy density and pressure of the perfect fluid. -/
opaque fluid : Spacetime → CosmicFluid

namespace Assume

/-- The Einstein equations hold, with cosmological constant `Λ`. -/
def Gravity.einstein (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight) : Prop :=
  EinsteinEquations M Λ G c

def Symmetry.homogeneous (M : Spacetime) : Prop := Homogeneous M

def Symmetry.isotropic (M : Spacetime) : Prop := Isotropic M

def Content.perfectFluid (M : Spacetime) : Prop := PerfectFluid M

/-- The fluid is pressureless dust `Fm` plus radiation `Fr` (`p = ρc²/3`). -/
def Content.dustAndRadiation (M : Spacetime) (Fm Fr : CosmicFluid) (c : SpeedOfLight) :
    Prop :=
  (∀ s, (fluid M).ρ s = Fm.ρ s + Fr.ρ s) ∧ (∀ s, (fluid M).p s = Fm.p s + Fr.p s) ∧
    Fm.p = barotropicPressure 0 Fm.ρ c ∧ Fr.p = barotropicPressure (1 / 3) Fr.ρ c

end Assume

namespace Regular
def inDomain (M : Spacetime) (t : Time) : Prop := t ∈ (frw M).I
def gravityNonzero (G : ℝ) : Prop := G ≠ 0
def hubbleNonzero (M : Spacetime) (t : Time) : Prop := hubbleConstant (frw M).a t ≠ 0
end Regular

/-- Not proved: a homogeneous, isotropic spacetime filled with a perfect fluid, in which
the Einstein equations hold, solves the Friedmann equations. -/
axiom Admitted.einstein_to_friedmann (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight)
    (hE : Assume.Gravity.einstein M Λ G c) (hhom : Assume.Symmetry.homogeneous M)
    (hiso : Assume.Symmetry.isotropic M) (hpf : Assume.Content.perfectFluid M) :
    (frw M).FriedmannSolution (fluid M) Λ G c

/-- Physlib's ΛCDM lemma. -/
theorem Route.q_lambdaCDM_direct (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight)
    (Fm Fr : CosmicFluid) (t : Time)
    (hE : Assume.Gravity.einstein M Λ G c) (hhom : Assume.Symmetry.homogeneous M)
    (hiso : Assume.Symmetry.isotropic M) (hpf : Assume.Content.perfectFluid M)
    (hC : Assume.Content.dustAndRadiation M Fm Fr c)
    (ht : Regular.inDomain M t) (hG : Regular.gravityNonzero G)
    (hH : Regular.hubbleNonzero M t) :
    decelerationParameter (frw M).a t = 1 / 2 * ((frw M).densityParameter Fm G t
      + 2 * (frw M).densityParameter Fr G t - 2 * (frw M).lambdaDensityParameter Λ c t) := by
  obtain ⟨hρ, hp, hm, hr⟩ := hC
  exact (Admitted.einstein_to_friedmann M Λ G c hE hhom hiso hpf).decelerationParameter_lambdaCDM
    hρ hp hm hr ht

/-- Λ as a third fluid with `w = −1`, then `q = ½ Σ Ω_i (1 + 3 w_i)`. -/
theorem Route.q_lambdaCDM_via_sum (M : Spacetime) (Λ G : ℝ) (c : SpeedOfLight)
    (Fm Fr : CosmicFluid) (t : Time)
    (hE : Assume.Gravity.einstein M Λ G c) (hhom : Assume.Symmetry.homogeneous M)
    (hiso : Assume.Symmetry.isotropic M) (hpf : Assume.Content.perfectFluid M)
    (hC : Assume.Content.dustAndRadiation M Fm Fr c)
    (ht : Regular.inDomain M t) (hG : Regular.gravityNonzero G)
    (hH : Regular.hubbleNonzero M t) :
    decelerationParameter (frw M).a t = 1 / 2 * ((frw M).densityParameter Fm G t
      + 2 * (frw M).densityParameter Fr G t - 2 * (frw M).lambdaDensityParameter Λ c t) := by
  obtain ⟨hρ, hp, hm, hr⟩ := hC
  have h := Admitted.einstein_to_friedmann M Λ G c hE hhom hiso hpf
  have h0 := (friedmannSolution_iff_addCosmologicalConstant hG).mp h
  have hq := h0.decelerationParameter_eq_sum (n := 3)
    (Fi := ![Fm, Fr, CosmicFluid.empty.addCosmologicalConstant Λ G c])
    (w := ![0, 1 / 3, -1]) hG
    (fun s => by
      simp [Fin.sum_univ_three, CosmicFluid.addCosmologicalConstant, CosmicFluid.empty,
        hρ s])
    (fun s => by
      simp [Fin.sum_univ_three, CosmicFluid.addCosmologicalConstant, CosmicFluid.empty,
        hp s])
    (fun i => by
      fin_cases i
      · simpa using hm
      · simpa using hr
      · funext s
        simp [CosmicFluid.addCosmologicalConstant, CosmicFluid.empty, barotropicPressure,
          cosmologicalConstantPressure])
    ht hH
  rw [hq, (frw M).lambdaDensityParameter_eq_densityParameter hG t]
  simp [Fin.sum_univ_three]
  ring

end Found
