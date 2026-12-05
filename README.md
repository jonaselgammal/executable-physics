# executable-physics

A minimal Lean 4 prototype for the idea that a physics result should carry its
assumptions with it. It accompanies two notes, available at
<https://jonaselgammal.github.io/resources/executable-physics/>.

It contains one textbook result, the deceleration parameter of a universe with matter,
radiation and a cosmological constant,

    q = ½ (Ω_m + 2 Ω_r − 2 Ω_Λ),

proved in two different ways on top of [Physlib](https://github.com/leanprover-community/physlib).
Physical assumptions are named hypotheses, and the one step that is not proved
(Einstein equations ⇒ Friedmann equations) is a named axiom. Two small commands read
the finished proofs:

- `#assumptions T` prints the hypotheses and unproved steps that the proof of `T` uses.
- `#same_physics A B` fails unless `A` and `B` prove the same statement from the same
  assumptions and the same unproved steps.

## Run

Needs [elan](https://github.com/leanprover/elan). The first build downloads Mathlib's
cache and compiles the parts of Physlib that are used.

```bash
lake exe cache get
lake build
lake env lean AssumptionMap/FoundationChecks.lean
```

The last command prints

```
#same_physics OK: Found.Route.q_lambdaCDM_direct and Found.Route.q_lambdaCDM_via_sum
unproved steps: [Found.Admitted.einstein_to_friedmann]
assumptions, by stage:
  [Gravity] (hE) Assume.Gravity.einstein M Λ G c
  [Symmetry] (hiso) Assume.Symmetry.isotropic M
  [Symmetry] (hhom) Assume.Symmetry.homogeneous M
  [Content] (hC) Assume.Content.dustAndRadiation M Fm Fr c
  [Content] (hpf) Assume.Content.perfectFluid M
regularity conditions differing between the proofs:
  (hG) Regular.gravityNonzero G: used by Found.Route.q_lambdaCDM_via_sum only
  (hH) Regular.hubbleNonzero M t: used by Found.Route.q_lambdaCDM_via_sum only
```

## Files

| File | Content |
|---|---|
| `AssumptionMap/Record.lean` | the two commands |
| `AssumptionMap/Foundation.lean` | assumptions, the unproved step, the two proofs |
| `AssumptionMap/FoundationChecks.lean` | the check above |
| `AssumptionMap/FoundationNegative.lean` | a shortcut derivation that the check must reject |

## What this does not show

- The assumptions are opaque predicates. Most of the printed list is the premises of
  the single unproved step, which were written by hand. The machine does the
  bookkeeping.
- "Used" means the proof term mentions the hypothesis. That is not a proof that the
  result needs it.
- One proof avoids `H ≠ 0` only because Lean defines division by zero to be zero.
- Approximations, numerics and data, which the notes are mostly about, are not here.

## Licence

MIT, see `LICENSE`.
