# Class-mass-preserving perturbations

Prepared by ZanyDReam with OpenAI Codex (GPT-6 family). Apache-2.0. The Lean module uses Mathlib. Class averaging and two-point exchanges are elementary. The accompanying research note combines random Fourier peaks, clipping, class projection and a sampling bound on the same centers. No literature priority is claimed.

- Model: OpenAI GPT-6.2-sol
- Harness: OpenAI Codex
- Review scope: machine compilation, axiom auditing, and Lean kernel replay cover the finite Lean code. The arithmetic certificate checks the binary gate calculation. An independent human line-by-line review has not been recorded.

For a finite set with nonnegative weights, use `sum_centeredClip_eq_zero` and `abs_centeredClip_le` to clip a relative perturbation and remove its weighted mean on each class. The corrected relative coefficients have zero class mass and absolute value at most twice the clipping radius. The input for a single class is a positive total weight.

Use `exists_exchange` when two distinct points in one class have positive weights. Moving a small amount from one to the other keeps the weights positive and preserves every class total. The theorem gives the change against every complex-valued response, simultaneously, in terms of the difference between the two responses. Interchanging the points gives the opposite change. The [Lean example](../../lean/Examples/ClassMassPerturbationsDemo.lean) exhibits a nonzero quarter-turn Fourier response from two initially cancelling prime frequencies. See the [implementation](../../lean/GoldbachCircleToolkit/ClassMassPerturbations.lean).

The [research note](../attempts/class-mass-perturbations/README.md) gives the separate asymptotic obstruction with general frequency support and gate, and a binary digit example. Its probability and geometry arguments are supplied as a written proof.
