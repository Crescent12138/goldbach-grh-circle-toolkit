# Shared half-circle refinement

Prepared by ZanyDReam with OpenAI Codex (GPT-6 family). Apache-2.0. The finite Lean proofs use Mathlib. This combines half-circle collision counts, nonnegative weighted averaging and a signed upper bound for a diagonal sum. Character orthogonality, the cyclic-image argument and averaging are standard ingredients. The contribution is their quantitative assembly and the Lean interfaces. No literature priority is claimed.

- Model: OpenAI GPT-6.2-sol
- Harness: OpenAI Codex
- Review scope: machine compilation, axiom auditing, and Lean kernel replay cover the finite code and examples. An independent human line-by-line review has not been recorded.

## How to use this tool

Suppose each row has finitely many distinct characters and an existing partition of the characters. Attach nonnegative mass to each ordered pair of different characters in the same cell. The rows may have different groups and weights. Choose one common group element and one common half-circle cut, then split each old cell by the two half-circles containing the character values at that element. Some choice leaves at most `5/9` of the total pair mass in common cells.

In Lean, `HalfCircleCollision.gridCollisions_card_le` proves the cyclic grid bound, `exists_shared_cut` accepts any finite common law with the stated pairwise domination, and `SignedBucketBound.gap_eq_sum_offDiagonal` identifies the surplus of a signed upper bound with nonnegative pair masses. The [demo](../../lean/Examples/SharedHalfCircleDemo.lean) verifies sharpness on the order-three grid and a common choice for weighted rows. See the [implementation](../../lean/GoldbachCircleToolkit/SharedHalfCircle.lean).

## Choosing a common law

Let the character groups be finite abelian groups \(G_r\) reached by surjective homomorphisms from a common finite abelian group \(G\). One can always choose their direct product. For unit groups of several integer moduli, the units modulo their least common multiple give another choice.

Take a uniform \(b\in G\), evaluate each character at its row image, and use an independent uniform cut \(k/(2N)\), where \(N\) is a positive multiple of the exponent of \(G\). Label a character by whether its argument after subtracting the cut belongs to the half-open interval \([0,1/2)\) modulo 1. For two distinct characters the ratio has order \(d\ge2\), so its evaluation is uniform over the \(d\)-th roots of unity. For a fixed relative phase \(j/d\), the cut separates them on exactly the fraction \(2\min(j,d-j)/d\) of the grid. Indeed, the two half-circle intervals of cut points have symmetric difference consisting of two half-open arcs of length \(\min(j,d-j)/d\), with endpoints on the grid. Averaging over \(j\) yields collision probability \(1/2\) for even \(d\) and \(1/2+1/(2d^2)\) for odd \(d\). Weighting by the given nonnegative pair masses and summing proves the common-choice bound. This paragraph supplies the finite-group application of the Lean interface.

For complex lists \(x_i,y_i\) in one cell, use the pair mass \(|x_i||y_j|+\operatorname{Re}(x_i y_j)\). The sum over ordered off-diagonal pairs is the surplus of the signed upper bound

\[
\operatorname{Re}\left((\sum_i x_i)(\sum_j y_j)\right)
 + \sum_{i\ne j}|x_i||y_j|
\]

over \(\operatorname{Re}\sum_i x_i y_i\). Refinement deletes exactly the separated pairs. Iterating gives a factor \((5/9)^k\) on that surplus after \(k\) choices. The diagonal value itself requires separate control.
