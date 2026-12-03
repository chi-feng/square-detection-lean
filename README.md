# square-detection-lean

Lean 4 proofs, with Mathlib, of two counting identities for squares in a 0–1 matrix.

A matrix of side `n` is given by the finite set `S` of its ones, a subset of `[0, n) × [0, n)` in (row, column) coordinates. All three theorems are in [`SquareDetection/Basic.lean`](SquareDetection/Basic.lean).

```lean
theorem axisSum_eq (n B : ℕ) (hB : 2 * n ≤ B ^ 4) (S : Finset (ℤ × ℤ)) (hS : S ⊆ box n) :
    axisSum B S = S.card + 2 * (axisSquares n S).card

theorem allSum_eq (n : ℕ) (S : Finset (ℤ × ℤ)) (hS : S ⊆ box n) :
    allSum n S = (allSquares n S).card

theorem cornerSet_injective (w w' : ℤ × ℤ × ℤ × ℤ)
    (hw : 0 ≤ w.2.2.1 ∧ 0 < w.2.2.2) (hw' : 0 ≤ w'.2.2.1 ∧ 0 < w'.2.2.2)
    (h : cornerSet w = cornerSet w') : w = w'
```

- `axisSquares n S` is the set of axis-aligned squares `(i, j, k)`, `k ≥ 1`, whose four corners are in `S`.
- `allSquares n S` is the set of squares of every orientation whose four corners are in `S`. Each square is named by a corner `p` and an edge vector `v` with `v₁ ≥ 0` and `v₂ > 0`; `cornerSet_injective` says that this name is unique.
- `axisSum` and `allSum` are sums over four indices of a product of four 0–1 factors, and each factor ignores one of the four indices. A sum of that form is the number of 4-hypercliques in a 4-partite 3-uniform hypergraph. In `axisSum` each index ranges over `B ^ 3` values, so `n ^ (3/4)` values up to a constant when `B ^ 4` is about `2 * n`.

The proofs cover these identities only. Nothing about running time is formalized.

## Note

- [note/note.pdf](note/note.pdf)
- [note/note.tex](note/note.tex)

## Background

Deciding whether `axisSquares n S` is nonempty is the Square Detection problem of Dudek, Fischer, Gokaj, Jin, Künnemann, Mao and Redžić ([arXiv:2603.28843](https://arxiv.org/abs/2603.28843), Problem 6.1). Algorithms that count 4-hypercliques in 3-uniform hypergraphs in subquartic time are in [arXiv:2611.06813](https://arxiv.org/abs/2611.06813), [arXiv:2611.03880](https://arxiv.org/abs/2611.03880) and [arXiv:2611.05082](https://arxiv.org/abs/2611.05082).

## Checking the proofs

```sh
lake exe cache get
lake build
lake env lean SquareDetection/Axioms.lean
```

The last command prints the axioms each theorem depends on. They are `propext`, `Classical.choice` and `Quot.sound`.

`python3 statement_check.py` evaluates the definitions of `axisSum` and `allSum` in Python and compares them with brute force on small matrices.

## Credits

GPT-6.2 Astra (OpenAI) found the two reductions. Claude (Anthropic) wrote the Lean statements and proofs.
