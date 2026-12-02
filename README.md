# Real-Character Kernels of Finite 2-Groups with Elementary Abelian Center (MathOverflow 414333)

Lean 4 disproof of [MathOverflow 414333](https://mathoverflow.net/questions/414333) (Tom Wilde, January 2022), asking whether the intersection $K(G) = \bigcap_{\chi = \overline{\chi}} \ker \chi$ of all real-valued complex irreducible character kernels is abelian for every finite $2$-group $G$ whose center $Z(G)$ has exponent $2$.

## Main Theorems (`Mathoverflow414333.lean`)

- `Mathoverflow414333.mathoverflow_414333`: disproves the universal claim.
- `Mathoverflow414333.exists_counterexample_card_two_pow_25`: constructs an explicit finite $2$-group $G$ of order $2^{25}$ with $g^2 = 1$ for all $g \in Z(G)$ and non-abelian $K(G)$.
- `Mathoverflow414333.exists_realKernel_derivedSeries_ne_bot`: for every $d \ge 0$, constructs a finite $2$-group $G$ with elementary abelian center and $K(G)^{(d)} \neq 1$.
- `Mathoverflow414333.exists_realKernel_lowerCentralSeries_ne_bot`: for every $c \ge 0$, constructs a finite $2$-group $G$ with elementary abelian center and $\gamma_{c+1}(K(G)) \neq 1$.

All theorems use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no `native_decide`. The accompanying paper is in `paper/mathoverflow_414333.pdf`.

## Verification

```bash
lake build Challenge Solution
```

AI disclosure: developed with Gemini (Google DeepMind). Licensed under Apache-2.0.
