# Walraswap in Lean

A Lean 4 formalization of the [Walraswap paper](<Walraswap paper.pdf>).
Use `import Walraswap` to access all indexed results in the `Walraswap` namespace.

With Elan installed, run these commands from the repository root. The first
downloads mathlib’s precompiled dependencies. The second checks the proofs.

```sh
lake exe cache get
lake build
```

| Paper reference | Lean declaration | Module |
| --- | --- | --- |
| Notation, price spaces | `PriceVector`, `NonnegativePriceVector` | [PriceVector](Walraswap/PriceVector.lean) |
| Definition 2.1, supply function | `IsSupplyFunction` | [SupplyFunction](Walraswap/SupplyFunction.lean) |
| Proposition 2.2, sum of supply functions | `IsSupplyFunction.add` | [SupplyFunction](Walraswap/SupplyFunction.lean) |
| Proposition 2.3(a), degree-one homogeneity and vanishing at the origin | `IsSupplyFunction.value_scale`, `IsSupplyFunction.value_zero` | [SupplyFunction](Walraswap/SupplyFunction.lean) |
| Proposition 2.3(b), sign of the trade value at a zero token price | `IsSupplyFunction.value_nonpos_of_price_zero` | [SupplyFunction](Walraswap/SupplyFunction.lean) |
| Proposition 2.4, characterization of two-token supply functions | `Pairwise.isSupplyFunction_iff` | [Pairwise](Walraswap/Pairwise.lean) |
| Definition 2.5, exchanging the two tokens | `dual`, `dual_dual`, `IsResponse.dual` | [Response](Walraswap/Response.lean) |
| Examples 2.6(I–III), affine tails and piecewise linear responses | `isResponse_affine`, `HasAffineTails.isResponse`, `PiecewiseAffine.dual` | [Response](Walraswap/Response.lean) |
| Example 2.6(IV), continuous limit orders and their monotonicity | `PriceBand.sell`, `PriceBand.buy`, `PriceBand.antitone_dual_sell`, `PriceBand.dual_buy_not_monotone` | [LimitOrders](Walraswap/LimitOrders.lean) |
| Example 2.6(V), nonnegative response with a finite limit | `isResponse_of_nonneg_limit` | [Response](Walraswap/Response.lean) |
| Example 2.8, optimal reserves and the resulting affine supply | `ProductAMM.unique_maximum`, `ProductAMM.net_trades` | [ProductAMM](Walraswap/ProductAMM.lean) |
| Definition 2.9 and Proposition 2.10, support and restriction | `SupportedOn`, `SupportedOn.zero_off`, `Tokens.restrict_eq`, `Tokens.isSupplyFunction_restrict` | [Support](Walraswap/Support.lean) |
| Lemma 2.11, extension by zero | `Tokens.isSupplyFunction_extend`, `Tokens.supportedOn_extend` | [Support](Walraswap/Support.lean) |
| Definition 2.12, pairwise support and its characterization | `IsPairwise`, `isPairwise_iff_exists_extension` | [Support](Walraswap/Support.lean) |

Given proofs `hφ : IsSupplyFunction φ` and `hχ : IsSupplyFunction χ`, the term
`hφ.add hχ` proves `IsSupplyFunction (φ + χ)`.

For Proposition 2.3, `obtain ⟨ψi, hψi⟩ := hφ.value_extends i` gives the extended
trade value of token `i` and a proof `hψi : IsValueExtension φ i ψi`.
For example, `hφ.value_zero hψi` proves that this value vanishes at the origin.

For Proposition 2.4, `Pairwise.IsResponse g` collects the continuity, endpoint
limits, and bounds on the response. `Pairwise.supply_zero` and `Pairwise.supply_one`
give the two coordinates of equation (1). Given `hg : Pairwise.IsResponse g`,
`hg.isSupplyFunction` proves that those quantities define a supply function.

The declarations for Definition 2.5 and Examples 2.6 and 2.8 are in `Walraswap.Pairwise`.

In Section 2.2 an embedding `Fin m ↪ Fin n` enumerates the selected tokens.
Proposition 2.10 gives zero supply off the support for every set of tokens.
Its restriction is an `IsSupplyFunction` when `2 ≤ m`, as required by Definition 2.1.
