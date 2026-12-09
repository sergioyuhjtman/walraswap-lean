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

Given proofs `hφ : IsSupplyFunction φ` and `hχ : IsSupplyFunction χ`, the term
`hφ.add hχ` proves `IsSupplyFunction (φ + χ)`.

For Proposition 2.3, `obtain ⟨ψi, hψi⟩ := hφ.value_extends i` gives the extended
trade value of token `i` and a proof `hψi : IsValueExtension φ i ψi`.
For example, `hφ.value_zero hψi` proves that this value vanishes at the origin.

For Proposition 2.4, `Pairwise.IsResponse g` collects the continuity, endpoint
limits, and bounds on the response. `Pairwise.supply_zero` and `Pairwise.supply_one`
give the two coordinates of equation (1). Given `hg : Pairwise.IsResponse g`,
`hg.isSupplyFunction` proves that those quantities define a supply function.

## Extending the formalization

Keep general supply results such as Proposition 2.3 in `SupplyFunction`.
The pairwise theory (§2.1) and token support (§2.2) can each import that module
independently. Add modules for equilibrium existence (§3), uniqueness (§4),
and the later applications as their results are formalized.

Within the library, import the topic modules a proof uses. Expose each new
topic through [the root module](Walraswap.lean), record the paper number in
each declaration’s docstring, and add its name to the index above.
