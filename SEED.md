# Seed

Tengoku depends on nothing. It was SEEDED once from the following sources — their files were folded into the tree under topic paths, imports rewritten, declaration names untouched. After seeding, these origins have no relationship to Tengoku.

Toolchain: `leanprover/lean4:v4.38.0-rc2`

| package | origin | rev | mapped to |
|---|---|---|---|
| mathlib | https://github.com/leanprover-community/mathlib4.git | 3b556f815b813d7d43e156c4ffc2c07abb413ce0 | `Tengoku.Seed` |
| batteries | https://github.com/leanprover-community/batteries | 208461cbfb241b1a1c2bcb0b3f8e5d8f26a0d5a4 | `Tengoku.Seed.Std` |
| aesop | https://github.com/leanprover-community/aesop | f87ccd51e281863b9c2122609584fed4e6146ead | `Tengoku.Seed.Tactic.Aesop` |
| Qq | https://github.com/leanprover-community/quote4 | 8fd9207ab2d145907fc9e34d772fe56a188c195f | `Tengoku.Seed.Meta.Qq` |
| proofwidgets | https://github.com/leanprover-community/ProofWidgets4 | 1e899575261fdacba2dfae571817964af264aee9 | `Tengoku.Seed.Widgets` |
| plausible | https://github.com/leanprover-community/plausible | 727982a6e4429c9700b7922891dc1cc912858e55 | `Tengoku.Seed.Testing.Random` |
| LeanSearchClient | https://github.com/leanprover-community/LeanSearchClient | a80446b3b976e4057d01185d727bfe095cdd2ee5 | `Tengoku.Seed.Search.LeanSearchClient` |
| importGraph | https://github.com/leanprover-community/import-graph | f056aa77bfb9d33973444dc50bde42e58afbdc39 | `Tengoku.Seed.Meta.ImportGraph` |
| Cli | https://github.com/leanprover/lean4-cli | 176e4337311004b244d9b1ff6574406153a40960 | `Tengoku.Seed.Meta.Cli` |
