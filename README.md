# ProvenGMP rule set — Public Draft v0.1.0

Strict starting rules drawn from the FDA good manufacturing practice regulations, written in plain English
and checked in [Lean 4](https://lean-lang.org/), a free proof checker. Published by the ProvenGMP Association.
Website: <https://provengmp.org>

**Baseline, not advice.** These rules state a strict starting interpretation of the cited regulations. They
are not legal or regulatory advice, they do not establish compliance, and FDA has not reviewed or endorsed
them. Your obligations come from the regulations and your own quality system. Adapt any rule only through
your documented change process. Provided "as is," without warranty.

## What is here

| Folder or file | What it holds |
|---|---|
| `rules/<part>/<section>.json` | One file per section: each requirement with its permanent ID, version, content hash, plain English, the regulation's own words where it quotes them, the pair of what is required and what is never allowed, its status, and the names of the Lean theorems that check it. The same files the website offers as downloads. |
| `rules/schema.json` | JSON Schema (draft 2020-12) describing every field. |
| `GmpRules/`, `GmpRules.lean`, `lakefile.toml` | The Lean project: the formal model of each rule and the theorems that check it. |
| `source/` | The regulation and U.S. Code text the rules were written from, with the date each was current. |
| `versions.yaml` | Every requirement's version history: what changed and when. |

275 sections and 1318 requirements:

| Source | Requirements |
|---|---|
| 21 CFR Part 210 (drug GMP, general) | 9 |
| 21 CFR Part 211 (finished pharmaceuticals) | 338 |
| 21 CFR Part 111 (dietary supplements) | 210 |
| 21 CFR Part 117 (human food) | 302 |
| 21 CFR Part 11 (electronic records and signatures) | 68 |
| 21 CFR Part 700 (cosmetics, general) | 44 |
| 21 CFR Part 701 (cosmetic labeling) | 89 |
| 21 CFR Part 740 (cosmetic warning statements) | 17 |
| 21 U.S.C. 361 and 364–364j (MoCRA) | 76 |
| ProvenGMP cosmetics baseline (by topic) | 165 |

Each requirement carries its own status: drafted with AI help, logic checked by software, or reviewed by a
person against the regulation's text. See <https://provengmp.org/how-it-works>.

## Using the rules

- What changes in a quality system that uses them: <https://provengmp.org/in-your-qms>
- The data format and versioning policy: <https://provengmp.org/vendors>
- How the checking works, and what it does and does not show: <https://provengmp.org/how-it-works>

## Checking the proofs yourself

Install Lean with [elan](https://github.com/leanprover/elan), then run from this folder:

```
lake build
```

The project has no dependencies beyond Lean itself (see `lean-toolchain` for the version).

## Questions and corrections

Write to hello@provengmp.org. The rules improve through regular review sessions with practitioners.

## License

The rule text and data are licensed under CC BY 4.0 (`LICENSE-CC-BY-4.0`). The Lean code is licensed under
the Apache License 2.0 (`LICENSE`). The regulations themselves are US government works in the public domain.
See `LICENSING.md`.

**To credit the rules:** "ProvenGMP rule set, Public Draft 0.1.0, ProvenGMP Association (provengmp.org),
CC BY 4.0," with a link to the section you used and a note of any changes you made. `CITATION.cff` has the
citation in machine-readable form.
