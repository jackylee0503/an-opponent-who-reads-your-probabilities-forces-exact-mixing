# An opponent who reads your probabilities forces exact mixing: Lean 4 code

![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

This is the Lean 4 and Mathlib code for the paper *An opponent who reads your probabilities forces exact mixing*
(Paper 3 of the series below).

A learner repeats matching pennies forever and plays well against her Bayesian belief after every history. Her
belief gives weight to opponents who can read her: a reader with threshold t plays one action if she is about to
play 1 with probability below t, and the other action if above. What does this force on her?

- If a program computes her probabilities, then after some history she does not play well.
- If she thinks a reader with threshold t possible, then after some history she plays 1 with probability exactly t.
- If she really meets him and her error is small enough, she misses t only finitely often in expectation. For
  t = 1/2 the critical error is (1 − δ)/2.
- Such a learner exists, as a program with a reflective oracle.

## How to read this

[`Paper/`](Paper/) follows the paper: one file for each section, with the statements under the numbers of the
paper. These files are short. Start with [`Paper/Section2.lean`](Paper/Section2.lean) for the definitions and
[`Paper/Section1.lean`](Paper/Section1.lean) for the main theorems. A reader who trusts Lean has to read only the
statements and the definitions, not the proofs.

[`Library/`](Library/) has the long proofs. The theorem names in the paper's table "What was checked by machine"
are the names in this folder. The proofs that were made for this paper are in
[`Library/ExactMixing/`](Library/ExactMixing/).

| Paper | Statement | Lean, in `Paper/` |
|---|---|---|
| Section 1 | Theorem 1.2, programs fail | [`Section1.lean`](Paper/Section1.lean): `theorem_1_2`, `theorem_1_2_programs` |
| | Theorem 1.3, exact mixing | `theorem_1_3` |
| | Corollary 1.4 | `corollary_1_4`, `corollary_1_4_no_finite_set` |
| | Theorem 1.5, every threshold | `theorem_1_5`, `theorem_1_5_optimal` |
| | Theorem 1.6(a), below the critical error | `theorem_1_6_a`, `theorem_1_6_a_almost_surely` |
| | Theorem 1.6(b), at the critical error | `theorem_1_6_b`, `_almost_surely`, `_never`, `_order`, `_reached` |
| | Theorem 1.6(c), above the critical error | `theorem_1_6_c` |
| | Theorem 1.7, the learner exists | [`Section6.lean`](Paper/Section6.lean): `theorem_1_7` |
| Section 2 | the setting | [`Section2.lean`](Paper/Section2.lean): a table of the definitions |
| Section 3 | Lemma 3.1 | [`Section3.lean`](Paper/Section3.lean): `lemma_3_1` |
| Section 4 | Theorem 4.1 | [`Section4.lean`](Paper/Section4.lean): `theorem_4_1` |
| Section 5 | Lemmas 5.1, 5.2, 5.3 | [`Section5.lean`](Paper/Section5.lean): `lemma_5_1_d`, `lemma_5_1_D`, `lemma_5_2`, `lemma_5_3` |
| Section 6 | Definition 6.1 | [`Section6.lean`](Paper/Section6.lean): a table of the definitions |
| Section 7 | Theorem 7.1 | [`Section7.lean`](Paper/Section7.lean): `theorem_7_1` |

## Build and check

```sh
lake exe cache get          # downloads the compiled Mathlib
lake build                  # checks every file
lake env lean Verify.lean   # checks the axioms
```

Lean is `v4.36.0` and Mathlib is the tag `v4.36.0`.

[`Verify.lean`](Verify.lean) goes through every theorem in `Paper/` and every name in the paper's table, 55 names in
all. It stops with an error if one of them uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`,
the three standard ones. So it would also find a `sorry`.

## What is not here

- **The fixed-point theorem of Kakutani, Fan and Glicksberg** is not in Mathlib. It is a hypothesis of
  `theorem_1_7`, under the name `KFG`. No other theorem needs it.
- **Probability 1 in Theorem 1.5.** Lean has the bound on the expected number of misses among the first k rounds, for
  every k. The step from there to "all but finitely many rounds with probability 1" was not checked. For
  Theorem 1.6 it was.
- **The minimax theorem.** `theorem_7_1` assumes a number v and two mixed actions that guarantee v and 1 − v.
- **Example 1.1**, the remarks, the last paragraph of Section 7 and Section 8 were not checked in Lean.

Appendix A of the paper says where the form in Lean differs from the printed one. For example, a history here also
records the reward of every round.

## The series

| # | Title | Lean code |
|---|---|---|
| 1, 2 | Two papers on a computable grain of truth | [computable-grain-of-truth](https://github.com/jackylee0503/computable-grain-of-truth) |
| 3 | An opponent who reads your probabilities forces exact mixing | this repository |
| 4 | One sample makes Bayesian play as hard as weak Kőnig's lemma | [one-sample-makes-bayesian-play-as-hard-as-wkl](https://github.com/jackylee0503/one-sample-makes-bayesian-play-as-hard-as-wkl) |
| 5 | In preparation | not public yet |

An earlier version of Paper 3 had the title *What does reflective Bayesian play force?* Its code is in
[reflective-bayesian-play-lean](https://github.com/jackylee0503/reflective-bayesian-play-lean).

The folder `Library/GrainOfTruth/` has the parts of the earlier work that the proofs here use. They are copied without
a change, so some comments in `Library/` speak of working files that are not in this repository, and use the section
numbers of earlier drafts.

## How this was made

The Lean proofs, the files in `Paper/`, this README, the printed proofs and the text of the paper were produced by
large language models, most of the Lean proofs in a harness that the author built.

The author chose the question and steered the work, and went through the meaning of the main theorems one by one with
the help of a language model. The author has not followed the proofs of the later steps, where probability and measure
come in. For their correctness the paper relies on Lean.

## License

Apache 2.0, see [LICENSE](LICENSE). © 2026 Junwoo Lee.
