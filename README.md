# Covering fixed-length chains in the Boolean lattice at the balanced bound

Nicholas Beauchamp · [ORCID](https://orcid.org/0009-0003-4940-3863) · Preprint v1 · 18 December 2026

[Read the paper](paper/boolean-chain-covers.pdf) · [LaTeX source](paper/main.tex) · [Download the release](https://github.com/OneMoreCupOfCoffee/boolean-chain-covers/releases/tag/v1) · [Reproduce the checks](REPRODUCTION.md)

A ranking lists the elements of a set one at a time. Suppose several snapshots record the set seen so far. How many rankings must we keep so that every possible sequence of nested snapshots fits at least one ranking?

For any fixed number of snapshots of at least two, the answer approaches the largest count for a single choice of snapshot sizes, in the sense that the ratio tends to one. This answers [Nagy and Patkós, Question 4.1](https://arxiv.org/pdf/2606.29385v2#page=12). The result concerns arbitrarily large sets with the number of snapshots fixed. It gives no exact formula for every set size.

The [companion paper on graded posets](https://github.com/OneMoreCupOfCoffee/graded-chain-covers/releases/tag/v1) includes this limit as a special case. This paper gives a direct Boolean proof using permutations.

## What Lean checks

[Question.lean](checks/Question.lean) states the problem. [Unindexed.lean](checks/Unindexed.lean) compares the two ways to describe a target. [ExplicitRatio.lean](proof/ExplicitRatio.lean) proves the ordered limit. [Seal.lean](checks/Seal.lean) gives both limits in one theorem. The finite bounds and the comparison with weak flags have separate source checks.

The portable proof starts at `Review.certified`. Compare the [printed declarations](evidence/export/readback.txt) with the theorem in the paper. Each target must be read with its definitions and quantifiers.

## Checking the release

Use Python 3.11 or later in a clean copy of this repository.

~~~text
python -I -B verify.py audit
~~~

The audit checks file digests. For proof replay, download the [Lean supplement](https://github.com/OneMoreCupOfCoffee/boolean-chain-covers/releases/download/v1/boolean-chain-covers-lean-supplement.zip), extract it and follow the [reproduction guide](REPRODUCTION.md). The release includes a separate PDF, TeX source and SHA-256 checksums. To compile the paper locally, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in the paper directory.

## Research contributions

Nicholas Beauchamp directed the investigation of simultaneous coverage and requested formal verification. OpenAI Codex developed the construction, estimates and proof, wrote the Lean and verification code, searched the literature and drafted and revised the paper. Anthropic Claude commented on the statement and parts of an earlier argument.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

See the [citation metadata](CITATION.cff) and [third-party notices](notices/).
