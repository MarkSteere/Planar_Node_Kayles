# A reduction from directed Geography to planar Node Kayles

This repository holds the preprint *A reduction from directed Geography to planar Node Kayles* by Mark Steere (with AI assistance), the program that reproduces the finite checks of the preprint, and the Lean 4 source of the formal verification.

## The result

In impartial Node Kayles, a move deletes a vertex and all its neighbors.  The last player to move wins.

**Theorem 1.**  Deciding whether the first player wins impartial Node Kayles is PSPACE-complete on connected planar graphs of maximum degree at most 311 that are also 3-degenerate.

The proof is a linear-size reduction from a restricted form of directed vertex Geography.  The reduction preserves the Sprague-Grundy value.

## Contents

| File or folder | Contents |
| --- | --- |
| [Planar_Node_Kayles_Preprint.pdf](Planar_Node_Kayles_Preprint.pdf) | The preprint.  The current version is version 1.6 of 20 December 2026. |
| [check.py](check.py) | The verification program of Section 8 of the preprint. |
| [planar-node-kayles](planar-node-kayles) | The Lean 4 source of the Lax entry lax-366914.  The entry formalizes the preprint. |
| [geography](geography) | The Lean 4 source of the Lax entry lax-512824.  The entry proves the hardness of Geography that the reduction starts from. |

## Formal verification

The proof is formalized in Lean 4.  The formalization is registered in the [Lax archive](https://laxarchive.org/) as two entries.  Both entries were registered on 20 December 2026.

1. [lax-366914](https://laxarchive.org/lax-366914/) is the entry *A reduction from directed Geography to planar Node Kayles*.  The entry formalizes all seven numbered results of the preprint.  All 23 statements of the entry have proofs.  The registered source is the folder `planar-node-kayles` at [commit ab07106](https://github.com/MarkSteere/Planar_Node_Kayles/tree/ab071060e4c2f21dd74164a7c4097674b3b2a01c/planar-node-kayles).
2. [lax-512824](https://laxarchive.org/lax-512824/) is the entry *PSPACE-hardness of directed Geography on planar bipartite graphs of maximum total degree three*.  The entry proves the hardness part of a corollary of Lichtenstein and Sipser from 1980, with degree counted as indegree plus outdegree.  The reduction of the preprint starts from that corollary.  The registered source is the folder `geography` at [commit a6036a7](https://github.com/MarkSteere/Planar_Node_Kayles/tree/a6036a7f94ac2c347f91d44192df29d861e1f940/geography).

The Lax archive supplies a proof for each statement on which Theorem 1 depends.  Following these proofs leaves only the three standard axioms of Lean.

The two entries build on four other registered entries of the Lax archive.  The four entries are [lax-68](https://laxarchive.org/lax-68/), [lax-429075](https://laxarchive.org/lax-429075/), [lax-434930](https://laxarchive.org/lax-434930/), and [lax-783278](https://laxarchive.org/lax-783278/).  Both entries use Lean v4.33.0.

Lean checks the proofs.  Lean does not check that the Lean statements say what the preprint says.  The Lean statements are in the folder `concepts` of each entry, and the Lax page of each entry lists them.

## The verification program

The program `check.py` reproduces the finite checks of Section 8 of the preprint.  Run the program with Python 3.10 or later.  Only the standard library is needed.

```
python3 check.py
```

Allow a few minutes.  The last line of the output is `All checks passed.`

The program makes the following checks:

1. The game values of all paths with at most 68 vertices are the values of Lemma 3.
2. The preparation of a Geography input in Proposition 2 keeps the same winner.  The program tests 10,012 inputs.
3. The program builds the Node Kayles graph for every labeled input of Proposition 2 with two to five vertices, with both weight assignments.  That makes 3,778 graphs.  The starting value of each graph equals the value that a direct Geography solver finds.
4. The value identity of Proposition 6 holds on all 98,340,640 admissible pairs that the program enumerates.
5. All 3,778 graphs are connected, planar, and 3-degenerate, and no vertex has more than 311 neighbors.
6. A solver that receives only adjacency lists solves seven fully expanded graphs.  The values agree with Geography.

Further tests cover the charge formula and the game-tree correspondence.  The finite checks supplement the proof.

## Versions

Each public version of the preprint is a release of this repository.  The releases are immutable.

| Version | Date | Release | Archived copy of the PDF |
| --- | --- | --- | --- |
| 1.0 | 15 December 2026 | [v1.0](https://github.com/MarkSteere/Planar_Node_Kayles/releases/tag/v1.0) | [Internet Archive](https://web.archive.org/web/20261215111710/https://www.marksteeregames.com/Planar_Node_Kayles_Preprint.pdf) |
| 1.5 | 16 December 2026 | [v1.5](https://github.com/MarkSteere/Planar_Node_Kayles/releases/tag/v1.5) | [Internet Archive](https://web.archive.org/web/20261216142208/https://www.marksteeregames.com/Planar_Node_Kayles_Preprint.pdf) |
| 1.6 | 20 December 2026 | [v1.6](https://github.com/MarkSteere/Planar_Node_Kayles/releases/tag/v1.6) | [Internet Archive](https://web.archive.org/web/20261220100157/https://www.marksteeregames.com/Planar_Node_Kayles_Preprint.pdf) |

The current PDF is also at https://www.marksteeregames.com/Planar_Node_Kayles_Preprint.pdf.

## Use of generative AI

Mark Steere selected the problem and initiated the investigation.  An OpenAI model, GPT-6.3 Astra, generated the reduction and the mathematical argument, and wrote nearly all of the Lean code.  OpenAI tools were also used to write and revise the manuscript, draw the figures, and develop the verification program.  Claude, an AI model from Anthropic, independently checked the proof, reviewed each revision of the preprint, and contributed to the Lean work.  The paragraph "Contributions and use of generative AI" of the preprint gives the details.  Both Lax entries credit Mark Steere, GPT-6.3 Astra, and Claude Fable 5.2 as formalizers.

## License

The preprint is licensed under the [Creative Commons Attribution 4.0 International License](https://creativecommons.org/licenses/by/4.0/).  The Lean sources in the folders `planar-node-kayles` and `geography` are under the Apache License 2.0.  Each of the two folders has its own `LICENSE` file and a `THIRD_PARTY.md` file that credits adapted material.

## Citing

Mark Steere (with AI assistance).  A reduction from directed Geography to planar Node Kayles.  Version 1.6, 20 December 2026.  https://github.com/MarkSteere/Planar_Node_Kayles/releases/tag/v1.6

The Lax page of each entry has a "Cite this" block for the entry.
