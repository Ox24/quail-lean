# Literature and scope

The search was scoped to the paper’s mathematical questions, their closest prior constructions, and ways to evaluate generated answers. It is a targeted comparison as of 22 December 2026. A missed article or independent solution is possible. The release neither asserts an exclusive priority claim nor represents a literature search as a formal proof.

## What was asked

[Klaudiusz Wójcik, *Subsemigroup of Tₙ assigned to a fixed point free permutation*](https://link.springer.com/article/10.1007/s00233-024-10482-2), *Semigroup Forum* 109 (2024), 734–752, is the source of P2, P4 and P5 in Section 1. The paper uses a right action, so the first written letter acts first. Its $C_n(m)$ requires all $n$ distinct symbols among $m$ positions. Its $S(r)$ means image size $r$. Its return sequence counts fixed points of successive positive powers. Our alphabet starts at zero.

The article already proves the common-period restriction in Proposition 16 and gives families of profiles in Proposition 30, the rank-two case in Corollary 31 and the five-state example in Example 32. Our solution gives necessity and realization for every admissible pair and the least cost of each profile. The distinction between shortest factorizations of a particular map and minimizing across its whole return-count class matters. Version 1.1.0 also addresses P2, where the minimum is over `C(m)` and does not require the full alphabet. Theorem 8 gives the ordinary length and the additional cost of full support as consequences of one per-letter calculation. Theorem 9 determines the maximum ordinary cost at each nonconstant rank.

## The tournament question

[Cameron, Castillo-Ramirez, Gadouleau and Mitchell, Section 4](https://link.springer.com/article/10.1007/s10801-016-0703-9#Sec4) state Conjecture 4.2 for strong tournaments. The rank is exact. A tournament is compared by the worst shortest word over all transformations of that rank. We prove the minimum and its attainment by the circulant at rank two for every odd order at least five. The [original Table 2](https://d-nb.info/1112979549/34#page=17) already reports the three-site value six. That exception also follows from their Lemma 3.10. Their Lemma 3.9 uses monochromatic gathering at a root. Our completion lemma allows every input already solved by the ending to save a move.

[Tomás Correia’s 8 December 2026 preprint](https://doi.org/10.5281/zenodo.24983158) concerns the fixed-tournament diameter in Conjecture 4.1. Its tournament is the path-like one. The comparison in Conjecture 4.2 is a different extremal problem. The higher ranks of 4.2 are outside this preprint. The search for other proofs included the conjecture number, author and title citations, rank-two tournament lengths, directed-cycle word lengths, and the recent tournament preprint. No earlier solution of this rank-two clause was identified in that search. This observation cannot establish priority.

## Equivalence of endings

The general residual-language perspective is classical. See [Nerode (1958)](https://doi.org/10.1090/S0002-9939-1958-0135681-9) and [Moore (1956)](https://doi.org/10.1515/9781400882618-006). The specific claims here concern the explicit marked vector, its exact number of classes on two graph families and equality between the distinguishing horizon and the rank-specific word diameter. For arbitrary strong tournaments the written proof uses generation of all singular transformations as recalled at the start of the strong-tournament section in Cameron et al. The Lean proof at rank two instead constructs the needed transformations.

## Closest mathematical precedents

- [Catarino and Higgins (1999)](https://doi.org/10.1007/s002339900014), Theorem 4.9, gives a common cycle length for orientation-preserving maps. We include a direct proof adapted to the formalization.
- [Zhao, You and Hu (2014)](https://doi.org/10.4134/BKMS.2014.51.6.1841), Lemma 2.1, records the relevant cyclic generating sets. [Denton (2013)](https://www.mat.univie.ac.at/~slc/wpapers/s69denton.pdf), Proposition 6.2, treats generation with affine monotone maps using the opposite displacement convention.
- [East, Gadouleau and Mitchell](https://arxiv.org/abs/1704.00937) give the digraph setting. [Cameron, Castillo-Ramirez, Gadouleau and Mitchell](https://doi.org/10.1007/s10801-016-0703-9) study lengths of words representing specified transformations. Their work supplies context for arguments based on motion of trajectories.
- [Byszewski, Graff and Ward](https://arxiv.org/abs/2007.04031) describe fixed-point sequences and periodic dynamics. [An, Zhang and He](https://arxiv.org/abs/2604.26661) study fixed points of an individual iterate in orientation-preserving transformations.
- [Froese, van Bevern, Niedermeier and Sorge](https://doi.org/10.1016/j.jcss.2015.11.011) describe the general problem of retaining columns that distinguish rows. Our exact probe count applies to the specific divisibility matrix produced by the attainable profiles.
- [Hua and Pei](https://doi.org/10.1145/2247596.2247639) consider aggregates under uncertain record linkage. The merger model here keeps feasible values without assigning probabilities. [Sitton](https://scholarexchange.furman.edu/fuejum/vol2/iss1/2/) treats maximum matchings in complete multipartite graphs. That is the pairing subproblem in the proof of the joint bounds.

## Formal research and agent evaluation

- [Tasci, *Quantifier-Scoped Neural Agents for P versus NP*](https://doi.org/10.5281/zenodo.22723333) and its [companion release](https://github.com/Ox24/quantifier-scoped-agents) motivate making witness dependencies explicit. Here one length must suffice across all classes, while the actual words can vary. The earlier work’s simulation and scripted trace are separate artifacts.
- [de Moura and Ullrich](https://doi.org/10.1007/978-3-030-79876-5_37), [LeanDojo](https://arxiv.org/abs/2306.15626), [Sun et al.](https://arxiv.org/abs/2505.18492) and the [Lean chapter on axioms](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/) give context for the checker, interaction with formal environments and tasks where a model must construct a mathematical object.
- [Shypula et al.](https://arxiv.org/abs/2504.12522) and [d’Aliberti et al.](https://arxiv.org/abs/2610.11064) study diversity and modes among generated solutions. [Fichte and Szeider](https://arxiv.org/abs/2610.36196) give a separate example of deriving Lean theorems from counting certificates. The present trials count task-defined semantic classes and use a proved denominator when available.

The review included searches for the source paper and citations to it, Dold equivalence, cycle-generated transformation semigroups, prescribed-rank lengths, singular orientation-preserving maps, periodic-point counts, distinguishing columns, constrained merging and model-output diversity. Priority for a general method of counting semantic answers is not claimed. The paper separates the specific word-length theorems, the continuation equivalence, the profile observation problem and the aggregate counts under partial evidence.

See the [manuscript bibliography](../paper/references.bib) for the complete reference data.
