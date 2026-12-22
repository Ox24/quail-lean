# Literature and scope

The search was scoped to the paper’s mathematical questions, their closest prior constructions, and ways to evaluate generated answers. It is a targeted comparison as of 22 December 2026. A missed article or independent solution is possible. The release neither asserts an exclusive priority claim nor represents a literature search as a formal proof.

## What was asked

[Klaudiusz Wójcik, *Subsemigroup of Tₙ assigned to a fixed point free permutation*](https://link.springer.com/article/10.1007/s00233-024-10482-2), *Semigroup Forum* 109 (2024), 734–752, is the source of P4 and P5 in Section 1. The paper uses a right action, so the first written letter acts first. Its $C_n(m)$ requires all $n$ distinct symbols among $m$ positions. Its $S(r)$ means image size $r$. Its return sequence counts fixed points of successive positive powers. Our alphabet starts at zero.

The article already proves the common-period restriction in Proposition 16 and gives families of profiles in Proposition 30, the rank-two case in Corollary 31 and the five-state example in Example 32. Our solution gives necessity and realization for every admissible pair and the least cost of each profile. The distinction between shortest factorizations of a particular map and minimizing across its whole return-count class matters. The preprint concerns the latter, subject to the full alphabet.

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

The review included searches for the source paper and citations to it, Dold equivalence, cycle-generated transformation semigroups, prescribed-rank lengths, singular orientation-preserving maps, periodic-point counts, distinguishing columns, constrained merging and model-output diversity. Priority for a general method of counting semantic answers is not claimed. The proposed contributions concern the sharp profile costs, the structure of the associated observation problem and the precise aggregate counts under the specified merger assumptions.

See the [manuscript bibliography](../paper/references.bib) for the complete reference data.
