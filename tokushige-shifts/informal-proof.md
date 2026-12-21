# Why the second shift has a different starting hypothesis

Use the definitions on pp. 1–2 and in §2.2 of [Tokushige, arXiv:2304.13466v3](https://arxiv.org/pdf/2304.13466v3). Take n = 6, r = 3, t = 1 and i = 1. Write a pair such as 12 for the **omission** {1,2}. The corresponding member is {3,4,5,6}. Lean subtracts one from each label.

## A maximal starting family

Take all strict supersets of {1,2,3} or {4,5,6}. This is the balanced pair of linked cubes of [Balogh, Chen, Hendrey, Lund, Luo, Tompkins and Tran, arXiv:2110.12708v2, p. 2](https://arxiv.org/pdf/2110.12708v2#page=2). Its omissions are the empty set, six singletons and the six edges of the two triangles. This gives 13 members.

Three omissions could cover all six points only if they were disjoint edges. Neither triangle can be partitioned into edges. Hence any three members have a common point. If a nonmember X equals {1,2,3}, the members omitting 12 and 23 intersect in {4,5,6}, disjoint from X. If X equals {4,5,6}, use omissions 45 and 56 instead. Every other nonmember X contains neither entire triangle because every strict superset of a triangle is a member. Its trace on each triangle fits inside one edge. The complements of those two edges belong to the family and have empty intersection with X when taken together. This proves maximality.

In Lean, `good` checks all ordered triples. The theorem `blocked` checks the two required members for each outsider in the power set. The equivalence `triple_iff` converts between triples and arbitrary functions from Fin 3 to the family. Thus `maximal_start` includes repeated choices.

## Three simultaneous shifts

When a member gains x and loses y, its omission loses x and gains y. Test for collision against the entire row before the shift. The empty omission stays fixed, and moving a singleton would collide with another singleton. The table records all other omissions.

| Shift on members | Omission pairs |
| --- | --- |
| Start | 12 13 23 45 46 56 |
| (1,4) | 24 34 23 45 46 56 |
| (2,5) | 24 34 35 45 46 56 |
| (4,6) | 26 36 35 45 46 56 |

The first row after a move permits the extra omission 25. Even with this pair all edges avoid 1, and a singleton together with two edges covers at most five points. Thus adding the complement of 25 preserves triple intersection. This explains why one cannot simply reuse a maximal-input lemma at every step. See `add_pair` and `loss`. The actual sequence in `path` adds nothing.

In the last row replacing either endpoint by a larger unused label always gives another listed edge. Consequently all 15 shifts fix the family (`fixed`). Every listed pair meets {5,6}, so each member contains at least three of the first four points. The model also allows omission 15, giving strict inclusion (`strict`). There are five choices on the first four points and four on the last two, giving 20 sets (`model_size`).

A permutation of the ground set induces an injection on subsets, so its image preserves family size (`iso_card`). As 13 differs from 20, the original family cannot be isomorphic to the model. This proves `six_points`. Applying either proposed implication to these families yields the forbidden isomorphism, proving `not_conjecture3` and `not_lemma4`. This example concerns proper containment. Lemmas 2 and 3 address one shift of a maximal family. The first shift here loses maximality, so those lemmas cannot simply be applied at each step.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.
