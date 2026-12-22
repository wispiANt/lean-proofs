# The pendant wheel: Conjecture 7.9 fails and Question 8.6 has a positive answer

## 1. Setting

For a fixed graph H, the H-bootstrap process on a graph G on vertex set V runs in synchronous rounds: G_{i+1} is G_i plus every pair xy such that G_i + xy contains a copy of H (not necessarily induced) that uses xy. The running time τ_H(G) is the least t with G_{t+1} = G_t, and M_H(n) is the largest τ_H(G) over graphs G on n vertices.

**Conjecture 7.9** (Fabian, Morris and Szabó, survey arXiv:2602.12736v2, Section 7.3, p. 32; published in Surveys in Combinatorics 2026, London Mathematical Society Lecture Note Series 505, CUP, pp. 141–188, doi:10.1017/9781009766012.006). For any connected H and u ∈ V(H), M_{H_u+}(n) = O(1) or Θ(M_H(n)). Here H_u+ is H with a pendant edge attached at u.

**Question 8.6** (Fabian, Morris and Szabó, arXiv:2311.18786v2, p. 25; published in J. Combin. Theory Ser. B 172 (2025) 44–79, doi:10.1016/j.jctb.2024.12.006). Is there a graph H and v ∈ V(H) with deg_H(v) = 1 such that M_H(n) = o(M_{H−v}(n)) and M_H(n) = ω(1)?

Numbers and pages are those of the arXiv versions; we could not check the numbering in the published survey.

Let C be the six-cycle, W the wheel with six spokes (the cone over C, hub h), and F the graph W with one leaf attached at h. F has 8 vertices. The printed question and `Question86` omit a connectedness condition. FMS II (pp. 2–3) assumes connected rules outside Section 8.4. The same witness meets that convention because its hub is adjacent to every other vertex.

## 2. Results

**Theorem.** For n ≥ 7, ⌊log₅(n − 1)⌋ ≤ M_F(n + 1) ≤ 5(M_C(n) + 2) + 1.

By Fabian, Morris and Szabó, *Slow graph bootstrap percolation I: Cycles* (Innovations in Graph Theory 3 (2026) 89–126, doi:10.5802/igt.19; arXiv:2308.00498v3), Theorem 1.2, M_C(n) = ⌈log₅(2n + 6)⌉ for large n. So M_F(n) = Θ(log n).

**Corollary.** Section 6 proves n ≤ 6 + 4 M_W(n) for n ≥ 7. Thus M_W(n) = Ω(n), the wheel case of the first conclusion of FMS II Theorem 1.4. Then M_F(n) = o(M_W(n)) and M_F(n) = ω(1). So Conjecture 7.9 fails at H = W with u the hub. F with v its leaf answers Question 8.6 positively, since F − v = W and the leaf has degree 1.

## 3. Upper bound

Work in a host graph on n + 1 ≥ 8 vertices.

1. **Hubs become universal.** Suppose a new edge xy of G_{i+1} comes from a copy of F with hub a. Then G_{i+1} contains the whole copy, so it contains a copy of W with hub a. For any vertex z ≠ a not adjacent to a in G_{i+1}, that copy plus the edge az is a copy of F using az, with z as the leaf. Such a z lies outside the copy of W, since the hub is adjacent to every rim vertex. So a is universal in G_{i+2}. Lean: `twoRounds`, `assemble`.
2. **Quiet rounds are C₆ rounds.** Fix a universal vertex p. Call a round quiet if every witness for every new edge has a hub already universal in G_i. For a missing edge xy, such a hub cannot be an endpoint, so xy must be a rim edge. Swapping the hub with p fixes x and y and gives a five-edge simple path from x to y in G_i − p. Conversely, such a path together with xy, hub p and a spare leaf gives a copy of F in G_i + xy. So on G − p a quiet round is exactly one round of the C₆-process. Lean: `project`, `avoidHub`, `extract`, `liftRim`.
3. **Five universal vertices finish.** If u₁, …, u₅ are universal, any missing xy lies on the six-cycle x, y, u₂, u₃, u₄, u₅. With hub u₁ and any further vertex as the leaf, this gives a copy of F. So the next round is complete. Lean: `five`.
4. **Blocks.** Put m = M_C(n). If the first m + 1 rounds of a block are quiet, the process is already fixed by time m from the start of the block. Without an initial universal vertex the first quiet round adds nothing, and otherwise projection gives the C₆ bound. If one of these rounds is exceptional, a previously nonuniversal hub becomes universal within the block of m + 2 rounds. After five such blocks the process has stopped or has at least five universal vertices. One further round suffices. Lean: `quietBlock`, `upperAux`, `upper`.

## 4. Lower bound

For n ≥ 7 take the fan: a path 0, 1, …, n − 1 plus an apex p joined to all of it (n + 1 vertices).

1. The C₆-process keeps the path bipartite, since a new edge closes a path with five edges and joins opposite colour classes. Its iterates are therefore triangle-free.
2. Only p can be the hub of a copy of F. Assume inductively that G_i − p equals the cycle process on the path at time i. Suppose a witness has hub a ≠ p. Choose one endpoint z of the new edge with z ≠ a. Discard p and z from the rim if present. Two consecutive rim vertices remain, and their triangle with a avoids z, so all three edges already lie in G_i − p, a contradiction. Hence each round of the F-process on the fan is a round of the C₆-process on the path. Lean: `apexOnly`, `fanRun`.
3. In the C₆-process on the path, every edge of G_t joins vertices at distance at most 5^t along the path. A new edge closes five edges, each of span at most 5^t. Concatenating five edges of span 5^t realises span 5^{t+1} whenever it fits. So the pair {0, 5^t} becomes an edge at round t and not before. Hence τ_F(fan) ≥ t whenever 5^t < n, which gives τ_F(fan) ≥ ⌊log₅(n − 1)⌋. Lean: `pathBounds`, `front`, `lowerTime`, `lower`.

## 5. Asymptotics

The ported even-cycle bound and the equivalence of rounds in `Cycle.lean` give M_C(n) ≤ ⌈log₅(2n+6)⌉ eventually. For n ≥ 5 write L = ⌊log₅ n⌋. Then 2n+6 ≤ 5^(L+2), so this ceiling is at most L+2 ≤ 3L. Section 3 now bounds M_F(n) by a constant times L for large n. Section 4 gives M_F(n) ≥ ⌊log₅(n−2)⌋ for n ≥ 8. This grows without bound and is at least L/2 since n ≤ 5(n−2).

For any natural c, take eventual bounds M_F(n) ≤ aL and n ≤ b M_W(n) from the preceding argument and §6. Once L > bca, we have bcaL < L² ≤ 5^L ≤ n (the square inequality follows by induction). Thus c M_F(n) < M_W(n), proving the little-o claim and excluding Θ. Growth excludes O(1). The wheel is connected through its hub. In F the new leaf has that hub as its unique neighbour. Removing the leaf gives an isomorphic copy of W. Transporting witnesses along this isomorphism preserves every round, hence also the maximum time (`M_iso`, `answer`).

The survey's heuristic for Conjecture 7.9 treats the process between pendant rounds as the Ĥ-process, here the W-process. During quiet rounds with a universal vertex, deleting that vertex gives exactly the C₆ dynamics. The block argument bounds the cost of exceptional rounds.

## 6. A direct lower bound for the wheel

Start on vertices 0 through n−1 with all edges of span at most two and a clique on 0 through 5. We show that after t rounds every edge of span greater than two has both ends below B = 6 + 4t (`far_run`). This holds initially. A vertex at or above B has at most four neighbours. A witness for a new edge has at least five old spokes, so its hub lies below B. Every old neighbour of the hub lies below B+2. For a new rim edge this covers both endpoints. For a new spoke the rim endpoint has a rim neighbour joined by old edges to both endpoints of the new spoke. This puts the remaining endpoint below B+4 and proves the induction step.

The final graph is complete (`clique_of_fixed`). Suppose 0 through m−1 already form a clique, with 6 ≤ m < n. Vertex m is adjacent to m−1 and m−2 from the start. For x < m−2 use hub m−1 and rim x, m, m−2, a, b, c in that order. Choose a, b, c distinct in 0 through 3 avoiding x. Every spoke and every rim edge except possibly xm is present. Stability forces xm. This extends the clique by one vertex.

For n ≥ 7 the final edge joining 0 to n−1 has span greater than two. At stabilization time t the bound gives n−1 < 6+4t, hence n ≤ 6+4 M_W(n). In particular M_W(n) ≥ 1 and n ≤ 10 M_W(n) (`wheelLinear`, `wheelLower`).

## 7. Relation to the sources

The question and the conjecture are from Fabian, Morris and Szabó. FMS II (Section 8.2) notes that in every case the authors knew, a pendant edge either had no significant effect on the running time or dropped it to a constant; the survey's heuristic before Conjecture 7.9 is the one discussed in §5. The idea of fixing the wheel hub and comparing with the six-cycle process came from an AI scouting session. Section 6 proves the wheel case directly.

**Earlier disproof of Conjecture 7.9.** Haimin Zhou, *From theta graphs to quadratic time in graph bootstrap percolation* (Zenodo, 28 November 2026, [doi:10.5281/zenodo.24624278](https://doi.org/10.5281/zenodo.24624278)), Proposition B.2, pp. 29–30, disproves Conjecture 7.9 and predates the argument here. Start from K₂,₄, join a new vertex a to a vertex of the part of size two and attach j leaves at a, giving H_j. Then M_{H₁}(n) = O(1) and M_{H₈}(n) = Θ(n). If every added leaf obeyed the conjectured dichotomy, boundedness would pass from H₁ to H₈, so at least one of the seven steps violates it. The proof does not say which. It is a written proof, not part of that paper's Lean supplement. It does not appear to answer Question 8.6, which asks for a leaf that lowers the running time to a smaller unbounded order.

An earlier version missed this prior disproof. Priority for Question 8.6 is unknown.
