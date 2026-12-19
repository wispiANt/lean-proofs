# The pendant wheel: Conjecture 7.9 fails and Question 8.6 has a positive answer, conditional on FMS II Theorem 1.4

## 1. Setting

For a fixed graph H, the H-bootstrap process on a graph G on vertex set V runs in synchronous rounds: G_{i+1} is G_i plus every pair xy such that G_i + xy contains a copy of H (not necessarily induced) that uses xy. The running time τ_H(G) is the least t with G_{t+1} = G_t, and M_H(n) is the largest τ_H(G) over graphs G on n vertices.

**Conjecture 7.9** (Fabian, Morris and Szabó, survey arXiv:2602.12736v2, Section 7.3, p. 32; published in Surveys in Combinatorics 2026, London Mathematical Society Lecture Note Series 505, CUP, pp. 141–188, doi:10.1017/9781009766012.006). For any connected H and u ∈ V(H), M_{H_u+}(n) = O(1) or Θ(M_H(n)). Here H_u+ is H with a pendant edge attached at u.

**Question 8.6** (Fabian, Morris and Szabó, arXiv:2311.18786, p. 25; published in J. Combin. Theory Ser. B 172 (2025) 44–79, doi:10.1016/j.jctb.2024.12.006). Is there a graph H and v ∈ V(H) with deg_H(v) = 1 such that M_H(n) = o(M_{H−v}(n)) and M_H(n) = ω(1)?

Numbers and pages are those of the arXiv versions; we could not check the numbering in the published survey.

Let C be the six-cycle, W the wheel with six spokes (the cone over C, hub h), and F the graph W with one leaf attached at h. F has 8 vertices.

## 2. Results

**Theorem.** For n ≥ 7, ⌊log₅(n − 1)⌋ ≤ M_F(n + 1) ≤ 5(M_C(n) + 2) + 1.

By Fabian, Morris and Szabó, *Slow graph bootstrap percolation I: Cycles* (Innovations in Graph Theory 3 (2026) 89–126, doi:10.5802/igt.19; arXiv:2308.00498), Theorem 1.2, M_C(n) = ⌈log₅(2n + 6)⌉ for large n. So M_F(n) = Θ(log n).

**Corollary.** Assume M_W(n) = Ω(n), which is Theorem 1.4 of arXiv:2311.18786 applied to W. W is connected with δ(W) = 3 and Δ(W) = 6. Then M_F(n) = o(M_W(n)) and M_F(n) = ω(1). So Conjecture 7.9 fails at H = W with u the hub. F with v its leaf answers Question 8.6 positively, since F − v = W and the leaf has degree 1.

## 3. Upper bound

Work in a host graph on n + 1 ≥ 8 vertices.

1. **Hubs become universal.** Suppose a new edge xy of G_{i+1} comes from a copy of F with hub a. Then G_{i+1} contains the whole copy, so it contains a copy of W with hub a. For any vertex z not adjacent to a, that copy plus the edge az is a copy of F using az, with z as the leaf. Such a z lies outside the copy of W, since the hub is adjacent to every rim vertex. So a is universal in G_{i+2}. Lean: `twoRounds`, `liftRim`.
2. **Quiet rounds are C₆ rounds.** Fix a universal vertex p. Call a round quiet if every witness for every new edge has a hub already universal in G_i. For a missing edge xy, such a hub cannot be an endpoint, so xy must be a rim edge. Swapping the hub with p fixes x and y and gives a five-edge simple path from x to y in G_i − p. Conversely, such a path together with xy, hub p and a spare leaf gives a copy of F in G_i + xy. So on G − p a quiet round is exactly one round of the C₆-process. Lean: `project`, `avoidHub`.
3. **Five universal vertices finish.** If u₁, …, u₅ are universal, any missing xy lies on the six-cycle x, y, u₂, u₃, u₄, u₅. With hub u₁ and any further vertex as the leaf, this gives a copy of F. So the next round is complete. Lean: `five`.
4. **Blocks.** Put m = M_C(n). If the first m + 1 rounds of a block are quiet, the process is already fixed by time m from the start of the block. Without an initial universal vertex the first quiet round adds nothing, and otherwise projection gives the C₆ bound. If one of these rounds is exceptional, a previously nonuniversal hub becomes universal within the block of m + 2 rounds. After five such blocks the process has stopped or has at least five universal vertices. One further round suffices. Lean: `quietBlock`, `upperAux`, `upper`.

## 4. Lower bound

Take the fan: a path 0, 1, …, n − 1 plus an apex p joined to all of it (n + 1 vertices).

1. The C₆-process keeps the path bipartite, since a new edge closes a path with five edges and joins opposite colour classes. So G_i − p stays triangle-free.
2. Only p can be the hub of a copy of F. Assume inductively that G_i − p equals the cycle process on the path at time i. Suppose a witness has hub a ≠ p. Choose one endpoint z of the new edge with z ≠ a. Discard p and z from the rim if present. Two consecutive rim vertices remain, and their triangle with a avoids z, so all three edges already lie in G_i − p, a contradiction. Hence each round of the F-process on the fan is a round of the C₆-process on the path. Lean: `apexOnly`, `fanRun`.
3. In the C₆-process on the path, every edge of G_t joins vertices at distance at most 5^t along the path. A new edge closes five edges, each of span at most 5^t. Concatenating five edges of span 5^t realises span 5^{t+1} whenever it fits. So the pair {0, 5^t} becomes an edge at round t and not before. Hence τ_F(fan) ≥ t whenever 5^t < n, which gives τ_F(fan) ≥ ⌊log₅(n − 1)⌋. Lean: `pathBounds`, `front`, `lowerTime`, `lower`.

## 5. Asymptotics

From §3 and Theorem 1.2 of arXiv:2308.00498 (in Lean, `cycle_upper`, through the ported formalization described below), M_F(n) ≤ c log n. From §4, M_F(n) ≥ ⌊log₅(n − 2)⌋ for n ≥ 8, so M_F(n) → ∞. If M_W(n) ≥ n/b (Theorem 1.4), then M_F(n)/M_W(n) ≤ bc log n / n → 0. So M_F is neither O(1) nor Θ(M_W).

The survey's heuristic for Conjecture 7.9 treats the process between pendant rounds as the Ĥ-process, here the W-process. During quiet rounds with a universal vertex, deleting that vertex gives exactly the C₆ dynamics. The block argument bounds the cost of exceptional rounds.

## 6. What is assumed

- **Assumed, not formalized:** M_W(n) = Ω(n) (`WheelLower`). This is Theorem 1.4 of arXiv:2311.18786 applied to W. Lean proves that the first conclusion of Theorem 1.4 (`Theorem14`) implies it (`theorem14_wheel`), using W connected, δ(W) ≥ 2 and Δ(W) ≥ 3.
- **Formalized:** the C₆ upper bound M_C(n) = O(log n). The ported library `FMS1/` (from A. J. Lizardi's repository github.com/alejlizardi/prove2me-missions, commit 228e0b1, Apache-2.0) proves the even-k upper bound of Theorem 1.2 of arXiv:2308.00498. `PendantWheel.Cycle` shows that its C₆ round equals the one here and specialises the bound to k = 6.

## 7. Relation to the sources

The question and the conjecture are from Fabian, Morris and Szabó. FMS II (Section 8.2) notes that in every case the authors knew, a pendant edge either had no significant effect on the running time or dropped it to a constant; the survey's heuristic before Conjecture 7.9 is the one discussed in §5. The idea of fixing the wheel hub and comparing with the six-cycle process came from an AI scouting session. The proof above was written for this package; it is short and elementary given FMS I and FMS II.

An AI literature search (as of 2026-12-15) found no earlier counterexample to Conjecture 7.9 or answer to Question 8.6; this is not a claim of priority. It covered the web, GitHub, MathOverflow, arXiv, Semantic Scholar and OpenAlex citations of the survey and of FMS II, the Palomar registry, and the survey v2 (March 2026), which still lists 7.9 as open. The full texts of the citing papers arXiv:2508.03835, 2604.04607, 2604.22630 and 2612.01128 were read; none settles Conjecture 7.9 or Question 8.6. L. V. H. Le, *Tree bootstrap percolation can take quadratically many rounds* (Zenodo, doi:10.5281/zenodo.24963040, 2026), disproves Conjecture 8.3 of FMS II and answers its Questions 8.1 and 8.4 up to constant factors; these are different statements.
