# Asymptotic packing of transitive triples in tournaments

Fix ε > 0. We seek one threshold that works for every tournament of every order n above it. Write W for the total weight of a fractional packing. Its weights are nonnegative, vanish outside transitive triples and sum to at most one through each arc. Rounding needs a further property. Two distinct arcs should have little weight on the triples that contain both. We achieve this by spreading the weight over many small samples.

## 1. The fractional input

For a tournament on s vertices, `FracTT3.frac_packing_ceil` gives weight at least
⌈s(s−3)/6⌉ = s(s−1)/2 − ⌊s²/3⌋. Here is how the [fractional library](FracTT3/Basic.lean) obtains it.

Assign symmetric pair weights x in [0,1] with sum at most two on each transitive triple. Their total is at most ⌊s²/3⌋. Indeed, remove a triangle of maximum weight H. For each outside vertex the three joining weights sum to at most two. If H ≤ 2, add the three replacement-triangle inequalities and subtract H to get twice the joining sum at most 2H. Otherwise the chosen triangle is cyclic. Of the three replacements at least two are transitive, since a four-vertex tournament has at most two cyclic triangles (expand the cyclic orientations of the chosen triangle and two replacements to obtain opposite directions on one pair). Their weights sum to at most four and the other is at most H. This gives the same joining bound. The loss is at most 3 + 2(s−3), precisely the difference of the two floor bounds at s and s−3. Orders zero through two start the induction.

For clarity, let V be the desired fractional total. Zero weights suffice when V ≤ 0. Otherwise the proof maps a box of nonnegative triple weights and slacks bounded by R = s²+1 to the ordered-pair loads plus slacks and total weight less an objective slack. If the target (all ones, V) lies outside this compact convex image, strict separation gives coefficients y on pairs and μ on the objective. Write the separating level as −Rδ with δ > 0 since the image contains zero. Testing individual generators yields y > −δ on every pair and sum(y on a transitive triple) + μ > −δ. The target gives ∑y + μV < −Rδ, forcing μ < 0.

Put d = −μ + 2δ and x = max(0, 1 − (y+δ)/d), using the actual arc direction on each pair. These weights meet the preceding hypotheses. On a transitive triple a zero weight suffices, and otherwise the generator inequality bounds their sum by two. Summing y in both directions gives at least d(1−x) − 2δ per unordered pair. Including the diagonal yields ∑y ≥ dV − s²δ, contradicting strict separation. This proves feasibility.

## 2. Spreading the weights

In [Averaging.lean](TT3Asymptotic/Averaging.lean), fix s ≥ 3 and n ≥ 1. For each map from s labels to n vertices, take the fractional packing on the pulled-back tournament if the map is injective, and zero otherwise. Push ordered triples forward, add their weights and divide by D = s(s−1)n^(s−2).

* A specified ordered pair of distinct labels has at most n^(s−2) maps to a given ordered pair. Thus the load before division is at most D.
* Each sample triple weighs at most one by its arc load. Only distinct labels contribute, and fixing their images leaves n^(s−3) choices. A triple therefore receives at most s³ n^(s−3)/D = s²/((s−1)n) = κ.
* A collision fixes one image in terms of another. At most s² n^(s−1) maps collide by a union bound. Each injection contributes at least s(s−3)/6. Consequently W ≥ (n²/6)(1−2/(s−1))(1−s²/n).

## 3. Rounding

In [Main.lean](TT3Asymptotic/Main.lean), use all n² ordered pairs as points and each transitive triple's arc set as a hyperedge. Sum weights over equal arc sets. This preserves the total and loads. Two distinct arcs in a triple determine a set of at most four endpoints containing all its vertices. Thus at most 4³ ordered triples contribute to their joint load, which is at most 64κ.

For β > 0, `Nibble.fracNibble_leUniform` at rank three provides positive γ and C. With nonempty edges of size at most three, loads at most one and joint loads at most γ, it gives a matching of size at least (1−β)W − βn² − C. The [rounding library](LeanPool/AsymptoticTrianglePacking/Internal/WeightedBoundedEdges.lean) uses the following argument.

* **Pad the edges.** The general lemma extends each edge to size three using dummy points and splits its weight evenly among extensions. Our edges already have size three. Extra points still supply a large total unused capacity S. Original loads are unchanged, and enough dummy points keep the joint loads small.
* **Fill the unused capacity.** Add two columns of m = ⌈S⌉ new points each. For each old point, split its unused capacity equally among the m² edges joining it to one point from each column. Old loads become one, new loads are S/m, and each new joint load is at most 1/m. A matching uses at most m of these edges because it cannot repeat a point in the first column.
* **Select a nearly regular hypergraph.** A small joint load bounds the weight of each edge. Scale weights by a large integer D chosen before fixing the joint-load tolerance, so every scaled weight is at most one. Beck–Fiala rounding replaces these weights by zeros and ones while changing each point sum and each pair sum by at most a constant depending only on the edge size. The resulting hypergraph therefore has degrees close to D and codegrees small compared with D.
* **Build a matching in rounds.** The [nibble argument](LeanPool/AsymptoticTrianglePacking/Internal/NearRegularNibble.lean) samples remaining edges independently with small probability. Keep sampled edges that meet no other sampled edge and remove all edges touching the newly covered points. First and second moment estimates give a choice that covers a fixed fraction of the remaining points while controlling remaining degrees outside a small exceptional set. After a bounded number of rounds only a small fraction remains uncovered.

With error parameter b = β/4, the matching has size at least (1−b)(W+S). Discarding the added edges costs at most ⌈S⌉, leaving at least (1−b)W − bS − 1. The padding uses at most 3W plus a constant number of extra points. As W ≤ n² by nonempty edges and unit capacities, S ≤ 4n² plus a constant, giving the stated bound. Project the padded edges back. Their nonempty original parts prevent repeated projections.

Choose one witnessing triple per matched arc set. Different sets yield different triples, and the matching gives arc disjointness.

## 4. Choosing the threshold

Take β = min(ε/4, 1/2), then an integer s ≥ 4/ε + 4. Choose a natural n₀ at least

    1 + 64s²/((s−1)γ) + 4s²/ε + 4C/ε.

For n ≥ n₀ we have 64κ ≤ γ. Each of 1/(s−1), s²/n and C/n² is at most ε/4. In the product (1−β)(1−2/(s−1))(1−s²/n), the first two factors lie in [0,1], so the loss from one is at most β + 2/(s−1) + s²/n ≤ ε. The matching therefore loses at most εn²/6 + εn²/4 + εn²/4 from n²/6. This proves the stated lower bound for every ε > 0.

For context outside the formalized lower bound, counting three arcs per triple gives the elementary upper bound n(n−1)/6. Together these estimates determine the leading term and leave the exact finite minimum in Yuster's Conjecture 1.1 undetermined.
