# Matching deletion in three parts

## 1. Build the example

Number the positions in each of three parts from 0 to 10. Give positions 0 through 6 the labels 1 through 7 respectively, and give the last four positions label zero. A row picks one position per part. Take as edges all rows labelled either entirely zero or some permutation of $(i,i,0)$ for a positive label $i$.

In `Good` and `Ex` the vertex in part $p$ at position $x$ has number $11p+x$. Every vertex has a unique such description. The parts therefore partition all 33 vertices, and each edge meets each part exactly once. The all-zero rows supply edges. Two rows are disjoint precisely when their positions differ in every part. Thus a matching after deleting a set $S$ is a family of rows avoiding the deleted positions and injective in each column. Conversely such rows give a matching of the same size (`le_matchingNum`, `matchingNum_le`).

## 2. Bound the size of any surviving matching

Let $m$ be its size and $z$ the number of deleted zeros. At most seven rows contain a positive pair. Indeed, two pairs of the same label would use a common part and hence the same vertex there. Among the $3m$ entries there are therefore at most 14 positive entries and at most $12-z$ zeros. This proves $3m+z\le26$ (`rows_le`). Also, if a part loses $t$ vertices then $m+t\le11$ by injectivity in that part (`rows_le_part`).

## 3. Construct surviving matchings

Let $d=|S|$. We can construct $m$ rows whenever

$$m\ge7,\qquad d+m\le11,\qquad 3m+d\le26.$$

For each part $p$ let $s_p$ count deleted zeros. Split the positive labels into untouched labels $U$, labels $H_p$ deleted only in part $p$, and labels $W$ deleted in at least two parts. Write $u,h_p,w$ for their respective sizes. Counting labels and then deletions gives

$$u+\sum_p h_p+w=7,\qquad \sum_p(s_p+h_p)+2w\le d.$$

Skip the labels in $W$. Pair each label of $H_p$ in the two other parts. Each untouched label can be paired in any two parts. We choose its omitted part as follows (`exists_types`).

In part $p$, at most $11-m$ vertices can remain unused, including deletions. Already unused are $s_p$ zeros and one vertex for each label in $H_p$ or $W$. The remaining capacity $c_p=11-m-s_p-h_p-w$ is nonnegative since $s_p+h_p+w\le d$. Moreover

$$\sum_p c_p-u=26-3m-\sum_p s_p-2w\ge0.$$

Assign as many untouched labels as possible to omit part 0 up to its capacity, then do the same for part 1. The rest fit in part 2. Thus in each part the number of positive positions used is at least $m+s_p-4$.

Put each selected pair in its own row, indexed by the label minus one. The seven possible indices fit because $m\ge7$. In column $p$ at most $4-s_p$ entries remain blank. Inject those blanks into the surviving zero positions of that part. Each row now has the required form, even when its label was skipped or its index is beyond the seven labels. No column repeats a vertex, and every entry survives (`exists_rows`, `le_matchingNum_delete`).

## 4. Determine the two minima

With no deletions, sections 2 and 3 give matching number exactly 8 (`Ex_matchingNum`). With at most two deletions, section 3 still gives eight rows. With at most four deletions it gives seven. Neither two deletions for a drop of one nor four for a drop of two can work. These exhaust the choices in Conjecture 4.3 at rank three (`not_weakLovaszMatchingConjectureFor_three`).

Delete vertices 7, 8 and 9, all zeros in the first part. Then $3m+3\le26$, so $m\le7$ (`delete_three`). Instead delete vertices 0 through 4 in that part. Only six positions remain there, so $m\le6$ (`delete_five`). Together with the bounds for every smaller deletion set, these witnesses give the attained minima 3 and 5 (`exists_deletion_costs_three_five`).
