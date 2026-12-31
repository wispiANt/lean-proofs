# Why every greedy run is short

Let $2\le r<n/2$, put $t=n/r>2$, and use natural logarithms. Take a minimum base of size $b$ for the group in question. We bound an arbitrary greedy run, including every tie choice. The definitions and statement appear in [Challenge.lean](Challenge.lean).

## 1. Two costs of encoding the letters

Record the membership of each letter in the base sets as a binary column. Equal columns form cells. The symmetric stabilizer consists precisely of the permutations within cells. For an alternating base, a triple of equal columns permits a 3-cycle and two repeated pairs permit a product of disjoint transpositions. Equivalently, the product of any two distinct swaps within cells is even and nonidentity. Thus all columns are distinct except possibly one repeated pair. A symmetric base is also an alternating base.

The $n$ columns have total weight $br$. Let $W$ be the set of distinct columns. Counting each once gives total weight at most $br$. Add one to each weight at most one and a further one to the zero weight if present. Every adjusted weight is at least two. There are at most $b$ unit columns and one zero column in $W$, so the additions cost at most $b+2$. Thus $2(n-1)\le 2|W|\le br+b+2$. If $br\le n-2$, this forces $b\ge n-2$. But then $br\ge2b\ge2(n-2)>n-2$ since $n\ge5$. Hence
$$br\ge n-1.$$

Write $E(t)=\log t+(t-1)\log(t/(t-1))$. Give each possible column $u$ of weight $k$ probability
$$Q(u)=(1/t)^k((t-1)/t)^{b-k}.$$
These probabilities sum to one by expanding a product of $b$ sums. For distinct columns sum $\log(nQ(u))\le nQ(u)-1$. If one column occurs twice, use $\log(nQ(u)/2)\le nQ(u)/2-1$ for each copy. The sum of the right sides is at most zero. Substituting the total weight gives
$$n\log n-2\log 2\le brE(t).$$

## 2. Reserve the final choice

For each prefix, orbit–stabilizer makes a largest orbit equivalent to a smallest child stabilizer. If a symmetric stabilizer has order $D>1$, some cell contains a swap. Sign is then onto and the alternating order is $D/2$. If $D=1$ the alternating order is one. Only orders one and two acquire a new tie, and both terminate the alternating run. Hence every step before the last minimizes the symmetric child order, even for an alternating run. After each such step the symmetric stabilizer remains nontrivial.

An empty run already satisfies the bound by the coverage inequality. For a nonempty run set aside the last choice. We analyze only the remaining prefix. In particular we need no rule for breaking a terminal tie.

## 3. Compare one-letter extensions

Fix the current cells and write $H(S)$ for the order of the symmetric subgroup that also preserves a set $S$ of letters. For $i\notin S$, let $a,b'$ count letters in its cell inside and outside $S$. Then
$$H(S)(a+1)=H(S\cup\{i\})b'.$$
Indeed the two stabilizers of the letter $i$ coincide, while its orbits have sizes $b'$ and $a+1$. This proves the marginal comparison from §2 of [del Valle and Roney-Dougal](https://arxiv.org/pdf/2503.23964v1) directly.

For the chosen set $X$ write $a,c$ for each cell's selected and unselected counts. Let $s$ be the least $(c+1)/a$ among cells with $a>0$. In every cell
$$sa\le c+1,\qquad c\le s(a+1).$$
For the second inequality remove a letter attaining the minimum, leaving $T$ with $H(T)=sH(X)$. Adding any previously unselected letter gives order at least $H(X)$. Its cell in $T$ has at least $c$ letters outside and at most $a$ inside. The one-letter identity gives the result, even for a letter in the removal cell. The case $c=0$ is automatic. Some cell has $c>a$ since $n-r>r$, so $s\ge1$. The first inequality remains valid for all subsets of $X$. Inserting the letters successively thus gives $H(\varnothing)\ge s^r H(X)$.

## 4. Count the two kinds of step

Maintain an upper bound $M\ge1$ on all cell sizes, initially $n$. Write $H$ for the current symmetric order. The potential is $P=\log H+n\log M$.

**Small cells.** If $M<2s+1$, then $sa\le c+1$ forces $a\le1$. If $s=1$, all cells have size at most two and $c\le a+1$ forces every doubleton to split. That would terminate the symmetric run, excluded in the prefix. Hence $s>1$, and a selected letter always leaves a nonempty remainder. The cell count increases by at least $r$ and we retain $M$. The potential cannot increase.

**Large bound.** If $M\ge2s+1$, both counts are at most
$$\frac{s(M+1)}{s+1}\le\frac{M}{1+1/(2s)}.$$
This follows by combining the two count inequalities separately with $a+c\le M$. Use the last expression as the new bound. It is at least one. The potential drops by at least
$$r\left(\log s+t\log(1+1/(2s))\right)>rE(t)/2.$$

To see the strict inequality, for $u>0$ apply $\log z\le z-1$ to $t/(u+1)$ and $tu/((t-1)(u+1))$ with weights $1,t-1$. The weighted right sides cancel, giving
$$E(t)\le\log u+t\log((u+1)/u).$$
Taking the parameter on the left to be 2 and $u=t-1$ shows $2\log 2\le\log(t-1)+2\log(t/(t-1))<E(t)$. Taking $u=2s$ with parameter $t$ proves the drop.

## 5. Sum the charges

For $n\ge5$ we have $16n!<n^n$ by checking five and multiplying by $n+1$ in the induction step. Hence initially
$$P<2(n\log n-2\log 2)\le2brE(t).$$
The potential stays nonnegative, so fewer than $4b$ large-bound steps occur. If there are $k$ small-cell steps, the last prefix state has at least $1+kr$ cells and strictly fewer than $n$ since it is still active. Thus $kr<n-1\le br$. Restoring the final choice gives $k+1\le b$, and the total length is strictly below $5b$.

This covers the whole uniform subset range stated above. Combined with Theorem 1.2 of del Valle and Roney-Dougal it completes the almost simple primitive alternating-socle family with factor 11. The combination uses their paper separately. These two Lean results alone do not settle the general conjecture.
