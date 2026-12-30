# Recovering the two marked sets

## What counts

Write $m=|E|$, $h=|H|$, and let $d(x)$ count blocks of $H$ through $x$.
A set $S$ of size $k+1$ qualifies if some pair in $E$ lies in $S$ and
deleting either endpoint gives a block in $H$. Count each qualifying set once
in $J$. For $k=3$ the two points outside the pair are exactly the common
vertices of the triples in [Question 5.2](https://arxiv.org/pdf/2307.15379v3#page=16).

## A reversible count

Choose a single eligible pair $p(S)$ for every qualifying set, and let $b(e)$
count the sets marked by $e$. For each $e$ take an endpoint $x$ and an ordered
pair $S,T$ marked by $e$, allowing $S=T$. With $y$ the other endpoint, record

$$
(x,U,V)=(x,S\setminus\{y\},T\setminus\{x\}).
$$

Both blocks belong to $H$ and $x$ lies in $U$ alone. From the output we recover
$T=V\cup\{x\}$, then $e=p(T)$, then $y$ and finally $S=U\cup\{y\}$.
This uses the fixed choice even when other pairs were eligible. For each $x$
there are $d(x)(h-d(x))$ possible outputs. Thus Cauchy–Schwarz gives

$$
2J^2 \le 2m\sum_e b(e)^2
\le m\sum_x d(x)(h-d(x))
= m\left(kh^2-\sum_x d(x)^2\right).
$$

The last identity counts the $kh$ incidences by vertex. It also shows that
the subtraction in the natural numbers is exact. Another Cauchy–Schwarz
inequality gives $n\sum_x d(x)^2\ge (kh)^2$, hence for $n\ge k$,

$$
2nJ^2\le k(n-k)mh^2.
$$

No division was needed. Empty families or $n\le k$ give $J=0$.
At rank three with $mh>0$ we have $n\ge3$. Division gives a ratio at most
$(3/2)(1-3/n)<3/2$.

## Finite equality and the supremum

Extend Chao and Yu's construction to $k$ classes of size $q\ge2$.
Take all within-class pairs and all transversals. Set $n=kq$.
Summing the pair counts over the classes gives $2m\le q(n-k)$.

For a transversal $U$ and an outside point $x$, adding $x$ doubles its
class. Removing its old representative gives another transversal, so the
enlarged set qualifies. Every internal pair in it contains $x$, since no
internal pair lies in $U$. Send the extension to the enlarged set and the
distinguished endpoint $x$ of its chosen pair. Deleting $x$ recovers $U$.
Consequently $h(n-k)\le2J$. Combining the two estimates gives

$$
2k(n-k)mh^2\le n(h(n-k))^2\le 4nJ^2.
$$

This is the reverse finite inequality. A constant choice of second coordinate
gives a transversal. Since $n>k$, the extension count forces $J>0$ and then
$m>0$. At rank three equality gives $3/2-3/(2q)$.
For any $\varepsilon>0$ take an integer $q>\max(1,3/(2\varepsilon))$.
These examples approach the strict upper bound as required.
