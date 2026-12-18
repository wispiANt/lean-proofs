# Adding two rows and two columns

Call an integer matrix good if every entry is at least 2 and both its determinant and the determinant obtained by cubing each entry are +1.

Start with these two matrices of orders four and five.

```
2 2 5 5       2 3 4 3 2
2 2 2 3       2 2 2 3 4
3 5 2 5       2 4 5 4 4
4 5 3 6       3 4 5 3 2
              5 4 3 4 7
```

Expanding along the first row down to three-by-three minors gives +1 in all four determinant calculations. The Lean proof checks the resulting integer expressions directly.

Given a good matrix A of order m ≥ 4, copy its first two columns to the right. Append the following rows for any natural number t, with all intervening entries equal to 2.

```
 2   3   t+2   2 ... 2   |   5   4
21  17     2   2 ... 2   |  23  18
```

Every entry is at least 2. Either leave the entries unchanged or cube them individually. In each case subtract the first two columns from their corresponding copies. This is right multiplication by a block upper triangular matrix with identity diagonal blocks and the negative column selector above the diagonal. Its determinant is 1. The resulting upper right block vanishes. The lower right blocks in the two cases are

```
3  1        117   37
2  1       2906  919
```

Their determinants are 3 − 2 = 1 and 107523 − 107522 = 1. The upper left block also has determinant 1 by hypothesis. Multiplying the diagonal block determinants proves both claims. Relabeling rows and columns by the same bijection preserves each determinant.

Starting at four and five and increasing by two covers every order at least four. At any fixed order n ≥ 6 choose a good matrix of order n − 2. In its extension the third entry in the first appended row is t + 2, so different natural parameters give distinct matrices. This proves infinitude at that order.
