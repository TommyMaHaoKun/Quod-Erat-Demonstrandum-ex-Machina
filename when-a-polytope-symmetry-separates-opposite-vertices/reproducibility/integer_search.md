# An integer-coordinate description

The manuscript gives a six-dimensional centrally symmetric simplicial polytope with an order-three face automorphism \(b\). If \(a\) denotes central inversion, the relations are \(aba=b^{-1}\) and \(ab\ne ba\).

Such a polytope also exists with integer coordinates. Each facet is a simplex, so the six rows given by its vertices are independent and all the other vertices lie strictly on the interior side of its supporting hyperplane. These finitely many strict determinant conditions persist under small perturbations. Approximate one vertex of each opposite pair by rational coordinates and move its mate oppositely. Every old facet survives. Its ridges are still incident to two old facets each, since they were already paired before the perturbation. A polytope's facet adjacency graph is connected, so there are no further facets. The same combinatorial action persists. Clearing denominators gives integer vertices.

The script specifies an integer witness by a terminating search. It first orders antipodally closed point sets by increasing maximal coordinate magnitude and then by increasing number of pairs. At a fixed height and number of pairs, representatives whose first nonzero coordinate is positive are ordered lexicographically. This exhausts all possibilities. Once the facet set is known, the script tries every possible image of an ordered base facet in lexicographic order. A bijection on a simplex facet determines the image of every adjacent simplex facet, since precisely two facets contain each ridge. Propagating around the connected facet graph either finds an inconsistency or specifies the whole permutation. A final test independently checks the resulting permutation on all facets and verifies the displayed relations.

For the facet test, form the matrix \(M\) whose rows are a candidate set of six vertices. If \(\det M\ne0\), solve \(M n=\mathbf1\) by Cramer's rule, clearing denominators. All supporting planes of a full-dimensional paired point set have this normalization because the origin is interior. An inequality \(n\cdot x\le1\) valid on every listed vertex defines a facet, and the simplicial test requires exactly six equalities. A point not on any facet, a nonsimplicial facet or failure to span causes rejection. All calculations use integers.

Run with Python 3.10 or later using no third-party packages.

- `python integer_search.py` runs the determinant, facet, permutation and enumeration self-tests in small dimensions.
- `python integer_search.py check example.json` verifies a proposed six-dimensional certificate containing integer vectors in `representatives` and the permutation in `rotation`. The vertex order is \(v_0,-v_0,v_1,-v_1,\ldots\), with indices starting at zero.
- `python integer_search.py search` specifies the search above and prints its first result as JSON. This is an existence algorithm of unestimated cost. The tests do not run the exhaustive six-dimensional search.
