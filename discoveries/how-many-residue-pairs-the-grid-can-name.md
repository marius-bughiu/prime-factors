# How many residue pairs the grid can name

Fix a product residue `N ≡ 1 mod 8` and a modulus `L=8D`, with `D=2^d`. Exactly **D+1** unordered residue pairs remain once a pair and its simultaneous negative receive the same label. Consequently the complete answer admits a fixed-length encoding in exactly **d+1 bits**. This counts modular possibilities for a known product residue. It assigns no frequency to the distinct-prime products that realize them. [Capacity and encoding theorem](../PrimeFactors/PlusGridOrbitCapacity.lean)

| Modulus L | 8 | 16 | 32 | 64 | 128 | 256 |
|---|---:|---:|---:|---:|---:|---:|
| Attainable classes per product residue | 2 | 3 | 5 | 9 | 17 | 33 |
| Minimum fixed-length bits | 1 | 2 | 3 | 4 | 5 | 6 |
| Positive-grid parity coordinates | 1 | 2 | 4 | 8 | 16 | 32 |

An odd first coordinate `x` determines its partner `N/x modulo L`. There are `L/2` choices of `x`. Swapping the coordinates fixes precisely the four square roots of `N` modulo `L`. Every other swap orbit has size two, so there are `L/4+2` unordered pairs. Simultaneous negation then pairs these labels with no fixed points. In fact the two coordinates agree modulo 4 and changing both signs exchanges the class 1 with the class 3. Keeping the common orientation 1 modulo 4 therefore selects exactly one label from each pair of labels. This gives `L/8+1` classes, two with equal coordinates and `D−1` with unequal coordinates. [Unordered pair count](../PrimeFactors/DyadicFactorOrbitCount.lean) · [Simultaneous negation](../PrimeFactors/PlusGridOrbitCapacity.lean)

The total stays the same when the product changes from 1 to 9 modulo 16. At `L≥16`, each oriented first-coordinate class, 1 or 5 modulo 8, has `D` elements and keeps its partner in the same class. Squares from the first class equal 1 modulo 16 and squares from the second equal 9. Thus the class selected by `N mod 16` has both oriented square roots and contributes `D/2+1` labels. The other contributes `D/2`. For example, modulo 16 a product of 1 gives the three labels (1,1), (9,9), and (5,13). A product of 9 gives (5,5), (13,13), and (1,9). For `L=8`, each class consists of one diagonal label. [Residue class counts](../PrimeFactors/PlusGridOrbitCapacity.lean)

The `D` leading parity coordinates distinguish all `D+1` states. The minimal `d+1` bits give the length of an arbitrary encoding once the state is known. Selecting measurements also requires showing that their values distinguish the attainable states. For example, at `L=64` a four-bit state index can name nine outcomes, and the explicit diagonal residue pairs `(1,1)` and `(33,33)` agree in the first seven leading parities. [Full-grid classification and diagonal witness](../PrimeFactors/PlusGridNewtonInversion.lean)

The same minimum is attainable using affine parities of a supplied complete raw word. Each check takes the XOR of a fixed selection of its coordinates and can add a fixed bit. For a fixed public residue, the `D+1` admissible words admit `d+1` such checks with distinct outputs. This counts the output bits. Evaluating a check can still require many coordinates of the word. [Interpolation on the actual residue states](../PrimeFactors/PlusGridStateInterpolation.lean)
