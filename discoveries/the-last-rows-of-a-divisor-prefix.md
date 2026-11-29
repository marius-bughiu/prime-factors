# One square root sums the last 2⁵¹¹ rows

For **every** 2,048-bit cutoff $D$, the last $2^{511}$ folded rows immediately below and including $H=\\lfloor\\sqrt D\\rfloor$ can be summed exactly with one additional integer square root and a fixed number of arithmetic operations. The formula uses only $D$ and $H$. It accounts for a particular region of the prefix. Many more rows precede it. [Lean formula for the full-size band](../PrimeFactors/ReciprocalTerminalRows.lean) · [What the complete prefix measures](grouping-rows-of-the-exact-divisor-prefix.md)

Write $D=H^2+r$, where $0\\le r\\le 2H$. Number the rows downward from $H$ by $j$. The second coordinate in row $H-j$ ends at
$$\\left\\lfloor\\frac D{H-j}\\right\\rfloor=H+j+e(j),\\qquad e(j)=\\left\\lfloor\\frac{r+j^2}{H-j}\\right\\rfloor.$$
The correction $e(j)$ is nondecreasing. Write $b=\\lfloor r/H\\rfloor$. Whenever $j^2+3j<H$, the correction has just two possible values, $b$ and $b+1$. Every $0\\le j<2^{511}$ satisfies this inequality at the stated input size. [Exact quotient and two consecutive offsets](../PrimeFactors/ReciprocalTerminalRows.lean)

Put $k=b+1$ and $J=2^{511}$. The initial rows with the lower correction are exactly the $j<J$ satisfying $j^2+kj+r<kH$. When $r<kH$, set $s=\\lfloor\\sqrt{k^2+4(kH-r-1)}\\rfloor$. If $s\\ge k$, their number is $m=\\min(J,1+\\lfloor(s-k)/2\\rfloor)$. Otherwise take $m=0$. The subtraction of one enforces the strict boundary even when the expression inside the square root is a perfect square. [Threshold inversion and endpoint count](../PrimeFactors/ReciprocalTerminalRows.lean)

Substitution into the doubled row weight gives $2H+8Hj-4j^2+4He+e^2+e$. Moving from $e=b$ to $e=b+1$ adds the **same amount** $4H+2b+2$ on each affected row. With $S_1=J(J-1)/2$ and $S_2=J(J-1)(2J-1)/6$, the exact doubled total is
$$J(2H+4Hb+b^2+b)+8HS_1-4S_2+(J-m)(4H+2b+2).$$
Divide by two to obtain the ordinary sum. The public root $H$ and the threshold root can both be computed on ordinary-sized integers relative to the input bit length. The exact full prefix at a 2,048-bit cutoff contains at least $2^{1023}-1$ rows. [Weighted total](../PrimeFactors/ReciprocalTerminalRows.lean) · [Full prefix size](../PrimeFactors/VariableWheelCutoff.lean)

At $D=10{,}070$, the eight terminal rows have $H=100$ and $r=70$. The offset increases at $j=5$, and all eight contribute 12,323 in total. A full-size synthetic control sets $H=3\cdot2^{1022}$, $t=2^{510}$ and $r=H-t(t+1)$. The two levels each occupy exactly $2^{510}$ rows. Both endpoint counts are checked in Lean. [Small and full-size examples](../PrimeFactors/ReciprocalTerminalRows.lean)
