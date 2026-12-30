# The argument

A machine with prior $`\mathrm{Beta}(a,b)`$ has mean $a/(a+b)$ and concentration $a+b$. A success adds one to $a$, a failure adds one to $b$. Write $X^+$ and $X^-$ for the machine after a success or a failure and $`\mu(X)`$ for its mean. Put $u_+=\max(u,0)$.

Let $D_n(L,R)$ be the advantage of pulling $L$ first, with $n$ pulls in total and optimal play after the first. Berry's $`\Delta_n(R,L)`$ is $-D_n(L,R)$. The repaired conjecture then reads: if $R'$ has more data than $R$, no larger mean, and $D_n(L,R')\ge 0$, then $D_n(L,R)\le D_n(L,R')$.

## Two tools

**Exchange.** Compare both first pulls with trying each machine once and playing optimally afterwards. For $n\ge 1$ this gives

```math
D_{n+1}(L,R)=E\,D_n(L^{\pm},R)_+-E\,D_n(R^{\pm},L)_+ ,
```

where the sign is the random result of the first pull. This is `exchange` in [UpToThree.lean](BerryC/UpToThree.lean). It is formula (3.7) in Berry's paper.

**Monotonicity.** If $T$ has at least the successes and at most the failures of $R$, then $D_n(L,T)\le D_n(L,R)$. This follows by induction from the exchange formula (`mono`).

Monotonicity reduces the conjecture to equal means. If $R'$ adds $i$ successes and $j$ failures without raising the mean, stop at the smaller number of failures that keeps the mean. The remaining failures can only help $L$. So it is enough to show for $R'$ with the mean of $R$ and a larger concentration

```math
D_n(L,R)>0\quad\Longrightarrow\quad D_n(L,R)\le D_n(L,R').\tag{1}
```

## Up to three pulls

Let $p$ and $q$ be the means of $L$ and $R$. $D_1=p-q$ does not depend on the concentration. For two pulls

```math
D_2(L,R)=E(\mu(L^{\pm})-q)_+-E(\mu(R^{\pm})-p)_+ .
```

More data on $R$ moves the two values of $`\mu(R^{\pm})`$ towards $q$, so the second term falls and $D_2$ rises. In the same way $D_2(R^+,L)$ falls.

For three pulls there are two closed forms. If $D_2(R^-,L)\le 0$, the last term of the exchange formula vanishes and

```math
D_3(L,R)=E\,D_2(L^{\pm},R)_+-q\,D_2(R^+,L)_+ .
```

Both terms move in favour of $L$ when $R$ gets more data. In general $D_3$ is at most the right side.

Now suppose $D_2(R^-,L)\ge 0$ and $D_3(L,R)>0$. Then $p\le q$ and $`\mu(L^-)\le\mu(R^-)`$. The first inequality is a direct calculation (`mean_order`). If the second one failed, $L$ would have the smaller mean and the larger concentration. Then $D_3(L,R)\le 0$ by `three_order`, a contradiction. That step is the case of three pulls in Conjecture B, and it follows from the two-pull facts above. With these inequalities all positive parts can be resolved, which gives (`form`)

```math
D_3(L,R)=p\,E(\mu(L^{+\pm})-q)_++p\,(\mu(L^+)-q)-E(\mu(R^{\pm\pm})-p)_+ .
```

Here $`\mu(R^{\pm\pm})`$ is the mean after two observations of $R$. More data makes it less spread out, so its expected excess over $p$ falls (`Finer.both`) and $D_3$ rises.

It remains to join the two cases. While the concentration grows at fixed mean, $D_2(R^-,L)$ changes continuously. If it starts negative and ends positive, it is zero somewhere in between. Use the first form up to that point and the second one after it. This proves (1) for $n=3$.

## Four or more pulls

For each $n\ge 4$ here is an explicit pair of priors. Put $m=n-3$ and

```math
\begin{aligned}
R&=\mathrm{Beta}(c,d), & d&=\tfrac{3m+4}{2}, & c&=m\left(d+\tfrac{15}{16}\right),\\
L&=\mathrm{Beta}(a,b), & b&=\frac{m}{32\,(n-1)(c+d)}, & a&=\frac{cb}{(n-1)(d+1)} .
\end{aligned}
```

$L$ is a machine about which almost nothing is known. Let $y$ be the mean of $R$ and let $R_t=\mathrm{Beta}(tc,td)$ for $t\ge 1$.

1. **After a first pull of $R_t$ it is optimal to stay with it.** The total is therefore exactly $ny$ for every $t$. The shape of $L$ is chosen so that the usual bound by perfect information is just sufficient after a failure ([Dominance.lean](BerryC/Dominance.lean)).
2. **Pulling $L$ first is strictly better.** Let $K$ be the value of starting with $L$ when the other machine has a *known* rate $y$. Then $K>ny$, and starting with $L$ against any $R_t$ is worth at least $K$ ([KnownArm.lean](BerryC/KnownArm.lean), [Family.lean](BerryC/Family.lean)).
3. **Uncertainty about $R$ is worth something.** With positive probability $L$ yields $m$ successes and then a failure. Two pulls are left, and $R$ is now the better choice. If $R$ fails, its mean drops below that of $L$, and one switches back. With a known rate $y$ this switch would never pay. So starting with $L$ against $R$ is worth strictly more than $K$ ([StrictGain.lean](BerryC/StrictGain.lean), [FamilyChecks.lean](BerryC/FamilyChecks.lean)).
4. **With a lot of data $R_t$ behaves like a known machine.** The value of starting with $L$ against $R_t$ tends to $K$ as $t$ grows ([LargeData.lean](BerryC/LargeData.lean)).

By 3 and 4 there is a $t>1$ for which starting with $L$ is worth less than at $t=1$ but still at least $K>ny$. By 1 the other side of the comparison is unchanged. Hence

```math
0<D_n(L,R_t)<D_n(L,R).
```

The mean is the same, there is more data, Berry's extra condition holds and the advantage of $R$ has gone up. This refutes the repaired conjecture at $n$ ([FourOrMore.lean](BerryC/FourOrMore.lean)).

The numbers $16c$ and $16d$ are integers. For $t=1+16k$ the added data are therefore whole numbers of successes and failures. For large $k$ one extra failure changes the values so little that the inequalities survive ([IntegerData.lean](BerryC/IntegerData.lean)).

## Certificates for the small examples

For fixed rational priors the Bellman recursion can be written with integers over one common denominator ([Weighted.lean](BerryC/Weighted.lean)). The Lean kernel evaluates it for the examples with 4, 13 and 16 pulls ([Certificates.lean](BerryC/Certificates.lean)).

## What the formal statement says

[Choices.lean](BerryC/Choices.lean) defines the pair of values with a forced first pull, and [Statement.lean](BerryC/Statement.lean) defines `delta` and `RevisedC`. The shapes are arbitrary positive real numbers, and so are the added data, as in Berry's paper (pp. 873 to 875). The number $n$ includes the first pull. Berry allows arbitrary priors. The statement here is restricted to beta priors, so the direction $n\le 3$ is proved only for them. The counterexamples for $n\ge 4$ apply to the general conjecture as well.
