# Sources and earlier work

## The conjecture

* D. A. Berry, [A Bernoulli two-armed bandit](https://doi.org/10.1214/aoms/1177692553), Annals of Mathematical Statistics 43 (1972), 871–897. Conjecture C is on p. 893. The note added in proof on p. 897 reports the counterexample by Charles Schoenfeldt for $n=3$ and proposes the additional condition. Read in the original.
* D. A. Berry, [Technical Report 151](https://hdl.handle.net/11299/199138), University of Minnesota (1971). Conjecture 3 on p. 63 is the same statement. Read in the original.

## Closest earlier work

* J. C. Gittins, [The two-armed bandit problem: variations on a conjecture by H. Chernoff](https://www.jstor.org/stable/25049982), Sankhyā A 37 (1975), 287–291. Berry's paper quotes a conjecture of Chernoff (p. 893): if a machine with a known rate is the better first pull, then so is an unknown machine with the same mean. Gittins refutes the discrete version. The excerpts we could read say that for payoffs 0 or 1 the number of pulls must be at least four. In such an example the sign of the advantage changes while data are added at a fixed mean. By continuity Berry's repaired condition fails there too. **So the answer that the condition is not sufficient in general is implicit in this paper.** We have not seen the full text and do not know which priors it uses.
* D. A. Berry and B. Fristedt, Bandit Problems (1985). The annotated bibliography, which is freely available, confirms the content of Gittins's paper (p. 227) and says that Conjecture B was open (p. 236). It does not mention Schoenfeldt or the note on p. 897. We had no access to Chapter 7.
* H. Chernoff, [Optimal stochastic control](https://www.jstor.org/stable/25041355), Sankhyā A 30 (1968), 221–252. Known to us only through the sources above.
* Y. Yu, [Structural properties of Bayesian bandits with exponential family distributions](https://arxiv.org/abs/1103.3089) (2011). Proves related monotonicity results, among them that the *value* falls when one machine becomes better known. The advantage studied here behaves differently.

## Recent notes on Conjecture B

* Rishi Popawala, [berry-bandit-conjecture-1972](https://github.com/Rishi0507/berry-bandit-conjecture-1972/tree/787933ceaec99e654b41e8f249cf93c6b4f5fb3b), commit `787933c` of 27 December 2026. These notes pointed us to the note on p. 897. They state [Lemma S](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md#L91-L102) and [H1](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md#L117-L125) as unproved steps. Our results show that both are false in general and that H1 holds up to three pulls. The results proved in those notes are not affected. According to their author they include Conjecture B for up to ten pulls.
* [Left to Solve, Berry's conjecture](https://lefttosolve.com/p/finance-berry-two-armed-bandit). Conjecture B is listed there with several partial results by different contributors.

## Searches

On 29 and 30 December 2026 we searched arXiv, zbMATH, the public repositories on Conjecture B, the titles and abstracts of 122 papers that cite Berry's article, and the web. We found no statement of the threshold for beta priors and no explicit counterexample to the repaired version. This does not prove that none exists.
