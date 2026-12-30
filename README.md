# Berry's repair of Conjecture C works for three pulls and fails from four on

You have two slot machines and $n$ pulls. Each machine pays 1 or 0 at its own unknown rate, and you may switch after every pull. Which one do you try first?

In 1972 Donald A. Berry published several conjectures about this game. [Conjecture C](https://doi.org/10.1214/aoms/1177692553) (p. 893) says how the appeal of a machine changes when you learn more about it: if its expected rate does not go up, neither does its advantage. While the paper was being printed, Charles Schoenfeldt found a counterexample with three pulls. Berry added a note on p. 897 saying that one extra condition "may be sufficient to make the conjecture correct."

For beta priors, the standard way to describe such unknown rates, this repository answers when the condition is sufficient. **It is sufficient for at most three pulls and for no larger number.** The proof is checked in Lean.

Berry's better known [Conjecture B](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) is a different statement. It stays open, and nothing here contradicts it.

## Results

Write $`\Delta_n(R,L)`$ for the advantage of pulling $R$ first instead of $L$, with $n$ pulls in total and perfect play afterwards. $R'$ is the machine $R$ after more data. The repaired conjecture says:

```math
E(R')\le E(R)\quad\text{and}\quad\Delta_n(R',L)\le 0\qquad\Longrightarrow\qquad \Delta_n(R',L)\le\Delta_n(R,L).
```

| Statement in [BerryC.lean](BerryC.lean) | Content |
|---|---|
| `amendment_iff` | For beta priors the repaired conjecture holds exactly when $n\le 3$. |
| `positive_part_iff` | The same threshold for a hypothesis called H1 in [Rishi Popawala's notes](https://github.com/Rishi0507/berry-bandit-conjecture-1972) on Conjecture B. |
| `integer_records` | For every $n\ge 4$ the failure already occurs with whole numbers of extra successes and failures, with an equal mean and also with a smaller one. |
| [`four_example`](BerryC/Examples.lean) | A counterexample with four pulls and small numbers. |
| [`common_equal`, `common_strict`](BerryC/Examples.lean) | With 16 pulls both machines can even start from the same prior. |
| [`not_lemmaS`](BerryC/LemmaS.lean) | Lemma S in the same notes, proposed there as a step towards Conjecture B, fails at 13 pulls. |

The smallest example. Let $L$ have the prior $`\mathrm{Beta}(1/10,\,4/15)`$ and let $R$ have mean $17/33$. When the weight of the data on $R$ grows from $17/2$ to $9$ at the same mean, the advantage of $R$ goes up from $`-6224/73616279`$ to $`-848/58118115`$. Both values are negative, so Berry's extra condition is met, and the advantage still rises.

## What was known

Schoenfeldt refuted the original wording in 1972. J. C. Gittins published counterexamples to a related conjecture of Chernoff in 1975, and he mentions that four pulls are needed when payoffs are 0 or 1. A failure of Berry's repaired version for some priors can be derived from that kind of example. We therefore do not claim to be the first to show that the repair fails. We found no earlier source for the exact threshold with beta priors, the explicit examples or a machine-checked proof. So far we have seen only excerpts of Gittins's paper. [SOURCES.md](SOURCES.md) has the details, and corrections are welcome.

## Check it yourself

The [examples](tests/examples.py) need nothing but Python 3. They compute with exact fractions and do not use the Lean code.

```sh
python3 -B tests/examples.py
```

For the proofs you need [elan](https://github.com/leanprover/elan), Git and Python 3.

```sh
lake exe cache get
lake build
python3 -B tests/audit.py
```

The audit replays every module in the Lean kernel and lists the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [public workflow](.github/workflows/check.yml) runs all of this. [PROOF.md](PROOF.md) explains the argument on two pages.

## Credit

[Jonathan Radeck](https://github.com/JonRad2001) started and paid for this project, chose the direction, had several AI systems check each other and set the rule that only machine-checked statements are published as proved. GPT-6.3 Astra agents in Codex found the examples and formalized the part with four or more pulls. Claude agents traced the question to Berry's paper, found the threshold and the earlier work by Gittins, and recomputed the examples. Claude Opus 5.6 formalized the part with up to three pulls and prepared this release. No human specialist has refereed it so far.

Licensed under [Apache 2.0](LICENSE).
