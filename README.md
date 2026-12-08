# Exact algorithms and the cost of reusable summaries

Working drafts · 7 December 2026

**These papers have never been reviewed.**

| Paper | Read | Check |
| --- | --- | --- |
| Counting CNF models at growing clause width | [PDF](growing-width-sat/main.pdf) | [Lean and example](growing-width-sat/README.md) |
| Private edges and the solution-size exponent for bounded-rank Hitting Set | [PDF](hitting-set/main.pdf) | [Lean and example](hitting-set/README.md) |
| The width of exact observation selection | [PDF](observation-width/main.pdf) | [Lean and examples](observation-width/README.md) |

## Contributions

- **CNF model counting.** The draft combines signed sparsification with
  interpolation to count satisfying assignments exactly in subexponential
  time for a range of clause widths that grows with the number of variables.
- **Bounded-rank Hitting Set.** Each element of a minimal hitting set
  has an edge that no other selected element hits. The draft uses these
  private edges to encode each search trial in $O_d(k)$ bits for fixed
  rank $d$ and budget $k$. This saves a factor of $\log\log k$ in the
  running-time exponent.
- **Observation selection.** The draft tracks pairs of possible states
  that the selected readings cannot distinguish. It gives matching upper
  and lower bounds on the number of distinct summaries needed when
  decisions about which readings to buy follow a fixed order.

The first two algorithms are deterministic and use polynomial space.
Lean verifies selected steps. The full proofs are in the papers.

## How large must a reusable observation summary be?

The third paper asks which subsets of binary readings determine an answer
on **every possible world**. Suppose a layered machine with at most $r$
states per cut describes the possible worlds. Read the purchase decisions
in the same order as the readings. After any prefix of decisions, count
how many different Boolean functions of the remaining purchases can arise.

For $M=\binom{r}{2}$ and $r\ge2$, the worst count is **exactly $2^M$**
with a single final target bit. With interleaved target bits it is
**exactly $3^M+1$** when the input can be nondeterministic. Partial
deterministic machines attain the first bound and reach at least
$2\cdot3^{M-1}+1$ in the second setting. For even $r\ge6$ they
provably fall short of $3^M+1$. Examples with only quadratically
many worlds still attain both leading exponents.
This bounds the size of an ordered representation. It gives no similar
time lower bound for finding a single cheapest set of readings.

## What changes after the ETH refutation?

**Clause width can grow.** The October [OpenAI](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026)
and [Claude](https://github.com/anthropics/formal-math/tree/main/eth)
results already give a better fixed-width exponent than the first paper.
The first paper extends the range in which an exact model count takes
$2^{o(n)}$ time up to a fixed polynomial in explicit input length.
For $n$ variables it permits width

$$
k=o\left(\frac{\log n}{(\log\log n)(\log\log\log n)}\right).
$$

For example, $\lfloor(\log n)^{3/4}\rfloor$ qualifies. This covers the
SAT decision question in [Koana, Kumabe and Nederlof, p. 2](https://arxiv.org/pdf/2612.05927v2#page=2).
Unrestricted clause width remains outside the result.

**The parameter can be the solution budget.** In the second paper $d$
bounds the size of each input set and stays fixed. Now $k$ denotes the
budget. The proposed search algorithm finds a hitting set or proves
infeasibility in

$$
2^{O_d(k\log\log k/\sqrt{\log k})}\,|I|^{O(1)}
$$

bit operations. This removes one factor of $\log\log k$ from the
exponent in the comparison in [Kundu et al., §13](https://arxiv.org/pdf/2612.03668v1#page=80).
It uses their sparsification result and OpenAI's sparse polynomial
counting lemma. It also permits nonnegative integer costs when $k$
bounds total cost. Counting distinct hitting sets is a separate problem.

## Reading and checking

Open the PDFs linked above.
The formal proofs use [Lean 4.19.0](https://lean-lang.org/install/) and its standard library.
The small examples use Python 3.10 or later with assertions enabled.
Run any of these independently from the repository root.

```sh
make lean
make examples
```

`make check` runs both. No Mathlib or third-party Python packages are needed. The [SAT notes](growing-width-sat/README.md), [Hitting Set notes](hitting-set/README.md) and
[observation notes](observation-width/README.md) give the commands and
identify what each check establishes.

## What can we solve once?

To solve a group once and reuse it as a single node, what information
must the node retain? The answer depends on the problem.

- **SAT.** Fix the shared variables and the interpolation data. One
  child sum then serves every assignment inside the other child. The
  space bound allows recomputation in later calls.
  [Lean checks when one component can replace another](growing-width-sat/lean/Cuts.lean).
- **Hitting Set.** Solve the local coverage problem once for an interval
  large enough to contain any of the smaller ones. Reuse its matrices
  and slot choices by relabeling. Each interval can still choose
  independently from the lists. Edges and the budget couple the final
  choices. [Lean checks why restriction preserves coverage](hitting-set/lean/Reuse.lean).
  The [experiment](hitting-set/README.md) shows a cost of using a single
  list. More combinations can reach the global solver.
- **Observation selection.** At each cut retain which pairs of states
  can still produce identical purchased readings and whether any
  such pair already differs on a target. This table determines which
  remaining purchases will suffice.
