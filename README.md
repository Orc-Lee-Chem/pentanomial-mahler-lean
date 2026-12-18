# Extrema, root counts and ordering for reciprocal pentanomials

For $N\ge2$ let $F_{N,\chi}=z^{2N}-(-1)^\chi(z^{N+1}+z^N+z^{N-1})+1$. The formal entry points are as follows.

* [LTMinimum.explicit](lean/Minimum.lean) gives the minimum of the minus family at $N=6$ alone. [LTThree.order and LTThree.explicit](lean/FirstThree.lean) give the first three indices $6,5,12$ in order and the equivalence $M\le5/4$ exactly at those parameters.
* [Sector.distribution](lean/Distribution.lean) proves simplicity and all three root counts for both signs. The plus family has measure one at 2 and 3.
* [DiskBridge](lean/DiskBridge.lean) proves uniqueness and product bounds from explicit witnesses. [OrderLink](lean/OrderLink.lean) and [PhaseOrder](lean/PhaseOrder.lean) give conditional comparison results. Read the [extremum proof](proofs/Extrema.md) and [analytic companion](paper/two-families.pdf).

The [separate](Finite/top50.csv) and [combined](Finite/both50.csv) rankings use multiplicative measures. The only tie among the 638 checked entries is resolved by increasing parameter. The full rankings and sharp starts require external exact arithmetic and paper analysis. This is a result for the specified families. It does not imply a bound for all noncyclotomic integer polynomials.

## Verification

Start with [reproduction instructions](REPRODUCE.md), the [axiom audit](AUDIT.md) and the [SHA-256 manifest](SHA256SUMS.txt). The proof sources are supplied without third-party dependency trees. These are local results prepared for expert review. No peer review, platform certification or priority claim is implied.

## AI assistance and scope

AI tools assisted in preparing the proofs, Lean development, computations, and documentation. The Lean results and the paper/external-certificate arguments are separated in AUDIT.md and proofs/Extrema.md. The top-fifty lists, sharp starts and ordering ratios are not all formalized in Lean. This release has not undergone independent peer review or platform certification, does not settle the general Lehmer problem, and makes no priority claim.

## Shared analytic companion

`paper/two-families.pdf` and its LaTeX source are the same analytic companion included in the [A release](https://github.com/Orc-Lee-Chem/mahler-period-six). The shared paper is one result, not two; this repository supplies the C-specific Lean development, finite certificates and ordering boundary.
