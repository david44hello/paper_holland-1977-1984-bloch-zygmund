# Reading the Holland proofs

The three public theorems are `Holland.Paper.theorem_1_1`, `theorem_1_2` and `theorem_1_3`. Their statements use the period-one circle with Haar probability measure. Angular increments in the primitive are measured in radians. The positive coefficient with index `j` in a series is the Fourier or Taylor coefficient at frequency `j+1`. [Public proofs](Holland/Paper/Statements.lean) · [Theorem statements](Holland/Paper/Claims.lean) · [Definitions](Holland/Defs/Basic.lean)

The tables identify the Lean declarations, their scope, and printed pages in the two v1.00 editions dated November 29, 2026. For a proof spanning several pages, the locator identifies its statement, display or relevant argument. [Numbered results](CLAIM_MAP.tsv) · [Proof steps and comparisons with the paper](PROOF_STEPS.tsv)

The page references use the following PDF files. Each DOI identifies the corresponding edition across versions.

| v1.00 edition | Pages | PDF MD5 | PDF SHA-256 |
| --- | ---: | --- | --- |
| [Focused](https://doi.org/10.5281/zenodo.24642949) | 19 | `74e93e70837935ada1004aed0ca8027e` | `0104dde0c4488f1d102080f9f25dc45e211c50ed0d3d2484c97c4aab620e1d63` |
| [Expanded](https://doi.org/10.5281/zenodo.24642945) | 78 | `704f500fb2e2174d42d3a960a9d46c67` | `be8ff8f9bec7d1276353e744c096a46f3d48bbbf5123cfc340786cbe843d159b` |

## Theorem 1.1. One measure with all the required properties

One even, atomless probability measure is singular with respect to Haar measure and has nonnegative real Fourier coefficients at every integer. Its positive dyadic coefficient sums are bounded by one and tend to zero. Its primitive satisfies the little Zygmund condition, and its Herglotz transform has positive real part and belongs to little Bloch space. The transform lies outside Hardy space H². The squares of the positive Fourier coefficients have divergent sum, while their absolute q-powers are summable for every real q greater than two. All three clauses concern the same measure. [Construction](Holland/Counterexample/Complete.lean)

The original witness has full support. Corollary 3.1 also constructs a measure supported on any prescribed closed arc of angular radius between zero and π, with strictly positive Fourier coefficients at every integer. One proof uses a squared tent. The proof with the paper’s truncated-exponential autocorrelation gives exact closed-arc support, the normalized Fourier convolution formula and the estimates for near and far shifts. Proposition 3.2 constructs an H² function with nonnegative Taylor coefficients. The normalized squared modulus of its L² boundary trace is a probability density in L¹ with infinite second moment. The formal construction modulates the summands to control cross terms while preserving each summand’s squared modulus. [Full support](Holland/Counterexample/FullSupport.lean) · [Squared tent](Holland/Counterexample/Localization.lean) · [Exponential localization](Holland/Supplement/ExponentialTail.lean) · [Single-square example](Holland/Counterexample/ACWitness.lean)

Lemma 2.1(a) applies to finite real signed measures with nonnegative Fourier coefficients. It characterizes Zygmund regularity by bounded dyadic sums and little Zygmund regularity by vanishing dyadic sums. Part (b) gives the corresponding Bloch criteria for the Herglotz transform of a probability measure. One signed-measure proof uses a modulated Fejér kernel. The Poisson proof starts with the signed primitive, bounds its angular curvature, applies the Schwarz formula and samples the radial potential. The little-Zygmund case uses a limit uniform in angle. For a probability measure whose dyadic block sums have a common finite upper bound, equation (3) bounds the derivative at every radius below one. Under that same bound, if the Fourier coefficients are nonnegative, the derivative modulus on each circle attains its maximum at the positive real radius. [Signed-measure criteria](Holland/Counterexample/SignedZygmund.lean) · [Poisson and Schwarz estimates](Holland/Supplement/AngularNecessity.lean) · [Little-Zygmund limit](Holland/Supplement/PoissonLittle.lean) · [Herglotz criteria](Holland/Counterexample/BlochConverse.lean) · [Dyadic derivative bound](Holland/Estimates/BlochDyadicSeries.lean)

## Theorem 1.2. Coefficients of a positive-real Bloch function

Let F be a Bloch function on the open unit disk with strictly positive real part, let M be its Bloch seminorm and let u be the real part of F at zero. Its Taylor coefficients may be complex. The sum of the fourth powers of their absolute values over positive frequencies is at most 48 M²u². All q-powers are summable for q greater than three, with the explicit constant in part (ii). At q equal to three, part (iii) bounds a logarithmically weighted series for every positive ε. The bound includes M equal to zero and permits an arbitrary imaginary constant in F. [Quartic and general-power estimates](Holland/Estimates/BlochPowers.lean) · [Cubic normalization](Holland/Estimates/CubicNormalization.lean)

The proof applies Green’s identity to the positive harmonic real part and bounds the actual Fourier coefficients on each circle. At the cubic endpoint, the formal proof estimates the measure of logarithmic sublevel sets to bound the weighted Green integral. It then integrates the circle estimate and restores the original scale at zero. [Green identities](Holland/Counterexample/GreenApplications.lean) · [Circle estimate](Holland/Estimates/RadialCircle.lean) · [Weighted Green bound](Holland/Counterexample/EndpointWeighted.lean)

## Theorem 1.3. The square-summability threshold

For a positive probability measure, part (i) bounds the number of Fourier coefficients above a positive threshold on any collection of dyadic blocks whose neighboring block sums are controlled. The coefficient is 56, and the bound is strict for finite block collections. Grouping by greatest occupied block gives the local weak estimate. Expanding the same test product by degree gives estimates (19) and (20) for the paper’s threshold sets and phases. Parts (ii) and (iii) give the power and log-weighted summability estimates and the double-logarithmic growth bound for partial square sums. Vanishing block sums give the corresponding little-o conclusion. [Local estimate](Holland/Estimates/LocalWeak.lean) · [Homogeneous estimates](Holland/Estimates/Homogeneous.lean) · [Summability](Holland/Estimates/LogLayer.lean) · [Partial sums](Holland/Estimates/PartialGrowth.lean)

Part (iv) fixes a bounded, nonnegative, decreasing envelope b and considers all probability measures with nonnegative Fourier coefficients and dyadic block sums bounded by b. All such measures have square-summable Fourier coefficients exactly when the series with terms b(k)/(k+1) converges. For a divergent envelope the proof constructs a singular probability measure that meets that same envelope on every block. Proposition 5.4(b) gives a non-strict inequality for extended nonnegative sums and a strict bound when the right-hand side is finite. [Convergence](Holland/Estimates/EnvelopeUpper.lean) · [Divergent-envelope witness](Holland/Counterexample/EnvelopeWitness.lean) · [Decreasing rearrangement](Holland/Estimates/Rank.lean)

## Verification

The public command verifies the source manifest and builds all 119 Lean modules using the pinned toolchain. It applies the three headline proofs to independently written propositions and compares the fresh axiom dependencies of 130 declarations with the published table. These declarations comprise 44 comparator targets and 86 theorems from the signed-measure, Poisson, localization and homogeneous estimates. Each theorem’s mathematical hypotheses appear in its Lean type. [Verification command](README.md#how-to-verify) · [Declaration audit](AUDIT.md) · [Proof-step theorem names](scripts/proof-step-theorems.txt)

The main comparator selection covers 31 theorems and three definitions. A second selection checks both public names for the single witness in Theorem 1.1. A third checks three theorems and five definitions for the absolutely continuous example in Proposition 3.2. The command below runs each selection in standard and paranoid modes.

To repeat the statement comparisons, install the pinned Lean toolchain with elan, Git, Bash and Bubblewrap on Linux. From the repository root run

```sh
bash comparator/check.sh
```

The command uses a temporary Lake project to run the three selections in standard and paranoid modes. Pass an installed nanoda executable as the optional argument to run it as an external kernel in each comparison. This option uses Python 3 and prints the executable’s SHA-256. The independently tested nanoda 0.4.32 executable had SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`. The selection files give the exact theorem and definition names. [Main selection](../comparator/main-comparison.json) · [Theorem 1.1](../comparator/counterexample-comparison.json) · [Proposition 3.2](../comparator/single-square.json)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
