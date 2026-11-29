# Lean proofs of Holland’s two problems

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_holland-1977-1984-bloch-zygmund).

Theorem 1.1 constructs a singular probability measure with nonnegative Fourier coefficients whose squares have divergent sum. Theorem 1.2 gives coefficient bounds for Bloch functions with positive real part. Theorem 1.3 characterizes when a decreasing bound on the dyadic block sums forces square summability. The three proofs use Lean’s standard axioms of propositional extensionality, classical choice and quotient soundness.

The library also proves the Poisson argument for signed measures, Corollary 3.1 using the printed truncated-exponential window, and the homogeneous estimates (19) and (20). [Reading guide](WHAT_TO_READ.md)

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Holland proofs, statement agreement and 130 axiom checks (44 comparator targets and 86 proof-step theorems).
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
