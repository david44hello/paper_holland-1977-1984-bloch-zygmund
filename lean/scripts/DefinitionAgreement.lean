-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
import Holland.Counterexample.Localization
import Holland.Estimates.RadialMoment

namespace Holland.Verification
open MeasureTheory

example (d : ℝ) : Counterexample.Localization.arc d =
    ((↑) : ℝ → Torus) '' Set.Icc (-d) d := rfl

example (x q t : ℝ) : Estimates.radialDensity x q t =
    t^(q*(x-1)/2) * (1-t)^(q-2) * Real.log (1/t) := rfl

example (x q : ℝ) : Estimates.radialMoment x q =
    x^q/4 * ∫ t in (0 : ℝ)..1, Estimates.radialDensity x q t := rfl

end Holland.Verification
