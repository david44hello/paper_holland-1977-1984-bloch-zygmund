-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import HeadlineSpec
import Holland.Paper.Claims

/-! Check definitional equality of the independently frozen statement forms.
These checks compare propositions. A separate proof and axiom audit is required
for every theorem used as a solution. -/

namespace Holland.Verification

example : Paper.Counterexample = witnessStatement := rfl
example : Paper.LocalWeak = countStatement := rfl
example : Paper.GlobalSums = summabilityStatement := rfl
example : Paper.PartialGrowth = growthStatement := rfl
example : Paper.EnvelopeCriterion = envelopeStatement := rfl
example : Paper.CriticalExponent =
    (countStatement ∧ summabilityStatement ∧ growthStatement ∧ envelopeStatement) := rfl
example : Paper.BlochCoefficientBounds = blochStatement := rfl

end Holland.Verification
