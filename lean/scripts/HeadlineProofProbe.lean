-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
import HeadlineSpec
import Holland

namespace Holland.Verification

theorem checkedWitness : witnessStatement := Paper.theorem_1_1
theorem checkedCoefficientBounds : blochStatement := Paper.theorem_1_2
theorem checkedThreshold :
    countStatement ∧ summabilityStatement ∧ growthStatement ∧ envelopeStatement :=
  Paper.theorem_1_3

#print witnessStatement
#print blochStatement
#print countStatement
#print summabilityStatement
#print growthStatement
#print envelopeStatement
#print axioms checkedWitness
#print axioms checkedCoefficientBounds
#print axioms checkedThreshold

end Holland.Verification
