import Unindexed
import ExplicitRatio

/- One proof must give both formulations of the fixed-length question. -/
theorem Review.certified : Review.question ∧ Review.unindexedQuestion :=
  ⟨Dasef.FlagLimit.explicit_ratio, Review.unindexed_iff.mpr Dasef.FlagLimit.explicit_ratio⟩

#print axioms Review.certified
