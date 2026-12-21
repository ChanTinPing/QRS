module

public import BookJointSurvivalOriginalDeletionMaximum
public import RemovalTerminalLawEarlyTrackingBFLRoleMaximum
@[expose] public section

namespace JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology

/-- Start with the complete graph. At each step choose uniformly among
currently present triangles and delete all its edges; stop when the list
is empty. The largest terminal common-neighbor count, divided by
`log n / log (log n)`, converges in probability to `2`. -/
theorem uniformDeletion_max_common_neighbours :
    ∀ ε > (0:ℝ), Tendsto (uniformDeletionMaxErrorProbability ε) atTop (𝓝 0) := by
  intro ε hε
  exact (JSP960.RemovalTerminalLaw.physical_normalized_maximum_codegree ε hε).congr
    (fun n => (uniformDeletionMaxErrorProbability_eq_rank ε n).symm)

end JSP960.BookJointSurvival.Timeline
