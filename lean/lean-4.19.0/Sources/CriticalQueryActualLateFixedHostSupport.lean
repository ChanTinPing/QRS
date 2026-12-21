module

public import CriticalQueryActualLateLiteralRowGeometry
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fixed_count_support_has_all_literal_invariants
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (hn : n≤Wh.K) (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n)
    (hCount : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) []
      n).mass a)
    (hLabel : 0<(orderedFixedReferenceCounts G (initCanonical univ Wh.r hr) W n [] a).mass z) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let h := finalHistory n [] (zipCountLabels n a z)
    literalLatePhysicalInvariant G Wh T W d h ∧ literalRootSafety G (orderedFineCursor G T W h).state ∧
      literalLayerAlignment G T W d h := by
  let T := initCanonical (univ : Finset V) Wh.r hr
  let P := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let w := zipCountLabels n a z
  have hJoint : 0<(pathLaw (orderedLiftKernel G T W P) [] n).mass w := by
    change 0<(pathLaw (fun h=>join (P (h.map Prod.fst))
      (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)))) [] n).mass
        (zipCountLabels n a z)
    rw [explicit_count_update_joint_atoms]
    exact mul_pos hCount hLabel
  have hI := actual_literal_late_initial_invariant G Wh W d hr
  have hRoot := actual_late_root_safety_initial G Wh.r W hr
  have hAlign : literalLayerAlignment G T W d [] := rfl
  exact ⟨(actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 n [] w hI (by simpa using hn) hJoint).2,
    actual_late_root_safety_on_support G Wh T W d p hp hp1 n [] w hI (by simpa using hn) hRoot hJoint,
    literal_late_layer_alignment_on_support G Wh T W d p hp hp1 n [] w hI (by simpa using hn)
      True.intro hAlign hJoint⟩

#print axioms fixed_count_support_has_all_literal_invariants
end
end JSP960.CriticalQuery.FixedSample

