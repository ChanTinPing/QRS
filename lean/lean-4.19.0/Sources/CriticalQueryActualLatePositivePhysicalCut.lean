module

public import CriticalQueryActualLateExactSetRaw
public import CriticalQueryActualLateDelayedReportTV
public import CriticalQueryActualLateRetainedFreshRate
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem positive_atom_pushes_to_positive (P : FiniteLaw X) (f : X→Y) (x : X)
    (hx : 0<P.mass x) : 0<(mapLaw P f).mass (f x) := by
  classical
  change 0<∑ y,if f y=f x then P.mass y else 0
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun y=>if f y=f x then P.mass y else 0)
    (fun y _=>by by_cases hy : f y=f x <;> simp [hy,P.nonneg y]) (mem_univ x))
  rw [ite_eq_left (show f x=f x from rfl)]
  exact hx

#print axioms positive_atom_pushes_to_positive
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Conditioning at a positive latent cutoff of the actual-mark
coupling retains the ordinary physical invariant and the true
separation of restarts from late-generation adjacency. -/
theorem positive_raw_cut_has_literal_physical_history
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (m : ℕ) (h : List (IntegerAction W×(OrderedArrival W V×Option A)))
    (pre : Path (IntegerAction W) m)
    (g : List (IntegerAction W×OrderedArrival W V)→IntegerAction W→OrderedArrival W V→Option A)
    (raw : List (IntegerAction W×OrderedArrival W V)→IntegerAction W→FiniteLaw (Option A))
    (z : Path (OrderedArrival W V×Option A) m)
    (hLen : h.length+m≤Wh.K)
    (hInit : literalLatePhysicalInvariant G Wh T W d (h.map eraseCountMark))
    (hRoots : literalRootSafety G (orderedFineCursor G T W (h.map eraseCountMark)).state)
    (hCount : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))
      ((h.map eraseCountMark).map Prod.fst) m).mass pre)
    (hPos :
      let M := fun s=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W s))
      let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
      0<(fixedCountExplicitUpdates U m h pre).mass z) :
    let history := (finalHistory m h (zipCountLabels m pre z)).map eraseCountMark
    literalLatePhysicalInvariant G Wh T W d history ∧
      literalRootSafety G (orderedFineCursor G T W history).state := by
  classical
  let : DecidableEq (OrderedArrival W V) := Classical.decEq _
  let M := fun s=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W s))
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)
  let Q := fixedCountExplicitUpdates U m h pre
  let C := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let y := mapPath Prod.fst m z
  let w := zipCountLabels m pre y
  have hLabel : 0<(fixedCountExplicitUpdates M m (h.map eraseCountMark) pre).mass y := by
    have hs := positive_atom_pushes_to_positive Q (mapPath Prod.fst m) z hPos
    change 0<(mapLaw (fixedCountExplicitUpdates
      (fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw none)) m h pre)
      (mapPath Prod.fst m)).mass y at hs
    rw [fixed_count_causal_mark_labels M (fixedCountMaximalRawAttachment M g raw none) m h pre] at hs
    exact hs
  have hJoint : 0<(pathLaw (orderedLiftKernel G T W C) (h.map eraseCountMark) m).mass w := by
    change 0<(pathLaw (fun s=>join (C (s.map Prod.fst)) (M s)) (h.map eraseCountMark) m).mass w
    rw [explicit_count_update_joint_atoms]
    exact mul_pos hCount hLabel
  dsimp only
  rw [erase_final_frozen_marks]
  have hLength : (h.map eraseCountMark).length+m≤Wh.K := by simpa only [List.length_map] using hLen
  exact ⟨(actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 m _ w
    hInit hLength hJoint).2,
    actual_late_root_safety_on_support G Wh T W d p hp hp1 m _ w hInit hLength hRoots hJoint⟩

#print axioms positive_raw_cut_has_literal_physical_history
end
end JSP960.CriticalQuery.FixedSample

