module

public import SATEnergyActualSceneConsistency
public import SATEnergyWarnings
@[expose] public section

/-!
# The hard assignment and the actual rooted residual clause

Each physical name has exactly one hard mark in its parent-literal
frame. An actual incoming warning cannot clash with that mark. If the
test clause is not already hard-satisfied, at least two of its true
positions are soft.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def sceneHardMark (x : RootClauseScene) (v : PhysicalRootVariable) : Option Bool :=
  if warningRead (tripleMarkAt x.2 v.1) v.2 = true then some false
  else if sceneIncoming x v ∨ upwardHitFrom (tripleMarkAt x.2 v.1) v.2 false then some true
  else none

instance optionBitMeasurable : MeasurableSpace (Option Bool) := ⊤

instance optionBitDiscrete : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩

theorem sceneHardMark_measurable (v : PhysicalRootVariable) :
    Measurable (fun x => sceneHardMark x v) := by
  have hm := (tripleMarkAt_measurable v.1).comp (measurable_snd : Measurable (Prod.snd : RootClauseScene → _))
  refine Measurable.ite ((((warningRead_measurable v.2).comp hm).eq measurable_const).setOf)
    measurable_const ?_
  exact Measurable.ite (((sceneIncoming_measurable v).or
    ((completeLocalSafe_measurable v.2 false).comp hm).not).setOf) measurable_const measurable_const

theorem sceneMarkIncoming (x : RootClauseScene) (h : sceneMatches x) (v : PhysicalRootVariable)
    (hv : rootVariableExists x.1 v) (hr : sceneIncoming x v) :
    sceneHardMark x v = some true := by
  have hnot : warningRead (tripleMarkAt x.2 v.1) v.2 ≠ true :=
    fun hw => actualSceneIncoming_compatible x h v hv ⟨hw,hr⟩
  simp [sceneHardMark,hnot,hr]

theorem scene_falseMark_iff (x : RootClauseScene) (v : PhysicalRootVariable) :
    sceneHardMark x v = some false ↔ warningRead (tripleMarkAt x.2 v.1) v.2 = true := by
  unfold sceneHardMark
  split_ifs <;> simp_all

def physicalTestFormula : Formula 3 1 := fun _ j => (j,true)

def sceneRootHardCover (x : RootClauseScene) : HardCover physicalTestFormula where
  mark i := sceneHardMark x (i,[])
  hit _ i := decide (rootReceives x.2 i)
  warn _ i := warningRead (tripleMarkAt x.2 i) []

theorem sceneRootHardCover_good (x : RootClauseScene) (h : sceneMatches x) :
    (sceneRootHardCover x).Good 0 := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    change decide (rootReceives x.2 j) = true at hj
    exact sceneMarkIncoming x h (j,[]) (nil_mem_boundedAddresses 0 (tripleBareAt x.1 j))
      (by simpa [sceneIncoming,receivedWarning] using of_decide_eq_true hj)
  · intro j hj
    change sceneHardMark x (j,[]) = some false at hj
    exact (scene_falseMark_iff x (j,[])).mp hj
  · intro j hj
    change decide (rootReceives x.2 j) = true
    exact decide_eq_true hj

def actualRootSoft (x : RootClauseScene) : Finset (Fin 3) := (sceneRootHardCover x).Soft 0

theorem actualRoot_two_soft :
    ∀ᵐ x ∂rootedClauseWarningLaw,
      (sceneRootHardCover x).NoHardTrue 0 → 2 ≤ (actualRootSoft x).card := by
  filter_upwards [actualRootedClause_matches] with x hx
  exact (sceneRootHardCover x).two_soft (sceneRootHardCover_good x hx)

#print axioms sceneHardMark_measurable
#print axioms sceneRootHardCover_good
#print axioms actualRoot_two_soft
end Response.SATModel.EnergyBridge