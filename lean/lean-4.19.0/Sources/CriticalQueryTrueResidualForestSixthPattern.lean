module

public import CriticalQueryTrueResidualForestSixthMass
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset

def sixPatternVertices (f : Fin 6→Fin 6) : Finset (Fin 6) := univ.image f

def sixPatternEdges (f : Fin 6→Fin 6) : Finset (Fin 6 × Fin 6) :=
  univ.image (fun i=>(min (f i) (f (i+1)),max (f i) (f (i+1))))

def sixPatternLoopFree (f : Fin 6→Fin 6) : Bool :=
  (List.finRange 6).all (fun i=>decide (f i≠f (i+1)))

def sixPatternGood (f : Fin 6→Fin 6) : Bool :=
  !sixPatternLoopFree f || decide (6≤(sixPatternVertices f).card) ||
    decide (2*(sixPatternVertices f).card≤(sixPatternEdges f).card+5)

def sixPatternCandidates (s : List (Fin 6)) (i : Fin 6) : List (Fin 6) :=
  (i::s).eraseDups

def sixPatternTest : Bool :=
  (sixPatternCandidates [0] 1).all fun a =>
  (sixPatternCandidates [0,a] 2).all fun b =>
  (sixPatternCandidates [0,a,b] 3).all fun c =>
  (sixPatternCandidates [0,a,b,c] 4).all fun d =>
  (sixPatternCandidates [0,a,b,c,d] 5).all fun e =>
    sixPatternGood ![0,a,b,c,d,e]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem sixPatternTest_true : sixPatternTest = true := by decide

end JSP960.CriticalQuery.FixedSample
