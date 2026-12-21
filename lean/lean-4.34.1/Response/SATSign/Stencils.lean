module

public import Response.SATSign.IntInterpolation
public import Response.SATSign.OrbitData
public import Mathlib.Data.Rat.Floor
@[expose] public section

namespace Response.SATSign
open Finset Response.ER

def orderArray : Array ℕ := (orbitRows.map Prod.fst).toArray

def firstGreaterEq (h : ℕ) : ℕ := (orderArray.toList.takeWhile (· < h)).length

structure InterpolationCell where
  start : ℕ
  base : ℕ
  query : ℕ
  place : Fin 7
  deriving DecidableEq, Repr

def OrbitStencil := ℕ ⊕ InterpolationCell deriving DecidableEq, Repr

/-- The same zero-based neighboring orders as the independent integer replay. -/
def orbitStencil (h : ℕ) : OrbitStencil :=
  let j := firstGreaterEq h
  if orderArray[j]! = h then .inl j else
    let i := min (j-3) (orderArray.size-6)
    let b := firstGreaterEq (orderArray[i]!/4+1)-1
    .inr ⟨i,b,h,⟨j-i,by
      have hg : j-i ≤ 6 := by
        have hh : j ≤ orderArray.size := by
          unfold j firstGreaterEq
          simpa using (List.takeWhile_prefix (l := orderArray.toList) (fun k => decide (k<h))).length_le
        by_cases ht : j-3 ≤ orderArray.size-6
        · rw [show i = j-3 from min_eq_left ht]; omega
        · rw [show i = orderArray.size-6 from min_eq_right (by omega)]; omega
      omega⟩⟩

def InterpolationCell.nodes (e : InterpolationCell) (k : Fin 7) : ℤ :=
  if k=e.place then e.query else
    orderArray[e.start + (if k<e.place then k.val else k.val-1)]!

def InterpolationCell.smallest (e : InterpolationCell) : ℕ := orderArray[e.start]!

def InterpolationCell.smallMoment (e : InterpolationCell) : ℕ := orderArray[e.base]!

def InterpolationCell.weight (e : InterpolationCell) (k : Fin 7) : ℤ :=
  ⌊(2^448:ℚ) * intNodeWeight 6 e.nodes e.place k⌋

def InterpolationCell.remainder (e : InterpolationCell) : ℤ :=
  ⌈(2^448:ℚ) * intNodeRemainder 6 e.nodes e.place e.smallest e.smallMoment⌉

def stencilValid (h : ℕ) : Bool :=
  match orbitStencil h with
  | .inl i => decide (i < 72 ∧ orderArray[i]! = h)
  | .inr e =>
     decide (e.start+6 ≤ 72 ∧ e.base < 72 ∧ e.smallMoment < e.smallest ∧ e.nodes e.place = (h:ℤ)) &&
     (List.finRange 7).all (fun i => decide ((e.smallest:ℤ) ≤ e.nodes i) &&
       (List.finRange 7).all (fun j => decide (i<j → e.nodes i < e.nodes j)))

def stencilDigitsValid (h : ℕ) : Bool :=
  match orbitStencil h with
  | .inl _ => true
  | .inr e =>
    (List.finRange 7).all fun k =>
      if k=e.place then true else
        let is := (List.finRange 7).filter (fun i => i ≠ e.place && i ≠ k)
        let num := (is.map fun i => e.nodes e.place-e.nodes i).prod
        let den := (is.map fun i => e.nodes k-e.nodes i).prod
        decide (0 < |den| ∧ |num| < 4096 * |den|)

def stencilCheck (h : ℕ) : Bool := stencilValid h && stencilDigitsValid h

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk00 : (List.range' 1 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk01 : (List.range' 101 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk02 : (List.range' 201 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk03 : (List.range' 301 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk04 : (List.range' 401 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk05 : (List.range' 501 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk06 : (List.range' 601 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk07 : (List.range' 701 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk08 : (List.range' 801 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk09 : (List.range' 901 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk10 : (List.range' 1001 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk11 : (List.range' 1101 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk12 : (List.range' 1201 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk13 : (List.range' 1301 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk14 : (List.range' 1401 100).all stencilCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem stencil_chunk15 : (List.range' 1501 93).all stencilCheck = true := by
  decide +kernel

theorem orbitStencil_check : (List.range' 1 1593).all stencilCheck = true := by
  rw [show List.range' 1 1593 = List.range' 1 100 ++ List.range' 101 1493 from (List.range'_append_1 (s := 1) (m := 100) (n := 1493)).symm,
    List.all_append, stencil_chunk00, Bool.true_and]
  rw [show List.range' 101 1493 = List.range' 101 100 ++ List.range' 201 1393 from (List.range'_append_1 (s := 101) (m := 100) (n := 1393)).symm,
    List.all_append, stencil_chunk01, Bool.true_and]
  rw [show List.range' 201 1393 = List.range' 201 100 ++ List.range' 301 1293 from (List.range'_append_1 (s := 201) (m := 100) (n := 1293)).symm,
    List.all_append, stencil_chunk02, Bool.true_and]
  rw [show List.range' 301 1293 = List.range' 301 100 ++ List.range' 401 1193 from (List.range'_append_1 (s := 301) (m := 100) (n := 1193)).symm,
    List.all_append, stencil_chunk03, Bool.true_and]
  rw [show List.range' 401 1193 = List.range' 401 100 ++ List.range' 501 1093 from (List.range'_append_1 (s := 401) (m := 100) (n := 1093)).symm,
    List.all_append, stencil_chunk04, Bool.true_and]
  rw [show List.range' 501 1093 = List.range' 501 100 ++ List.range' 601 993 from (List.range'_append_1 (s := 501) (m := 100) (n := 993)).symm,
    List.all_append, stencil_chunk05, Bool.true_and]
  rw [show List.range' 601 993 = List.range' 601 100 ++ List.range' 701 893 from (List.range'_append_1 (s := 601) (m := 100) (n := 893)).symm,
    List.all_append, stencil_chunk06, Bool.true_and]
  rw [show List.range' 701 893 = List.range' 701 100 ++ List.range' 801 793 from (List.range'_append_1 (s := 701) (m := 100) (n := 793)).symm,
    List.all_append, stencil_chunk07, Bool.true_and]
  rw [show List.range' 801 793 = List.range' 801 100 ++ List.range' 901 693 from (List.range'_append_1 (s := 801) (m := 100) (n := 693)).symm,
    List.all_append, stencil_chunk08, Bool.true_and]
  rw [show List.range' 901 693 = List.range' 901 100 ++ List.range' 1001 593 from (List.range'_append_1 (s := 901) (m := 100) (n := 593)).symm,
    List.all_append, stencil_chunk09, Bool.true_and]
  rw [show List.range' 1001 593 = List.range' 1001 100 ++ List.range' 1101 493 from (List.range'_append_1 (s := 1001) (m := 100) (n := 493)).symm,
    List.all_append, stencil_chunk10, Bool.true_and]
  rw [show List.range' 1101 493 = List.range' 1101 100 ++ List.range' 1201 393 from (List.range'_append_1 (s := 1101) (m := 100) (n := 393)).symm,
    List.all_append, stencil_chunk11, Bool.true_and]
  rw [show List.range' 1201 393 = List.range' 1201 100 ++ List.range' 1301 293 from (List.range'_append_1 (s := 1201) (m := 100) (n := 293)).symm,
    List.all_append, stencil_chunk12, Bool.true_and]
  rw [show List.range' 1301 293 = List.range' 1301 100 ++ List.range' 1401 193 from (List.range'_append_1 (s := 1301) (m := 100) (n := 193)).symm,
    List.all_append, stencil_chunk13, Bool.true_and]
  rw [show List.range' 1401 193 = List.range' 1401 100 ++ List.range' 1501 93 from (List.range'_append_1 (s := 1401) (m := 100) (n := 93)).symm,
    List.all_append, stencil_chunk14, Bool.true_and]
  exact stencil_chunk15

end Response.SATSign
