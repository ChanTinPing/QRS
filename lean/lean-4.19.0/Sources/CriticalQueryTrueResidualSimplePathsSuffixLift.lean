module

public import CriticalQueryTrueResidualSimplePathsMarkedSuffix
public import TerminalDegreeLateBoundaryTrim
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation
open scoped Classical
noncomputable section

theorem p3_stage_dropped_birth (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) (d x : ℕ) (hx : x∈ts.map Prod.fst) :
    d+1≤p3PhysicalStage U ts x ↔ x∈(ts.drop d).map Prod.fst := by
  let zs := ts.map Prod.fst
  obtain ⟨hN,hDis⟩:=degree_fresh_labels U zs (degree_dag_fresh U ts h)
  have hu : x∉U := hDis _ hx
  rw [List.map_drop]
  simp only [p3PhysicalStage,hu,ite_false,Nat.add_le_add_iff_right]
  change d≤zs.idxOf x ↔ x∈zs.drop d
  constructor
  · intro hd
    have hi : zs.idxOf x<zs.length := List.idxOf_lt_length_iff.mpr hx
    have hL : zs.idxOf x-d<(zs.drop d).length := by simp; omega
    have hB : (zs.drop d)[zs.idxOf x-d]=x := by
      rw [List.getElem_drop]
      have hh : d+(zs.idxOf x-d)=zs.idxOf x := by omega
      simpa only [hh] using (List.getElem_idxOf hi)
    exact hB ▸ List.getElem_mem hL
  · intro hh
    obtain ⟨j,hj,hB⟩:=List.getElem_of_mem hh
    have hI : d+j<zs.length := by simp at hj; omega
    have he : zs[d+j]=x := by simpa only [List.getElem_drop] using hB
    rw [←he,List.Nodup.idxOf_getElem hN (d+j) hI]
    omega

theorem p3_stage_suffix_lift (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) (d : ℕ) {x y : ℕ}
    (hr : ReflTransGen (fun a b=>p3PhysicalParent ts a b ∧
      d+1≤p3PhysicalStage U ts a ∧ d+1≤p3PhysicalStage U ts b) x y) :
    ReflTransGen (degreeTripleParent (ts.drop d)) x y := by
  have ht : ((ts.take d++ts.drop d).map Prod.fst).Nodup := by
    rw [List.take_append_drop]
    exact (degree_fresh_labels U _ (degree_dag_fresh U ts h)).1
  induction hr with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨hs,ha,_⟩:=he
    obtain ⟨w,hw,hB,hP⟩:=hs
    have hIn := List.mem_map.mpr ⟨w,hw,hB⟩
    have hR := (p3_stage_dropped_birth U ts h d _ hIn).mp ha
    apply ih.tail
    apply degree_triple_parent_restrict (ts.take d) (ts.drop d) ht _ _ hR
    rw [List.take_append_drop]
    exact ⟨w,hw,hB,hP⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

