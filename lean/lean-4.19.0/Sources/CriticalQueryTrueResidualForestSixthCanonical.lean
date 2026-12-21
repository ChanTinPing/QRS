module

public import CriticalQueryTrueResidualForestSixthPattern
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def sixCanon (f : Fin 6→X) (i : Fin 6) : Fin 6 := by
  classical
  exact (univ.filter (fun j=>f j=f i)).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem sixCanon_value (f : Fin 6→X) (i : Fin 6) : f (sixCanon f i)=f i := by
  classical
  let S := univ.filter (fun (j : Fin 6)=>f j=f i)
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact (mem_filter.mp (min'_mem S hS)).2

theorem sixCanon_le (f : Fin 6→X) (i : Fin 6) : sixCanon f i ≤ i := by
  classical
  exact min'_le (univ.filter (fun (j : Fin 6)=>f j=f i)) i (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem sixCanon_eq_iff (f : Fin 6→X) (i j : Fin 6) : sixCanon f i=sixCanon f j ↔ f i=f j := by
  classical
  constructor
  · intro h
    exact (sixCanon_value f i).symm.trans ((congrArg f h).trans (sixCanon_value f j))
  · intro h
    unfold sixCanon
    simp only [h]

theorem sixCanon_idem (f : Fin 6→X) (i : Fin 6) : sixCanon f (sixCanon f i)=sixCanon f i :=
  (sixCanon_eq_iff f _ _).mpr (sixCanon_value f i)

theorem sixCanon_zero (f : Fin 6→X) : sixCanon f 0=0 := by
  have h := sixCanon_le f 0
  omega

private theorem sixEraseDupsLoop_mem (a : Fin 6) (s t : List (Fin 6)) :
    a∈List.eraseDups.loop s t ↔ a∈s ∨ a∈t := by
  induction s generalizing t with
  | nil => simp [List.eraseDups.loop]
  | cons i s ih =>
    simp only [List.eraseDups.loop]
    split
    · rename_i h
      have hi := List.mem_of_elem_eq_true h
      rw [ih,List.mem_cons]
      constructor
      · tauto
      · rintro ((rfl|hS)|hT)
        · exact Or.inr hi
        · exact Or.inl hS
        · exact Or.inr hT
    · rw [ih,List.mem_cons,List.mem_cons]
      tauto

theorem sixCanon_in_candidates (f : Fin 6→X) (i : Fin 6) :
    sixCanon f i ∈ sixPatternCandidates
      (((List.finRange 6).filter (fun j=>decide (j < i))).map (sixCanon f)) i := by
  unfold sixPatternCandidates
  rw [List.eraseDups,sixEraseDupsLoop_mem]
  apply Or.inl
  by_cases he : sixCanon f i=i
  · exact List.mem_cons.mpr (Or.inl he)
  · apply List.mem_cons.mpr ∘ Or.inr
    apply List.mem_map.mpr
    refine ⟨sixCanon f i,?_,sixCanon_idem f i⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (lt_of_le_of_ne (sixCanon_le f i) he)⟩

theorem sixCanon_tested (f : Fin 6→X) : sixPatternGood (sixCanon f) = true := by
  have h1 : (List.finRange 6).filter (fun j=>decide (j < (1:Fin 6)))=[0] := by decide
  have h2 : (List.finRange 6).filter (fun j=>decide (j < (2:Fin 6)))=[0,1] := by decide
  have h3 : (List.finRange 6).filter (fun j=>decide (j < (3:Fin 6)))=[0,1,2] := by decide
  have h4 : (List.finRange 6).filter (fun j=>decide (j < (4:Fin 6)))=[0,1,2,3] := by decide
  have h5 : (List.finRange 6).filter (fun j=>decide (j < (5:Fin 6)))=[0,1,2,3,4] := by decide
  have ha := sixCanon_in_candidates f 1
  have hb := sixCanon_in_candidates f 2
  have hc := sixCanon_in_candidates f 3
  have hd := sixCanon_in_candidates f 4
  have he := sixCanon_in_candidates f 5
  simp only [h1,List.map_cons,List.map_nil,sixCanon_zero] at ha
  simp only [h2,List.map_cons,List.map_nil,sixCanon_zero] at hb
  simp only [h3,List.map_cons,List.map_nil,sixCanon_zero] at hc
  simp only [h4,List.map_cons,List.map_nil,sixCanon_zero] at hd
  simp only [h5,List.map_cons,List.map_nil,sixCanon_zero] at he
  have hh := sixPatternTest_true
  unfold sixPatternTest at hh
  have a := List.all_eq_true.mp hh _ ha
  have b := List.all_eq_true.mp a _ hb
  have c := List.all_eq_true.mp b _ hc
  have d := List.all_eq_true.mp c _ hd
  have e := List.all_eq_true.mp d _ he
  have hVec : (![0,sixCanon f 1,sixCanon f 2,sixCanon f 3,sixCanon f 4,sixCanon f 5] : Fin 6→Fin 6)
      =sixCanon f := by
    funext i
    fin_cases i <;> simp [sixCanon_zero]
  rwa [hVec] at e

theorem sixCanon_footprint_vertices [DecidableEq X] (f : Fin 6→X) :
    (sixPatternVertices (sixCanon f)).image f = univ.image f := by
  rw [sixPatternVertices,image_image]
  exact image_congr (fun i hi=>sixCanon_value f i)

theorem sixCanon_injective_used (f : Fin 6→X) :
    Set.InjOn f ↑(sixPatternVertices (sixCanon f)) := by
  intro a ha b hb he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [sixCanon_value f i,sixCanon_value f j] at he
  exact (sixCanon_eq_iff f i j).mpr he

theorem sixCanon_noninjective_rank (f : Fin 6→X)
    (hloop : ∀ i,f i≠f (i+1)) (hn : (sixPatternVertices (sixCanon f)).card<6) :
    2*(sixPatternVertices (sixCanon f)).card≤(sixPatternEdges (sixCanon f)).card+5 := by
  have he := sixCanon_tested f
  have hL : sixPatternLoopFree (sixCanon f)=true := by
    unfold sixPatternLoopFree
    exact List.all_eq_true.mpr (fun i hi=>decide_eq_true (fun he=>hloop i ((sixCanon_eq_iff f _ _).mp he)))
  simpa [sixPatternGood,hL,not_le.mpr hn] using he

end
end JSP960.CriticalQuery.FixedSample
