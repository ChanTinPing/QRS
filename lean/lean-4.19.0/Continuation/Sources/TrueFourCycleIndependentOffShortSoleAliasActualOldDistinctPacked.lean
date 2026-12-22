module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldTwoStarts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The genuine different-exit list has no repeat before paint:
both initial endpoints are distinct and neither is a post-σ
top, while the top lists are disjoint. Erasing the right terminal
therefore deletes exactly one of the two true terminal aliases. -/
theorem off_short_old_actual_distinct_positive_right_nodup
    (U : Finset ℕ) (C : DegreeGateCoverChart) (s t e f : Edge)
    (W V : List (Offer×Edge))
    (hw : OffShortAtlasArm C s W e) (hv : OffShortAtlasArm C t V f)
    (x b c : ℕ) (R : List ℕ)
    (hTop : s.2=t.2) (hs : s.1≤s.2) (ht : t.1≤t.2)
    (hInit : offShortFormalOther x s≠offShortFormalOther x t)
    (hR : V.map (fun z=>z.1.c)=R++[c])
    (hDis : Disjoint (W.map (fun z=>z.1.c)).toFinset (V.map (fun z=>z.1.c)).toFinset)
    (hb : b∈U) (hc : c∈U) (hbc : b≠c) (hMeet : C.φ b=C.φ c)
    (hDefect : U.card-(U.image C.φ).card=1)
    (hU : ∀ i∈((offShortFormalOther x s::W.map (fun z=>z.1.c))++R.reverse)++
      [offShortFormalOther x t],i∈U) :
    (offShortAliasJoinedRim
      ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
      ((offShortFormalOther x t::V.map (fun z=>z.1.c)).map C.φ)).Nodup := by
  let L := W.map (fun z=>z.1.c)
  let p := offShortFormalOther x s
  let q := offShortFormalOther x t
  have hpL : p∉L := off_short_old_atlas_no_start_top C s s e W hw rfl hs x
  have hqL : q∉L := off_short_old_atlas_no_start_top C s t e W hw hTop.symm ht x
  have hpRall : p ∉ V.map (fun z => z.1.c) :=
    off_short_old_atlas_no_start_top C t s f V hv hTop hs x
  have hqRall : q ∉ V.map (fun z => z.1.c) :=
    off_short_old_atlas_no_start_top C t t f V hv rfl ht x
  rw [hR] at hpRall hqRall
  have hpR : p∉R := fun he=>hpRall (List.mem_append_left _ he)
  have hqR : q∉R := fun he=>hqRall (List.mem_append_left _ he)
  have hcp : c≠p := fun he=>hpRall (by simp [he])
  have hcq : c≠q := fun he=>hqRall (by simp [he])
  have hcL : c∉L := by
    intro h
    exact Finset.disjoint_left.mp hDis (List.mem_toFinset.mpr h)
      (List.mem_toFinset.mpr (by rw [hR]; simp))
  have hRight := (off_short_actual_atlas_arm_tops C t f V hv).1
  rw [hR,List.nodup_append'] at hRight
  have hcR : c∉R := fun h=>hRight.2.2 h (by simp)
  have hLR : ∀ i∈L,i∉R.reverse := by
    intro i hi hj
    apply Finset.disjoint_left.mp hDis (List.mem_toFinset.mpr hi)
    apply List.mem_toFinset.mpr
    rw [hR]
    exact List.mem_append_left _ (List.mem_reverse.mp hj)
  have hA : (p::L).Nodup :=
    List.nodup_cons.mpr ⟨hpL,(off_short_actual_atlas_arm_tops C s e W hw).1⟩
  have hAR : ((p::L)++R.reverse).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hA,List.nodup_reverse.mpr hRight.1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact fun h=>hpR (List.mem_reverse.mp h)
    · exact hLR i hi
  have hFull : (((p::L)++R.reverse)++[q]).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hAR,by simp,?_⟩
    intro i hi
    have hne : i≠q := by
      rcases List.mem_append.mp hi with h|h
      · rcases List.mem_cons.mp h with rfl|h
        · exact hInit
        · exact fun he=>hqL (he ▸ h)
      · exact fun he=>hqR (List.mem_reverse.mp (he ▸ h))
    simpa using hne
  have hErase : c∉((p::L)++R.reverse)++[q] := by
    simp [List.mem_append,hcp,hcq,hcL,hcR]
  rw [hR,←List.cons_append]
  exact off_short_actual_old_joined_rim_distinct_nodup U C.φ b c q
    (p::L) R hb hc hbc hMeet hDefect hFull hU hErase

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
