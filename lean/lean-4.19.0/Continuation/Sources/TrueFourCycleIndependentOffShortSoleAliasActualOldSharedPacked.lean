module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldDistinctPacked
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Same actual exit, positive right arm. The old start survives
only once and c is removed by the literal joined-rim rule. The left
arm need not be positive. -/
theorem off_short_old_actual_shared_positive_right_nodup
    (U : Finset ℕ) (C : DegreeGateCoverChart) (s e f : Edge)
    (W V : List (Offer×Edge))
    (hw : OffShortAtlasArm C s W e) (hv : OffShortAtlasArm C s V f)
    (x b c : ℕ) (R : List ℕ) (hs : s.1≤s.2)
    (hR : V.map (fun z=>z.1.c)=R++[c])
    (hDis : Disjoint (W.map (fun z=>z.1.c)).toFinset (V.map (fun z=>z.1.c)).toFinset)
    (hb : b∈U) (hc : c∈U) (hbc : b≠c) (hMeet : C.φ b=C.φ c)
    (hDefect : U.card-(U.image C.φ).card=1)
    (hU : ∀ i∈(offShortFormalOther x s::W.map (fun z=>z.1.c))++R.reverse,i∈U) :
    (offShortAliasJoinedRim
      ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
      ((offShortFormalOther x s::V.map (fun z=>z.1.c)).map C.φ)).dropLast.Nodup := by
  let L := W.map (fun z=>z.1.c)
  let p := offShortFormalOther x s
  have hpL : p∉L := off_short_old_atlas_no_start_top C s s e W hw rfl hs x
  have hpRall : p ∉ V.map (fun z => z.1.c) :=
    off_short_old_atlas_no_start_top C s s f V hv rfl hs x
  rw [hR] at hpRall
  have hpR : p∉R := fun he=>hpRall (List.mem_append_left _ he)
  have hcp : c≠p := fun he=>hpRall (by simp [he])
  have hcL : c∉L := by
    intro hn
    exact Finset.disjoint_left.mp hDis (List.mem_toFinset.mpr hn)
      (List.mem_toFinset.mpr (by rw [hR]; simp))
  have hRight := (off_short_actual_atlas_arm_tops C s f V hv).1
  rw [hR,List.nodup_append'] at hRight
  have hcR : c∉R := fun hn=>hRight.2.2 hn (by simp)
  have hLR : ∀ i∈L,∀ j∈R,i≠j := by
    intro i hi j hj he
    subst j
    exact Finset.disjoint_left.mp hDis (List.mem_toFinset.mpr hi)
      (List.mem_toFinset.mpr (by rw [hR]; exact List.mem_append_left _ hj))
  rw [hR,←List.cons_append]
  exact off_short_actual_old_joined_rim_shared_nodup U C.φ p b c L R hb hc hbc hMeet
    hDefect (off_short_actual_atlas_arm_tops C s e W hw).1 hRight.1 hpL hpR hLR hU
    (by simp [hcp,hcL]) hcR

/-- Same actual exit, empty right arm. It is the left final
newborn that must be removed; the actual right endpoint is p. -/
theorem off_short_old_actual_shared_empty_right_nodup
    (U : Finset ℕ) (C : DegreeGateCoverChart) (s e : Edge)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (x c : ℕ) (R : List ℕ) (hs : s.1≤s.2)
    (hR : W.map (fun z=>z.1.c)=R++[c])
    (hp : offShortFormalOther x s∈U) (hc : c∈U)
    (hMeet : C.φ (offShortFormalOther x s)=C.φ c)
    (hDefect : U.card-(U.image C.φ).card=1)
    (hU : ∀ i∈offShortFormalOther x s::R,i∈U) :
    (offShortAliasJoinedRim
      ((offShortFormalOther x s::W.map (fun z=>z.1.c)).map C.φ)
      ([offShortFormalOther x s].map C.φ)).dropLast.Nodup := by
  let p := offShortFormalOther x s
  have hpL : p ∉ W.map (fun z => z.1.c) :=
    off_short_old_atlas_no_start_top C s s e W hW rfl hs x
  rw [hR] at hpL
  have hpc : p≠c := fun h=>hpL (by simp [h])
  have hN := (off_short_actual_atlas_arm_tops C s e W hW).1
  rw [hR,List.nodup_append'] at hN
  have hcR : c∉R := fun hn=>hN.2.2 hn (by simp)
  rw [hR,←List.cons_append]
  exact off_short_actual_old_joined_rim_right_empty_nodup U C.φ p c R hp hc hpc hMeet
    hDefect hN.1 (fun h=>hpL (List.mem_append_left _ h)) hcR hU

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
