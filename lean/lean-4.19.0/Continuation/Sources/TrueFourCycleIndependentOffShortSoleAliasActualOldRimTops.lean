module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldFormalRimPack
public import TrueFourCycleIndependentOffShortSoleAliasPostTopDisjoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Under the actual persistent anchor readout, the other endpoint
at each selected post-σ exit is its true formal birth top. -/
theorem off_short_old_atlas_rim_is_top_list
    (C : DegreeGateCoverChart) (s f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f) (x : ℕ)
    (hx : x∈({s.1,s.2}:Finset ℕ))
    (hStay : ∀ z∈W,x∈({z.2.1,z.2.2}:Finset ℕ)) :
    W.map (fun z=>offShortFormalOther x z.2)=W.map (fun z=>z.1.c) := by
  induction hW with
  | empty => rfl
  | step ht hChild hTail ih =>
    rename_i t g f W
    have hOut := hStay _ List.mem_cons_self
    have hTop : offShortFormalOther x g=t.c := by
      change x∈({t.a,t.b}:Finset ℕ) at hx
      have hX : x≠t.c := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact (t.ab.trans t.bc).ne
        · exact t.bc.ne
      rcases hChild with rfl|rfl <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] at hOut <;>
        rcases hOut with h|h <;> first | exact (hX h).elim | simp [offShortFormalOther,h]
    simp only [List.map_cons,hTop,ih hOut (fun z hz=>hStay z (List.mem_cons_of_mem _ hz))]

/-- Actual post-σ tops cannot equal either initial other endpoint.
Both initial exits come from one actual birth and have its top.
This supplies the cross-start exclusions in formal rim packing,
rather than asserting disjointness from an arbitrary start. -/
theorem off_short_old_atlas_no_start_top
    (C : DegreeGateCoverChart) (s t f : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W f)
    (hTop : t.2=s.2) (hSort : t.1≤t.2) (x : ℕ) :
    offShortFormalOther x t∉W.map (fun w=>w.1.c) := by
  intro h
  obtain ⟨w,hw,he⟩ := List.mem_map.mp h
  have hw' := (off_short_actual_atlas_arm_tops C s f W hW).2 w hw
  have hOther : offShortFormalOther x t≤s.2 := by
    unfold offShortFormalOther
    split <;> omega
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
