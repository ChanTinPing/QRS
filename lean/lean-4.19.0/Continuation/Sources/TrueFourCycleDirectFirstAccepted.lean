module

public import TrueFourCycleNonincidentTwoPivotUnion
public import TrueFourCycleDirectMixedMaskUpper
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open Set
noncomputable section

/-- Earliest accepting added gate: until an added gate is eligible, the
two states are the same. This applies to both initially live incident
faces at once and makes no monotonicity assertion for other bits. -/
theorem native_first_accepting_added_gate
    (g : Graph) (ts : List Offer) (gate : Offer→Bool)
    (hd : scan g ts≠scan g (ts.filter fun T=>!(gate T))) :
    ∃ pre T post,ts=pre++T::post ∧ gate T=true ∧
      Eligible (scan g (pre.filter fun U=>!(gate U))).1 T := by
  induction ts generalizing g with
  | nil => exact (hd rfl).elim
  | cons T ts ih =>
    by_cases hT : Eligible g T
    · cases hG : gate T
      · have hd' : scan (removeOffer g T) ts≠
          scan (removeOffer g T) (ts.filter fun U=>!(gate U)) := by
          intro he
          exact hd (by simp [scan,hT,hG,he])
        obtain ⟨pre,A,B,hL,hGA,he⟩ := ih _ hd'
        refine ⟨T::pre,A,B,by simpa [List.cons_append] using congrArg (List.cons T) hL,hGA,?_⟩
        simpa [scan,hT,hG] using he
      · exact ⟨[],T,ts,rfl,hG,by simpa [scan] using hT⟩
    · cases hG : gate T
      · have hd' : scan g ts≠scan g (ts.filter fun U=>!(gate U)) := by
          intro he
          exact hd (by simp [scan,hT,hG,he])
        obtain ⟨pre,A,B,hL,hGA,he⟩ := ih _ hd'
        refine ⟨T::pre,A,B,by simpa [List.cons_append] using congrArg (List.cons T) hL,hGA,?_⟩
        simpa [scan,hT,hG] using he
      · have hd' : scan g ts≠scan g (ts.filter fun U=>!(gate U)) := by
          intro he
          exact hd (by simp [scan,hT,hG,he])
        obtain ⟨pre,A,B,hL,hGA,he⟩ := ih _ hd'
        refine ⟨T::pre,A,B,by simpa [List.cons_append] using congrArg (List.cons T) hL,hGA,?_⟩
        simpa [scan,hT,hG] using he

/-- Adding incident faces cannot improve the target-edge survival.
If it survives ON, every incident face was rejected and can be erased. -/
theorem native_incident_added_survival_le
    (g : Graph) (ts : List Offer) (hg : g.Nodup) (e : Edge) (gate : Offer→Bool)
    (hInc : ∀ T,gate T=true→e∈T.edges) :
    e∈(scan g ts).1→e∈(scan g (ts.filter fun T=>!(gate T))).1 := by
  intro he
  have H := scan_filter_of_rejected ts g (fun T=>!(gate T)) (by
    intro T hT
    have hA := accepted_avoids_target ts g hg (fun f=>f=e) (by
      intro f hf
      exact hf.symm ▸ he)
    cases hG : gate T
    · simp [hG]
    · exact (hA T hT e (hInc T hG) rfl).elim)
  simpa only [H] using he

/-- Loss in raw survival implies an actual accepting added face whose
two other edges were both present in the very same OFF prefix. -/
theorem native_incident_loss_exists_mixed_off
    (g : Graph) (ts : List Offer) (e : Edge) (gate : Offer→Bool)
    (hOff : e∈(scan g (ts.filter fun T=>!(gate T))).1)
    (hOn : e∉(scan g ts).1) :
    ∃ pre T post,ts=pre++T::post ∧ gate T=true ∧
      (∀ f∈T.edges,f∈(scan g (pre.filter fun U=>!(gate U))).1) ∧
      e∈(scan g (ts.filter fun U=>!(gate U))).1 := by
  have hD : scan g ts≠scan g (ts.filter fun T=>!(gate T)) := fun h=>hOn (h.symm ▸ hOff)
  obtain ⟨pre,T,post,hT,hG,hLive⟩ := native_first_accepting_added_gate g ts gate hD
  exact ⟨pre,T,post,hT,hG,eligible_iff_edges.mp hLive,hOff⟩

/-- A face rejected at the final cutoff was rejected at every earlier
list prefix. This allows one common choice of the surviving nuisance
face for the full (1,s,s) mixed query, rather than different choices for
different time cutoffs. -/
theorem accepted_earlier_in_final (g : Graph) (ls rest : List Offer) :
    ∀ T∈(scan g ls).2,T∈(scan g (ls++rest)).2 := by
  induction ls generalizing g with
  | nil => simp [scan]
  | cons A ls ih =>
    by_cases hA : Eligible g A
    · intro T hT
      simp only [scan,hA,if_true,List.cons_append,List.mem_cons] at hT ⊢
      exact hT.imp id (ih _ _)
    · simpa [scan,hA,List.cons_append] using ih g

theorem mask_rejected_at_full_preserves_every_prefix
    (g : Graph) (whole : List Offer) (gate : Offer→Bool)
    (hFull : ∀ T∈(scan g whole).2,gate T=false)
    (pre rest : List Offer) (hSplit : whole=pre++rest) :
    scan g (pre.filter fun T=>!(gate T))=scan g pre := by
  apply scan_filter_of_rejected
  intro T hT
  have h := accepted_earlier_in_final g pre rest T hT
  rw [←hSplit] at h
  simp [hFull T h]

end
end JSP960.TrueFourCycle
