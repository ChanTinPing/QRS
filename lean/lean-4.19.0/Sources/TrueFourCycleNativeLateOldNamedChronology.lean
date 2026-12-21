module

public import TrueFourCycleNativeLateOldEntireClockOrder
public import TrueFourCycleNativeRoutedPivotalInterval
@[expose] public section

/-! Ordering of the old named portion. A paid call in a single
true old phase cannot reorder the cone: every earlier named
ordinal occurs literally in the caller's history. On a pure
named history the clocks are the actual fixed named slots,
even though the complete old getter also has private cases. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open InvocationProgram
open JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 3600000 in
theorem old_named_history_contains_every_earlier_actual_ordinal
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (dir : Bool)
    (r : Call Root g os B) (hr : (physicalCall r).focus={coneSpoke v vs (if dir then 0 else Fin.last L)})
    (hStart : r.history.back=[])
    (xs : CatalogTape Root g os B)
    (hChron : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCap : ∀ c o,Action.invoke c o∈xs→c.history.back.length<B) :
    let P := actualPresentation Root g os B hinit
    ∀ c,NamedPrefixReach P seed {r} xs c →
      ∃ p : Fin (L+1),RoutedConePort P dir v vs (fun j=>(τ j).val) c p ∧
      (∀ j,routedNamedRank dir j<routedConeProgress dir p → τ j∈c.history.back) ∧
      (∀ T∈c.history.back,∃ j,τ j=T) := by
  intro P c hc
  induction hc with
  | root h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    refine ⟨_,.endpoint _ hr,?_,by simp [hStart]⟩
    intro j hj
    cases dir <;> simp [routedConeProgress] at hj
  | @next c o _ hO hN ih =>
    obtain ⟨p,hPort,hEarlier,hNames⟩ := ih
    have hCat := (hChron.invoked_face_known P hO).1
    have hEq : o.1=c := (catalog_mem.mp hCat).1
    obtain ⟨j,hj⟩ := hCore o.2.val (List.mem_toFinset.mp o.2.property) hN
    obtain ⟨hBefore,hAfter⟩ := routed_port_next_named_progress P dir v vs hv _ hτ hPort hCat j hj.symm
    have hWord : (nextCall o).history.back=o.2::c.history.back := by
      rw [show (nextCall o).history.back=(o.1.history.push o.2).back from rfl,
        History.push_back_of_lt _ _ (hEq.symm ▸ hCap c o hO),hEq]
    have hT : τ j=o.2 := Subtype.ext hj
    obtain ⟨h₀,h₁⟩ := routed_named_gate_progress_eq_rank dir j
    refine ⟨_,hAfter,?_,?_⟩
    · intro i hi
      change routedNamedRank dir i <
        routedConeProgress dir (if dir then j.succ else j.castSucc) at hi
      rw [h₁] at hi
      change τ i∈(nextCall o).history.back
      rw [hWord]
      by_cases hR : routedNamedRank dir i=routedNamedRank dir j
      · exact List.mem_cons.mpr (Or.inl (routedNamedRank_injective dir hR ▸ hT))
      · have hI : routedNamedRank dir i<routedConeProgress dir p := by rw [hBefore,h₀]; omega
        exact List.mem_cons_of_mem _ (hEarlier _ hI)
    · intro T hT'
      change T∈(nextCall o).history.back at hT'
      rw [hWord,List.mem_cons] at hT'
      exact hT'.elim (fun hz=>⟨j,hT.trans hz.symm⟩) (hNames T)

set_option maxHeartbeats 5000000 in
theorem actual_named_invocation_has_decreasing_original_named_word
    (name : OfferType os→Prop)
    (get : Address Root g os B→ℝ) (prio : OfferType os→ℝ)
    (hGet : ∀ o,name o.2 → get o=prio o.2)
    (D : ℕ) (r : Call Root g os B) (t : ℝ)
    (hCap : D+r.history.back.length≤B)
    (hRoot : r.history.back.Pairwise (fun a b=>prio a<prio b))
    (hHorizon : ∀ T∈r.history.back,t≤prio T)
    (c : Call Root g os B) (o : Address Root g os B)
    (hI : Action.invoke c o∈(timed get catalog nextCall D r t).1)
    (hNames : ∀ T∈o.2::c.history.back,name T) :
    (o.2::c.history.back).Pairwise (fun a b=>prio a<prio b) := by
  have hBase (r₀ : Call Root g os B) (t₀ : ℝ) (D₀ : ℕ)
      (hLen : D₀+r₀.history.back.length≤B)
      (hM : r₀.history.back.Pairwise (fun a b=>prio a<prio b))
      (hU : ∀ T∈r₀.history.back,t₀≤prio T)
      (c₀ : Call Root g os B) (o₀ : Address Root g os B)
      (hAt : Action.invoke c₀ o₀∈(timed get catalog nextCall D₀ r₀ t₀).1) :
      (∀ T∈o₀.2::c₀.history.back,name T) →
        (o₀.2::c₀.history.back).Pairwise (fun a b=>prio a<prio b) := by
    induction D₀ generalizing r₀ t₀ with
    | zero => simp [timed] at hAt
    | succ D₀ ih =>
      let ls := ordered get (catalog r₀)
      let rc := fun a u=>timed get catalog nextCall D₀ (nextCall a) u
      have hB : Action.invoke c₀ o₀∈(timedBatch rc r₀ t₀ ls).1 := by
        change Action.invoke c₀ o₀∈(catalog r₀).map (Action.read r₀)++(timedBatch rc r₀ t₀ ls).1 at hAt
        rcases List.mem_append.mp hAt with h|h
        · obtain ⟨a,_,ha⟩ := List.mem_map.mp h
          cases ha
        · exact h
      rcases timedBatch_recorded_invoke_is_direct_or_child rc r₀ t₀ ls c₀ o₀ hB with
        ⟨hr,u,hU',hLt,_⟩|⟨p,hP,hLt,hCall,_⟩
      · subst c₀
        have he := ordered_mem_value get (catalog r₀) (o₀,u) hU'
        intro hN
        rw [hGet _ (hN _ List.mem_cons_self)] at he
        change u=prio o₀.2 at he
        rw [he] at hLt
        exact List.Pairwise.cons (fun a ha=>hLt.trans_le (hU a ha)) hM
      · have he := ordered_mem_value get (catalog r₀) p hP
        have hOwn : p.1.1=r₀ := (catalog_mem.mp (fst_mem_of_ordered hP)).1
        have hLen' : p.1.1.history.back.length<B := by rw [hOwn]; omega
        have hW : (nextCall p.1).history.back=p.1.2::r₀.history.back := by
          rw [show (nextCall p.1).history.back=(p.1.1.history.push p.1.2).back from rfl,
            History.push_back_of_lt _ _ hLen',hOwn]
        have hLenR : D₀+(nextCall p.1).history.back.length≤B := by rw [hW,List.length_cons]; omega
        have hSuffix : (nextCall p.1).history.back<:+c₀.history.back := by
          -- The suffix statement does not use priority ranks; compute it below by local recursion.
          have hh (n : ℕ) (r' : Call Root g os B) (t' : ℝ)
              (h' : n+r'.history.back.length≤B)
              (h'' : Action.invoke c₀ o₀∈(timed get catalog nextCall n r' t').1) :
              r'.history.back<:+c₀.history.back := by
            induction n generalizing r' t' with
            | zero => simp [timed] at h''
            | succ n recursor =>
              let batch := timedBatch (fun a s=>timed get catalog nextCall n (nextCall a) s) r' t'
                (ordered get (catalog r'))
              have hMember : Action.invoke c₀ o₀∈batch.1 := by
                change Action.invoke c₀ o₀∈(catalog r').map (Action.read r')++batch.1 at h''
                rcases List.mem_append.mp h'' with h|h
                · obtain ⟨_,_,h⟩ := List.mem_map.mp h
                  cases h
                · exact h
              rcases timedBatch_recorded_invoke_is_direct_or_child _ _ _ _ _ _ hMember with
                ⟨rfl,_,_,_,_⟩|⟨z,hZ,_,hNext,_⟩
              · exact List.suffix_rfl
              · have hCaller := (catalog_mem.mp (fst_mem_of_ordered hZ)).1
                have hWord : (nextCall z.1).history.back=z.1.2::r'.history.back := by
                  rw [show (nextCall z.1).history.back=(z.1.1.history.push z.1.2).back from rfl,
                    History.push_back_of_lt _ _ (by rw [hCaller]; omega),hCaller]
                refine (show r'.history.back<:+(nextCall z.1).history.back from ⟨[z.1.2],hWord.symm⟩).trans ?_
                exact recursor _ _ (by rw [hWord,List.length_cons]; omega) hNext
          exact hh D₀ _ p.2 hLenR hCall
        intro hN
        have hp : name p.1.2 :=
          hN _ (List.mem_cons_of_mem _ (hSuffix.subset (hW ▸ List.mem_cons_self)))
        have hEq := he.trans (hGet p.1 hp)
        have hM' : (nextCall p.1).history.back.Pairwise (fun a b=>prio a<prio b) := by
          rw [hW]
          exact List.Pairwise.cons (fun a ha=>(hEq ▸ hLt).trans_le (hU a ha)) hM
        have hU' : ∀ T∈(nextCall p.1).history.back,p.2≤prio T := by
          intro T hT
          rw [hW,List.mem_cons] at hT
          rcases hT with rfl|hT
          · exact hEq.le
          · exact hLt.le.trans (hU _ hT)
        exact ih _ _ hLenR hM' hU' hCall hN
  exact hBase r t D hCap hRoot hHorizon c o hI hNames

end
end JSP960.TrueFourCycle
