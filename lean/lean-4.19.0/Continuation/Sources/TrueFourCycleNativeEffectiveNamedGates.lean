module

public import TrueFourCycleEffectiveIntersectingGates
public import TrueFourCycleNativeEffectiveCorePortDecompose
@[expose] public section

/-! Applying the abstract intersecting-gate scanner to actual named
physical offers after separating the private banks. This is a
fixed-tape theorem. Port lifetime existence, stability and the
joint product law are different statements. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root I : Type*} [Fintype I] {g : Graph} {os : List Offer} {B : ℕ}

def effectiveGateRead {E : Type*} [DecidableEq E]
    (A : I→Finset E) (mark : I→ℝ) (life : E→ℝ) : ℕ→Finset E→ℝ→Prop
  | 0,_,_ => True
  | k+1,F,t => (∀ e∈F,t<life e) ∧
      (∀ i,mark i<t→¬Disjoint (A i) F→¬effectiveGateRead A mark life k (A i\F) (mark i))

def namedGateResources (g : Graph) (p : Offer) : Finset (HostEdge g) := by
  classical
  exact Finset.univ.filter (fun e=>e.val∈faceEdges p)

theorem namedGateResources_mem (p : Offer) (e : HostEdge g) :
    e∈namedGateResources g p↔e.val∈faceEdges p := by
  classical
  simp [namedGateResources]

theorem actual_named_child_focus_exact (c : Call Root g os B) (T : OfferType os) :
    (nextCall (c,T)).focus=namedGateResources g T.val\c.focus := by
  classical
  ext e
  simp only [nextCall,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,namedGateResources_mem]
  constructor
  · exact fun h=>⟨mem_faceEdges.mpr h.1,fun hf=>h.2 ((physicalFocus_mem_iff c e).mpr hf)⟩
  · exact fun h=>⟨mem_faceEdges.mp h.1,fun hf=>h.2 ((physicalFocus_mem_iff c e).mp hf)⟩

theorem earlier_named_candidate_iff
    (get : EffectiveScopedBase g os B ban→ℝ) (c : Call Root g os B)
    (t : ℝ) (T : OfferType os) (ht : get (.inl T)<t)
    (hParent : ∀ U,c.parent = some U → get (.inl U)=t) :
    (c,T)∈catalog c↔ ¬Disjoint (namedGateResources g T.val) c.focus := by
  classical
  have hNot : some T.val≠(physicalCall c).parent := by
    intro he
    cases hp:c.parent with
    | none => simp [physicalCall,hp] at he
    | some U =>
      have hTU : T=U := Subtype.ext (by simpa [physicalCall,hp] using he)
      subst U
      exact (ne_of_lt ht) (hParent T hp)
  rw [catalog_mem]
  constructor
  · intro h hDis
    obtain ⟨x,hx,he⟩ := h.2.2
    rw [show (physicalCall c).focus=physicalFocus c.focus from rfl] at hx
    obtain ⟨e,hC,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.disjoint_left.mp hDis) ((namedGateResources_mem _ _).mpr (mem_faceEdges.mpr he)) hC
  · intro h
    obtain ⟨e,hA,hC⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨rfl,hNot,e.val,(physicalFocus_mem_iff c e).mpr hC,
      mem_faceEdges.mp ((namedGateResources_mem _ _).mp hA)⟩

set_option maxHeartbeats 11500000 in
theorem actual_routed_named_gates_agree_with_port_recurrence
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (get : EffectiveScopedBase g os B ban→ℝ) (τ : I→OfferType os)
    (hNamed : ∀ T∈os,T∈ban↔∃ i,(τ i).val=T)
    (used : Finset (HostEdge g)) (hUsed : ∀ i,namedGateResources g (τ i).val⊆used)
    (life : HostEdge g→ℝ) (H : Set ℝ) (hTime : ∀ i,get (.inl (τ i))∈H)
    (d : ℕ) (hStable : ∀ k,d+1≤k→∀ e∈used,∀ t∈H,
      routedOutsideBit ban get k e t=true↔t<life e) :
    let A := fun i=>namedGateResources g (τ i).val
    let mark := fun i=>get (.inl (τ i))
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) ban
    ∀ b (c : Call Root g os B) (t : ℝ), t∈H→supportedFocus c→c.focus⊆used→
      (∀ U,c.parent = some U → U.val∈ban ∧ get (.inl U)=t) →
      pastGateCount mark t<b →
      ((timed (get∘key) cat nxt (d+b) (.inl c) t).2=true ↔
        effectiveGateRead A mark life b c.focus t) := by
  classical
  intro A mark key cat nxt b
  induction b with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ b ih =>
    intro c t ht hSup hSet hParent hDepth
    have hTrue := routed_core_bit_eq_named_and_outside_children hinit ban get c hSup
      (fun U hU=>(hParent U hU).1) (d+b) t
    dsimp only at hTrue
    rw [Nat.add_succ,hTrue,effectiveGateRead]
    have hLife (e : HostEdge g) (he : e∈c.focus) :
        routedOutsideBit ban get (d+b+1) e t=true↔t<life e :=
      hStable _ (by omega) e (hSet he) t ht
    have hNext (i : I) (hi : mark i<t) :
        ((timed (get∘key) cat nxt (d+b) (.inl (nextCall (c,τ i))) (mark i)).2=true ↔
          effectiveGateRead A mark life b (A i\c.focus) (mark i)) := by
      have hFocus := actual_named_child_focus_exact c (τ i)
      rw [←show (nextCall (c,τ i)).focus=A i\c.focus from hFocus]
      refine ih (nextCall (c,τ i)) (mark i) (hTime i) (eager_child_supported c (τ i)) ?_ ?_ ?_
      · rw [hFocus]
        exact Finset.sdiff_subset.trans (hUsed i)
      · intro U hU
        have he : U=τ i := (Option.some.inj (show some (τ i)=some U from hU)).symm
        subst U
        exact ⟨(hNamed _ (List.mem_toFinset.mp (τ i).property)).mpr ⟨i,rfl⟩,rfl⟩
      · exact (past_gate_count_strict mark i hi).trans_le (Nat.le_of_lt_succ hDepth)
    refine and_congr (forall_congr' (fun e=>forall_congr' (hLife e))) ?_
    constructor
    · intro h i hi hHit
      have hT := earlier_named_candidate_iff get c t (τ i) hi (fun U hU=>(hParent U hU).2)
      have hIn : (τ i).val∈ban :=
        (hNamed _ (List.mem_toFinset.mp (τ i).property)).mpr ⟨i,rfl⟩
      have hBad := h (τ i) (hT.mpr hHit) hIn hi
      exact fun h0=>by have hh:=(hNext i hi).mpr h0; rw [hBad] at hh; cases hh
    · intro h T hT hBanT htT
      obtain ⟨i,hi⟩ := (hNamed _ (List.mem_toFinset.mp T.property)).mp hBanT
      have he : τ i=T := Subtype.ext hi
      have hTi : (c,τ i)∈catalog c := he.symm ▸ hT
      have hi' : mark i<t := by simpa [mark,he] using htT
      have hHit := (earlier_named_candidate_iff get c t (τ i) hi' (fun U hU=>(hParent U hU).2)).mp hTi
      by_contra hBad
      have hYes : (timed (get∘key) cat nxt (d+b) (.inl (nextCall (c,τ i))) (mark i)).2=true := by
        simpa [mark,he,Bool.not_eq_false] using hBad
      exact h i hi' hHit ((hNext i hi').mp hYes)

end
end JSP960.TrueFourCycle
