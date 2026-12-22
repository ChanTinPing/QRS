module

public import TrueFourCycleThinEmptyTicketBijection
public import TrueFourCycleIndependentOffShortSoleAliasActualOldSeedLiveCode
public import TrueFourCycleIndependentOffShortSoleAliasActualFixedWheelWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_thin_closed_one_step_impossible (x s : ℕ) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s [s] W) : False := by
  cases W with
  | nil => simp [OffShortAliasRimTrace] at h
  | cons p W =>
    rcases p with ⟨τ,e⟩
    exact h.2.2.1 rfl

private theorem off_thin_closed_two_step_impossible
    (x s y : ℕ) (T : Finset Offer) (e : Edge) (W : DegreeGateWord)
    (h : OffShortAliasRimTrace x s [y,s] W) (hA : degreeGateAllowedWord T e none W) : False := by
  cases W with
  | nil => simp [OffShortAliasRimTrace] at h
  | cons p W =>
    rcases p with ⟨τ,f⟩
    cases W with
    | nil => simp [OffShortAliasRimTrace] at h
    | cons q W =>
      rcases q with ⟨σ,f'⟩
      have hN := off_short_alias_rim_trace_length x s [y,s] _ h
      have hW : W=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,List.length_nil] at hN; omega)
      subst W
      apply off_short_alias_same_exit_two_return_impossible x s y τ σ f f' h
      intro hEq
      exact hA.2.2.2.2.2.2.1 (congrArg some hEq)
/-- The real compact wheel has at least three rim edges. Shorter
closed walks either repeat the same offered type in consecutive
steps or give identical words at the two live parent occurrences. -/
theorem off_thin_empty_arm_total_ge_three
    (x s y : ℕ) (T : Finset Offer) (e : Edge)
    (L V : List ℕ) (W W' : DegreeGateWord)
    (hYL : (s::L).getLast?=some y) (hYR : (s::V).getLast?=some y)
    (hL : OffShortAliasRimTrace x s L W) (hR : OffShortAliasRimTrace x s V W')
    (hWL : degreeGateAllowedWord T e none W) (hWR : degreeGateAllowedWord T e none W')
    (hn : W≠W') : 3≤L.length+V.length := by
  by_contra! hm
  have hCases : (L.length=0 ∧ V.length=0) ∨ (L.length=0 ∧ V.length=1) ∨
      (L.length=0 ∧ V.length=2) ∨ (L.length=1 ∧ V.length=0) ∨
      (L.length=2 ∧ V.length=0) ∨ (L.length=1 ∧ V.length=1) := by omega
  have hZ (A : List ℕ) (U : DegreeGateWord) (h : OffShortAliasRimTrace x s A U)
      (h0 : A.length=0) : U=[] := List.length_eq_zero_iff.mp
    ((off_short_alias_rim_trace_length _ _ _ _ h).symm.trans h0)
  have h1 (A : List ℕ) (U : DegreeGateWord) (_h : OffShortAliasRimTrace x s A U)
      (hA : A.length=1) (hY : (s::A).getLast?=some y) : A=[y] := by
    cases A with
    | nil => simp at hA
    | cons u B =>
      have hB : B=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hA; omega)
      subst B
      have hu : u=y := by simpa using hY
      subst u
      rfl
  have h2 (A : List ℕ) (U : DegreeGateWord) (h : OffShortAliasRimTrace x s A U)
      (hU : degreeGateAllowedWord T e none U) (hA : A.length=2)
      (hY : (s::A).getLast?=some s) : False := by
    cases A with
    | nil => simp at hA
    | cons u B =>
      cases B with
      | nil => simp at hA
      | cons v C =>
        have hC : C=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hA; omega)
        subst C
        have hv : v=s := by simpa using hY
        subst v
        exact off_thin_closed_two_step_impossible x s u T e U h hU
  have h0Y (A : List ℕ) (hA : A.length=0) (hY : (s::A).getLast?=some y) : y=s := by
    rw [List.length_eq_zero_iff.mp hA] at hY
    exact (Option.some.inj hY).symm
  rcases hCases with h|h|h|h|h|h
  · exact hn ((hZ L W hL h.1).trans (hZ V W' hR h.2).symm)
  · have hEq := (h1 V W' hR h.2 hYR).trans (congrArg (fun v=>[v]) (h0Y L h.1 hYL))
    rw [hEq] at hR
    exact off_thin_closed_one_step_impossible x s W' hR
  · exact h2 V W' hR hWR h.2 (hYR.trans (congrArg some (h0Y L h.1 hYL)))
  · have hEq := (h1 L W hL h.1 hYL).trans (congrArg (fun v=>[v]) (h0Y V h.2 hYR))
    rw [hEq] at hL
    exact off_thin_closed_one_step_impossible x s W hL
  · exact h2 L W hL hWL h.1 (hYL.trans (congrArg some (h0Y V h.2 hYR)))
  · have H := (h1 L W hL h.1 hYL).trans (h1 V W' hR h.2 hYR).symm
    rw [H] at hL
    exact hn (off_thin_words_unique_from_rim x s V W W' hL hR)

private theorem off_thin_rim_chain_edges_subset (G : Graph) (x : ℕ) (R : List ℕ)
    (h : R.IsChain (OffThinPhysicalLink G x)) : offShortAliasRimPathEdges R⊆G.toFinset := by
  induction R with
  | nil => simp [offShortAliasRimPathEdges]
  | cons u R ih =>
    cases R with
    | nil => simp [offShortAliasRimPathEdges]
    | cons v R =>
      have H := List.isChain_cons_cons.mp h
      exact Finset.insert_subset_iff.mpr ⟨H.1.2.2.2.2.2,ih H.2⟩

/-- The unit of the old stopped wheel estimate is exactly the
same actual closed physical tape, with one copy of the start. -/
theorem off_thin_empty_native_live_wheel
    (N d a b : ℕ) (G : Graph) (base : Offer) (old : Bool)
    (hG : G.Sublist (physicalCompleteGraph N)) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinEmptyCell N d a b G base old) :
    ∃ (x s y : ℕ) (L V I : List ℕ) (c : Fin (a+b+1)→Fin N),
      z.1=edge x s ∧ L.length=a ∧ V.length=b ∧
      (s::L).getLast?=some y ∧ (s::V).getLast?=some y ∧
      OffShortAliasRimTrace x s L z.2.1.1 ∧ OffShortAliasRimTrace x s V z.2.1.2 ∧
      (s::L).dropLast++(s::V).reverse=(s::I)++[s] ∧
      z.2.2∈liveProposals (physicalCompleteOffers N) G ∧ (edge x y)∈z.2.2.edges ∧
      c∈offShortAliasFixedLiveWheelBank N (a+b) false ∧
      List.ofFn (fun i=>(c i).val)=x::s::I ∧
      offShortAliasFixedSeed N (a+b) false c⊆G.toFinset := by
  obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base old z).mp hz
  have hRet : let q := offNativeSelectedMarkedSector N d a b 0 (a+b+1) G base ⟨z,hZ⟩
      q=.returnOld ∨ q=.returnShort ∨ q=.returnLong := by cases old <;> simp_all
  obtain ⟨_,_,_,_,hAL,hAR,_⟩ :=
    off_thin_native_single_alias_raw_fields N d a b 0 (a+b+1) G base z hZ hRet
  have hm : 0<a+b := by
    by_contra! H
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    rw [ha,hb] at hz
    simp only [off_thin_empty_cell_zero,Finset.notMem_empty] at hz
  obtain ⟨x,s,y,L,V,I,hE,hL,hV,hTraceL,hTraceR,hYL,hYR,hJoin,hLen,hChain,hRep,hBan⟩ :=
    off_thin_empty_native_selector_read_tape N d a b (a+b+1) G base z hZ hm hRet
  have h3 := off_thin_empty_arm_total_ge_three x s y _ z.1 L V _ _ hYL hYR hTraceL hTraceR
    hAL hAR (off_thin_empty_native_word_ne N d a b G z hZ)
  have hD : (s::I).Nodup := by
    obtain ⟨hI,hNot⟩ := off_thin_masked_middle_nodup_disjoint s s {x,s} I hRep hBan
    exact List.nodup_cons.mpr ⟨fun H=>Finset.disjoint_left.mp hNot (show s∈({x,s} : Finset ℕ) by simp)
      (by let : DecidableEq ℕ := fun a b => Classical.propDecidable (a=b); exact List.mem_toFinset.mpr H),hI⟩
  have hNe (v : ℕ) (hv : v∈s::I) : v≠x :=
    (off_thin_chain_actual_neighbors G x _ (by simp) hChain v
      (List.mem_append.mpr (Or.inl hv))).1
  have hX : x∉s::I := fun h=>(hNe x h) rfl
  have hPath : offShortAliasRimPathEdges (s::I)⊆G.toFinset := by
    apply off_thin_rim_chain_edges_subset G x
    exact List.IsChain.left_of_append hChain
  have hInc : z.2.2∈liveProposals (physicalCompleteOffers N) G ∧ edge x y∈z.2.2.edges := by
    have hEnd : degreeGateWordEnd z.1 z.2.1.1=edge x y := by
      rw [hE,off_thin_rim_word_end x s L _ hTraceL,hYL]
      rfl
    obtain ⟨f,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨u,v⟩,hP,hObj⟩ := Finset.mem_image.mp hX
    have hu := (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1
    have H := (degree_gate_direct_roster_spec _ d f none u.1 u.2).mp hu |>.2.2
    have H' := And.intro H.1 H.2.2
    change (f,(u.1,v.1),u.2) = z at hObj
    rw [←hObj] at hEnd ⊢
    change degreeGateWordEnd f u.1=edge x y at hEnd
    rw [hEnd] at H'
    exact H'
  obtain ⟨Q,t,hI⟩ : ∃ Q t,I=Q++[t] := by
    have HI : I≠[] := by intro H; simp [H] at hLen; omega
    exact ⟨I.dropLast,I.getLast HI,(List.dropLast_concat_getLast HI).symm⟩
  have hClose : edge s t∈G.toFinset := by
    have ht : t∈(s::I).getLast? := by
      rw [hI,←List.cons_append]
      exact List.getLast?_concat
    have h := (List.isChain_append.mp hChain).2.2 t ht s (by simp)
    exact edge_comm t s ▸ h.2.2.2.2.2
  have hLive : offShortAliasWheelSeed x s t Q⊆G.toFinset := by
    rw [hI] at hPath
    intro f hf
    rcases Finset.mem_union.mp hf with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact hClose
      · exact hPath h
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hv' : v∈s::I := by rw [hI]; exact List.mem_toFinset.mp hv
      exact (off_thin_chain_actual_neighbors G x _ (by simp) hChain v
        (List.mem_append.mpr (Or.inl hv'))).2
  have hQ : 0<Q.length := by
    have H := congrArg List.length hI
    simp only [List.length_append,List.length_singleton] at H
    omega
  obtain ⟨c,hBank,hCode,hSeed⟩ := off_short_old_fixed_distinct_seed_live_code N (a+b) G x s t Q hG
    (by rw [hI,List.length_append,List.length_singleton] at hLen; simp; omega) hQ (by simpa only [hI] using! hD)
    (by simpa only [hI] using! hX) hLive
  exact ⟨x,s,y,L,V,I,c,hE,hL,hV,hYL,hYR,hTraceL,hTraceR,hJoin,hInc.1,hInc.2,hBank,
    by simpa only [hI,List.cons_append] using hCode,hSeed⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
