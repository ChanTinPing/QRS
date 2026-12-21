module

public import TrueFourCycleNativeRoutedClockOrder
@[expose] public section

/-! Pack the shared private suffix using one of the genuine active
routes. Exactly the private pivot is unpaid, and every other gate
has one actually positive paired row and a valid retained cone.
The depth capacity is charged both for the prefix and for the
full-fuel calibrated read; they are not silently interchanged. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem paired_pivot_path_length_le_depth {O U : Type*} (cat : O→List O) (key : O→U)
    (target : U) (d : ℕ) (l r : O→ℝ) (t : ℝ) (row path : List O)
    (h : PairedPivotPath cat key target d l r t row path) : path.length≤d := by
  induction d generalizing l r t row path with
  | zero => exact h.elim
  | succ d ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      rcases h.2.2.2.2.2.2 with ⟨_,rfl⟩|⟨_,_,_,hR⟩
      · simp
      · have hL := ih _ _ _ _ _ hR
        simp only [List.length_cons]
        omega

theorem length_routedPrivateWord_le_path (ban : Finset Offer)
    (path : List (RealRoutedEffectiveAddress Root g os ban B)) :
    (routedPrivateWord ban path).length≤path.length :=
  List.length_filterMap_le _ _

theorem actual_routed_private_child_row_portfolio
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (depth q : ℕ) (hDep : depth≤q+1) (hRoom : depth+q≤B)
    (c : Call Root g os B) (hc : supportedFocus c) (t : ℝ)
    (X Y : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B)) :
    let K := routedPrivateMembers ban path
    let keep : Finset (Fin K.length) := Finset.univ.filter (fun i=>K[i].2≠y)
    let a (i : keep) := K[i.val].2
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) ban
    ¬RawReach (X∘key) cat next depth (.inl c) t →
    ¬RawReach (Y∘key) cat next depth (.inl c) t →
    PairedPivotPath (cat∘next) key (.inr (e,y)) depth (X∘key) (Y∘key) t (cat (.inl c)) path →
    (Finset.univ \ keep).card=1 ∧
    Function.Injective (fun j=>(callStem (nextCall (a j))).length) ∧
    ∀ j : keep,
      let b := a j
      let row := retainedSideCatalog {addressGateWord y} (nextCall b)
      b∈catalog b.1 ∧ supportedFocus b.1 ∧
      0<(callStem (nextCall b)).length ∧
      (nextCall b).history.back.length+q≤B ∧
      callStem (nextCall b)<+:addressGateWord y ∧
      X (.inr (e,b))=Y (.inr (e,b)) ∧
      ∃ z : Bool,privateRowPass row q (X (.inr (e,b)))
        (fun u=>(if z then X else Y) (.inr (e,u))) := by
  classical
  intro K keep a cat next key hX hY hP
  have hBC : depth≤B := by omega
  have hChain : IsPrivateStemChain e [] K :=
    named_start_private_suffix_has_full_stem_chain hw ban depth hBC c hc t _ _ e y path hP
  have hW : K.map (fun a=>a.2.2)=addressGateWord y :=
    (private_members_map_gate_is_routed_word ban path).trans
      (routed_private_pivot_word_is_unique_from_any_named_start hw ban depth hBC c hc t _ _ e y path hP)
  have hLength : (addressGateWord y).length≤depth :=
    (congrArg List.length hW).symm.le.trans
      ((by simpa only [List.length_map,K,private_members_map_gate_is_routed_word] using
        length_routedPrivateWord_le_path ban path : (K.map (fun a=>a.2.2)).length≤path.length).trans
        (paired_pivot_path_length_le_depth _ _ _ depth _ _ _ _ _ hP))
  have hMEM (i : Fin K.length) : K[i]∈K := List.getElem_mem _
  have hTag (i : Fin K.length) : K[i].1=e :=
    (private_stem_chain_mem e [] K hChain _ (hMEM i)).1
  have hPref (i : Fin K.length) : addressGateWord K[i].2<+:addressGateWord y := by
    rw [←hW]
    simpa only [List.nil_append] using private_stem_chain_terminal_prefix e [] K hChain _ (hMEM i)
  have hBelow (i : Fin K.length) : K[i].2.1.history.back.length<B := by
    have h := (hPref i).length_le.trans hLength
    simp only [addressGateWord,List.length_append,List.length_singleton,callStem,List.length_reverse] at h
    omega
  have hStem' (i : Fin K.length) : callStem (nextCall K[i].2)=addressGateWord K[i].2 :=
    callStem_nextCall _ _ rfl (hBelow i)
  have hDiff : Function.Injective (fun i : Fin K.length=>(callStem K[i].2.1).length) := by
    intro i j hij
    have h := private_stem_chain_lengths_pairwise e [] K hChain
    rw [List.pairwise_iff_getElem] at h
    rcases lt_trichotomy i.val j.val with hi|hi|hi
    · exact ((ne_of_lt (h _ _ i.isLt j.isLt hi)) hij).elim
    · exact Fin.ext hi
    · exact ((ne_of_lt (h _ _ j.isLt i.isLt hi)) hij.symm).elim
  have hPivot : ∃ i : Fin K.length,K[i].2=y := by
    obtain ⟨o,ho,hT⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ depth _ _ _ _ _ hP
    have hO : o=.inr (e,y) := by
      cases o with
      | inl a => cases hT
      | inr a =>
        have h' : (Sum.inr a : EffectiveScopedBase g os B ban)=.inr (e,y) := hT
        exact congrArg Sum.inr (Sum.inr.inj h')
    have hMem : (e,y)∈K := (mem_routedPrivateMembers ban path (e,y)).mpr (hO ▸ ho)
    obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp hMem
    exact ⟨⟨n,hn⟩,congrArg Prod.snd he⟩
  obtain ⟨z,hZ⟩ := hPivot
  have hSkip : Finset.univ \ keep={z} := by
    ext i
    change i∈Finset.univ \ keep↔i∈({z}:Finset (Fin K.length))
    simp only [keep,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,not_not,Finset.mem_singleton]
    exact ⟨fun h=>hDiff (congrArg (fun a : Address Unit g (trimOffers os ban) B=>(callStem a.1).length)
      (h.trans hZ.symm)),fun h=>h.symm ▸ hZ⟩
  refine ⟨by rw [hSkip,Finset.card_singleton],?_,?_⟩
  · intro i j hij
    change (callStem (nextCall K[i.val].2)).length=(callStem (nextCall K[j.val].2)).length at hij
    rw [hStem',hStem'] at hij
    simp only [addressGateWord,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hij
    exact Subtype.ext (hDiff hij)
  · intro j
    have hNot : a j≠y := (Finset.mem_filter.mp (show j.val∈Finset.univ.filter
      (fun i : Fin K.length=>K[i].2≠y) from j.property)).2
    have hMember : Sum.inr (e,a j)∈path := by
      apply (mem_routedPrivateMembers ban path _).mp
      have hz : (e,a j)=K[j.val] := Prod.ext (hTag _).symm rfl
      exact hz.symm ▸ hMEM j.val
    have hPay := real_routed_private_path_mark_pays_one_actual_paired_row hw ban depth q hDep c hc
      t X Y (.inr (e,y)) path e (a j) (retainedSideCatalog {addressGateWord y} (nextCall (a j)))
      (retainedSideCatalog_subset _ _) hX hY hP hMember
      (fun h=>hNot (congrArg Prod.snd (Sum.inr.inj h)))
    have hEq : callStem (nextCall (a j))=addressGateWord (a j) := hStem' j.val
    have hPrec : callStem (nextCall (a j))<+:addressGateWord y := hEq.symm ▸ hPref j.val
    have hL := hPrec.length_le.trans hLength
    have hPos : 0<(callStem (nextCall (a j))).length := by
      rw [hEq]
      simp [addressGateWord]
    have hCap : (nextCall (a j)).history.back.length+q≤B := by
      simp only [callStem,List.length_reverse] at hL
      omega
    exact ⟨hPay.1,hPay.2.1,hPos,hCap,hPrec,hPay.2.2.1,hPay.2.2.2⟩

end
end JSP960.TrueFourCycle

