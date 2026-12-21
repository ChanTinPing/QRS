module

public import TrueFourCycleNativeLateSharedSuffixCount
public import TrueFourCycleNativeOldWordBatch
public import TrueFourCycleNativeFixedPrivateChartRows
@[expose] public section

/-! The shared exterior arm of a true effective marked brace is
split at the *observed* old read, not at a clock revealed after
the stop. Proper old positions have genuine captured assays;
proper new positions have full positively paid independent-scope
rows. The two neighboring positions at the seam and the pivot
are the only omitted indices of this arm. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem private_stem_chain_exact_index
    (e : HostEdge g) (s : List (OfferType os)) (W : List (PrivateMember g os B))
    (h : IsPrivateStemChain e s W) (i : ℕ) (hi : i<W.length) :
    W[i].1=e ∧ callStem W[i].2.1=s++(W.map (fun a=>a.2.2)).take i ∧
    addressGateWord W[i].2=s++(W.map (fun a=>a.2.2)).take (i+1) := by
  induction W generalizing s i with
  | nil => simp at hi
  | cons b W ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero,List.map_cons,List.take_zero,List.append_nil,List.take_succ_cons]
      exact ⟨h.1,h.2.1,by simp [addressGateWord,h.2.1]⟩
    | succ i =>
      obtain ⟨ht,hs,hw⟩ := ih (s++[b.2.2]) h.2.2 i (by simpa using hi)
      simpa only [List.getElem_cons_succ,List.map_cons,List.take_succ_cons,List.append_assoc,
        List.singleton_append,Nat.succ_eq_add_one] using And.intro ht (And.intro hs hw)

local instance {R : Type*} {g : Graph} {os : List Offer} {B : ℕ} :
    DecidableEq (Address R g os B) := Classical.decEq _

def latePrivateEntrance (e : HostEdge g) (p : Address Unit g os B) (b : ℕ) :
    Set (HostEdge g×List (OfferType os)) :=
  {a | b < (addressGateWord p).length ∧ a=(e,(addressGateWord p).take (b+1))}

set_option maxHeartbeats 6200000 in
theorem actual_mixed_stop_private_arm_old_and_fresh_paid
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (hRaw : ∀ j : Fin Js.length,¬RawReach Js[j.val].get catalog nextCall D
        Js[j.val].root Js[j.val].cutoff)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (x : ScopeKeys g os B ban Rep→ℝ) (sx sy : EffectiveScopedBase g os B ban→Rep)
    (e : HostEdge g) (p : Address Unit g (trimOffers os ban) B)
    (hAg : ∀ u,u≠.inr (e,p) → sx u=sy u)
    (d q : ℕ) (hd : d≤q+1) (hq : d+q≤B)
    (r : Call Root g os B) (hr : supportedFocus r) (t : ℝ)
    (path : List (RealRoutedEffectiveAddress Root g os ban B)) :
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let X : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sx v)
    let Y : EffectiveScopedBase g os B ban→ℝ := fun v=>x (v,sy v)
    let W : List (PrivateMember g (trimOffers os ban) B) := routedPrivateMembers ban path
    let w := addressGateWord p
    ¬RawReach (X∘key) cat next d (.inl r) t →
    ¬RawReach (Y∘key) cat next d (.inl r) t →
    PairedPivotPath (cat∘next) key (.inr (e,p)) d (X∘key) (Y∘key) t (cat (.inl r)) path →
    ∃ b≤w.length,
      W.length=w.length ∧ (0<b → OldPrivateReadWord seed ban e old (w.take b)) ∧
      (0<b → ∃ j : Fin Js.length, ∀ i : ℕ, i+1<b →
        ∃ (c : Call Root g os B) (o : Address Root g os B),
        let job := Js[j.val]
        Action.invoke c o∈old ∧ privateCallWord ban o.1=w.take i ∧
        (timed job.get catalog nextCall D c (job.get o)).1⊆old ∧
        (timed job.get catalog nextCall D c (job.get o)).2=true) ∧
      (∀ f v,(f,v)∈latePrivateEntrance e p b → v≠[] ∧ ¬OldPrivateReadWord seed ban f old v) ∧
      (∀ j : Fin W.length, b<j.val → W[j.val].2≠p →
        let a := W[j.val].2
        let c := attachCallTag e (nextCall a)
        let v := w.take (b+1)
        (e,v)∈latePrivateEntrance e p b ∧
        v<+:word (attachAddressTag e a) ∧ v<+:callStem c ∧
        c.history.back.length+q≤B ∧ callStem c<+:w ∧
        privateRowPass (retainedSideCatalog {w} c) q (X (.inr (e,a)))
          (fun r=>x (taggedAttachmentScopeEmbedding ban
            (r,sx (.inr (r.1.root,unitAddressOfTagged r)))))) ∧
      ((Finset.univ : Finset (Fin W.length)).filter (fun j : Fin W.length=>
        W[j.val].2=p ∨ (¬(j.val+1<b) ∧ ¬(b<j.val)))).card≤3 := by
  classical
  intro key cat next X Y W w hX hY hp
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hB : d≤B := by omega
  have hChain : IsPrivateStemChain e [] W :=
    named_start_private_suffix_has_full_stem_chain hw ban d hB r hr t _ _ e p path hp
  have hWord : W.map (fun a=>a.2.2)=w :=
    (private_members_map_gate_is_routed_word ban path).trans
      (routed_private_pivot_word_is_unique_from_any_named_start hw ban d hB r hr t _ _ e p path hp)
  have hLength : W.length=w.length := by rw [←hWord,List.length_map]
  obtain ⟨b,hb,hOldPart,hNew,_⟩ := actual_mixed_word_cut_keeps_same_job_incoming_types hinit
    seed seen ban e D hD Js hSeen hRoots hRaw old hOld w
  let P := actualPresentation Root g os B hinit
  obtain ⟨hAt,_,_,_⟩ := actual_mixed_prefix_cut_blocks P D Js hOld seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  have hSub (j : Fin Js.length) : cutMixedJobBlocks P D Js old.length j⊆old :=
    fun a ha=>(hAt a).mpr ⟨j,ha⟩
  let keep : Finset (Fin W.length) := Finset.univ.filter (fun j : Fin W.length=>W[j.val].2≠p)
  have hPos := actual_private_paid_portfolio_on_fixed_bank ban hw x sx sy e p hAg q d hd hq r hr t
    path hX hY hp
  refine ⟨b,hb,hLength,?_,?_,?_,?_,?_⟩
  · intro hB
    obtain ⟨j,c,o,hc,ho,hTag,hWord,_⟩ := hOldPart hB
    exact ⟨c,o,hSub j hc,ho,hTag,hWord⟩
  · intro hB
    obtain ⟨j,_,_,_,_,_,_,hRows⟩ := hOldPart hB
    refine ⟨j,?_⟩
    intro i hi
    obtain ⟨c,o,ho,_,_,_,hWord,hRow,hBit⟩ := hRows i hi
    exact ⟨c,o,hSub j ho,hWord,fun a ha=>hSub j (hRow ha),hBit⟩
  · intro f v hv
    obtain ⟨hb',hEq⟩ := hv
    cases hEq
    refine ⟨?_,(hNew (b+1) (Nat.lt_succ_self b) hb').1⟩
    intro hNil
    have h := congrArg List.length hNil
    change ((addressGateWord p).take (b+1)).length=0 at h
    rw [List.length_take,Nat.min_eq_left hb'] at h
    omega
  · intro j hj hNot
    have hP := hPos.2.2 ⟨j,by
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hNot⟩
    simp [solePrivateTerminal] at hP
    have hOrd := (private_stem_chain_exact_index e [] W hChain j.val j.isLt).2.2
    rw [List.nil_append,hWord] at hOrd
    have hExit (k : ℕ) (hk : b+1≤k) : w.take (b+1)<+:w.take k := by
      simpa only [List.take_take,min_eq_left hk] using List.take_prefix (b+1) (w.take k)
    have hb' : b<w.length := by omega
    have hCap : W[j.val].2.1.history.back.length<B := by
      have hL := (congrArg List.length (private_stem_chain_exact_index e [] W hChain j.val j.isLt).2.1)
      rw [List.nil_append,hWord,List.length_take,Nat.min_eq_left (by omega : j.val≤w.length),
        callStem,List.length_reverse] at hL
      have hz := paired_pivot_path_length_le_depth _ _ _ d _ _ _ _ _ hp
      have hwPath := List.length_filterMap_le (fun a : RealRoutedEffectiveAddress Root g os ban B=>
        match a with | .inl _=>none | .inr z=> some z) path
      change W.length≤path.length at hwPath
      omega
    have hNext := callStem_nextCall W[j.val].2.1 W[j.val].2 rfl hCap
    have hEntry : w.take (b+1)<+:addressGateWord W[j.val].2 :=
      hOrd.symm ▸ hExit (j.val+1) (by omega)
    have hChild : w.take (b+1)<+:callStem (nextCall W[j.val].2) :=
      hNext.symm ▸ hEntry
    exact ⟨⟨hb',rfl⟩,hEntry,hChild,hP.2.2.2.1,hP.2.2.2.2.1,hP.2.2.2.2.2⟩
  · let omitted : Finset (Fin W.length) := Finset.univ\keep
    have hO : omitted.card=1 := by
      convert hPos.1 using 2
    let seam := Finset.univ.filter (fun j : Fin W.length=>¬(j.val+1<b) ∧ ¬(b<j.val))
    have hS : seam.card≤2 := by
      have hSub : seam.image Fin.val⊆({b-1,b}:Finset ℕ) := by
        intro k hk
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
        have h := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      rw [←Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hs : (Finset.univ.filter (fun j : Fin W.length=>W[j.val].2=p ∨
        (¬(j.val+1<b) ∧ ¬(b<j.val))))=omitted∪seam := by
      ext j; simp [keep,omitted,seam]
    rw [hs]
    exact (Finset.card_union_le _ _).trans (by omega)

end
end JSP960.TrueFourCycle
