module

public import TrueFourCycleStoppedMixedPaidOrder
public import TrueFourCycleActualMixedSupportCap
@[expose] public section

/-! Paid old-forest support depth at a mixed first crossing. The
number of retained ordinary labels is at most the number of cut
chains times the sum of their individual job depth caps. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators List
noncomputable section

variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1900000 in
theorem actual_stopped_mixed_retained_birth_count
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob O C ℝ))
    (hJ : 0 < Js.length)
    (roots : Set C) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hRoot : ∀ J ∈ Js, (P.data J.root).parent = none)
    (prio : MixedJob O C ℝ → Offer → ℝ) (hPrio : ∀ J ∈ Js, J.get = prio J ∘ P.kind)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (D : ℕ) (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) D)
    (xs : List (Action C O)) (hPrefix : xs <+: mixedTrace P k Js)
    (ty : Fin (firstIntroductions seen (timelineVisits P xs)).length → Offer) (M : Finset Edge) :
    let H : Chronology P seen xs := by
      obtain ⟨r,hr⟩ := hPrefix
      exact Chronology.prefix P (hr.symm ▸ mixedTrace_chronology P k Js seen hSeen)
    let L := H.birthLog P hHost hCanon hSeed
    L.repairMarks offers ⊆ M →
    (∀ i, faceVerts (ty i) = L.birthVertices i) →
    (∀ i, ty i ∈ offers) →
    (L.retainedBirths M).card ≤ 2*M.card*(Js.length*D) := by
  classical
  intro H L hMark hTy hTyOff
  let T := L.asResourceForest.chainForest M
  have hOwn (e : Edge) (he : e ∈ T.nodes) : L.ownsType e (L.resourceType ty e) :=
    L.resourceType_owned_on_chain M ty hTy he
  have hN (e : Edge) (he : e ∈ T.nodes) :
      ∃ p : Fin (firstIntroductions seen (timelineVisits P xs)).length × Bool, e = bornResource L p.1 p.2 := by
    obtain ⟨i,b,hE,_⟩ := hOwn e he
    exact ⟨(i,b),hE⟩
  choose born hBorn using hN
  let tag (e : Edge) : Fin Js.length := if he : e ∈ T.nodes then
    ⟨mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1),
      mixedBirthJobTag_lt_len P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1)⟩ else ⟨0,hJ⟩
  let clock (e : Edge) := prio (Js.get (tag e)) (L.resourceType ty e)
  have hStep (e f : Edge) (hs : T.step e f) :
      tag e ≤ tag f ∧ (tag e = tag f → clock f < clock e) := by
    have he : e ∈ T.nodes := hs.1
    have hf : f ∈ T.nodes := hs.2.1
    have hs0 := hs
    rw [hBorn e he,hBorn f hf] at hs0
    have hh := actual_stopped_mixed_repair_birth_pair_order P k seen Js roots hRootSet hSeen hRoot
      prio hPrio hHost hCanon seed hSeed hEnabled hRoots offers hOffer xs hPrefix M
      (born e he).1 (born f hf).1 (born e he).2 (born f hf).2
      (L.resourceType ty e) (L.resourceType ty f) hMark hs0
      (hBorn e he ▸ hOwn e he) (hBorn f hf ▸ hOwn f hf)
    have hTagE : (tag e).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born e he).1) := by
      simp only [tag,dite_eq_left he]
    have hTagF : (tag f).val = mixedBirthJobTag P k seen Js (stoppedMixedBirthIndex P k Js seen hPrefix (born f hf).1) := by
      simp only [tag,dite_eq_left hf]
    refine ⟨?_,?_⟩
    · change (tag e).val ≤ (tag f).val
      rw [hTagE,hTagF]
      exact hh.1
    · intro hEq
      have heq := congrArg Fin.val hEq
      rw [hTagE,hTagF] at heq
      have hL := hh.2 heq
      simpa only [clockAtPhysicalBirthJob,clock,tag,dite_eq_left he,dite_eq_left hf] using hL
  have hLen (r : L.chainRootType M) : (L.clockChains M ty r.val).length ≤ Js.length*D := by
    let ls := T.pathComponent T.nodes r.val
    let U := (L.retainedBirths M).image (L.clockRepresentative M)
    have hSub : (T.pathComponent U r.val).toFinset ⊆ ls.toFinset := by
      intro e he
      rw [List.mem_toFinset,T.pathComponent_mem] at he ⊢
      obtain ⟨⟨i,hi,rfl⟩,hRoute⟩ := And.imp_left Finset.mem_image.mp he
      exact ⟨L.rep_in_chain M hi,hRoute⟩
    have hN₁ := T.pathComponent_nodup U r.val
    have hN₂ := T.pathComponent_nodup T.nodes r.val
    have hLe := Finset.card_le_card hSub
    rw [List.toFinset_card_of_nodup hN₁,List.toFinset_card_of_nodup hN₂] at hLe
    have hRL : (L.clockChains M ty r.val).length ≤ ls.length := by
      simpa [BirthLog.clockChains,U,ls,T] using hLe
    apply hRL.trans
    have hChain := T.full_component_chain (fun _ hh => L.asResourceForest.chain_degree_at_most_one M hh) r.val
    have hLinks : ls.IsChain (fun a b => OfferAdj (L.resourceType ty a) (L.resourceType ty b)) :=
      List.IsChain.imp (fun _ _ hs => L.raw_offer_link M ty hTy hs) hChain
    have hTagSteps : ls.IsChain (fun a b => tag a ≤ tag b) :=
      List.IsChain.imp (fun a b hs => (hStep a b hs).1) hChain
    have hLocalSteps : ls.IsChain (fun a b => tag a = tag b → clock b < clock a) :=
      List.IsChain.imp (fun a b hs => (hStep a b hs).2) hChain
    have hTagOrder : ls.Pairwise (fun a b => tag a ≤ tag b) := by
      let : IsTrans Edge (fun a b => tag a ≤ tag b) := ⟨fun _ _ _ x y => x.trans y⟩
      exact List.isChain_iff_pairwise.mp hTagSteps
    have hOrder := true_birth_chain_mixed_clock_split tag clock ls hTagSteps hLocalSteps
    apply actual_mixed_chain_length_under_job_caps tag (L.resourceType ty) ls
      (fun j => prio (Js.get j)) offers D hLinks hTagOrder
    · intro j
      refine (hOrder j).imp_of_mem ?_
      intro a b ha hb hh
      have hA : tag a = j := of_decide_eq_true (List.mem_filter.mp ha).2
      have hB : tag b = j := of_decide_eq_true (List.mem_filter.mp hb).2
      simpa [clock,hA,hB] using hh
    · intro e he
      have hM := (T.pathComponent_mem T.nodes r.val e).mp he
      obtain ⟨i,b,rfl,_⟩ := hOwn e hM.1
      erw [L.resourceType_born]
      exact hTyOff i
    · intro j
      exact hCap (Js.get j) (List.get_mem _ _)
  have hK : Fintype.card (L.chainRootType M) ≤ 2*M.card := by
    rw [Fintype.card_coe]
    exact (L.asResourceForest.chain_count_le_cutpoints M).trans (L.asResourceForest.cutpoints_card_le M)
  rw [← L.clock_coordinate_card M ty hTy,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _r : L.chainRootType M, Js.length*D := Finset.sum_le_sum fun r _ => hLen r
    _ = _ * (Js.length*D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hK

end
end JSP960.TrueFourCycle

