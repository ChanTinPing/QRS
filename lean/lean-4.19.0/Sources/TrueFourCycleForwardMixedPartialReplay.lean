module

public import TrueFourCycleForwardTwoRawPaid
public import TrueFourCycleForwardPartialPayment
@[expose] public section

/-! Direct replay of just the retained paired assays. The two clock
worlds are allowed distinct clocks at the omitted pivot. Static
pruning is performed in each genuine world before passing to their
common off-core tape; the omitted tests have no reads. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def forwardMixedBan {m : ℕ} {os : List Offer} (pivot : Offer) (key : Fin m ↪ OfferType os) :
    Finset Offer := insert pivot (forwardNamedBan key)

set_option maxHeartbeats 1500000 in
theorem retained_mixed_forward_certified
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os)
    (root : Fin m → Call Root g os B)
    (r : OfferType os×Bool → ℝ) (hr : Function.Injective r)
    (world : Fin m → Bool) (skip : Finset (Fin m)) (k : ℕ)
    (hDepth : ∀ i,k+(root i).history.back.length≤B+1)
    (hParent : ∀ i,(physicalCall (root i)).parent=some (key i).val)
    (hPass : ∀ i,(timed (twoRawForwardGetter pivot r (world i)) catalog nextCall k
      (root i) (r (key i,false))).2=true)
    (hInvoke : ∀ i,i∉skip → ∀ c o,
      Action.invoke c o∈(timed (twoRawForwardGetter pivot r (world i)) catalog nextCall k
        (root i) (r (key i,false))).1 → o.2.val∉forwardMixedBan pivot key)
    (hRead : ∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,
      Action.read c o∈(timed (twoRawForwardGetter pivot r (world i)) catalog nextCall k
        (root i) (r (key i,false))).1 →
      Action.read d p∈(timed (twoRawForwardGetter pivot r (world j)) catalog nextCall k
        (root j) (r (key j,false))).1 →
      o.2.val=p.2.val → i=j ∧ c=d ∧ o=p) :
    let ban := forwardMixedBan pivot key
    let sub := trimOffers os ban
    let roots := fun i : Fin m => if i∈skip then []
      else catalog (reducedRoot ban (root i))
    certifiedFiber (Addr := fun _ : Fin m => Address Unit g sub B)
      (fun j (_ : Unit) =>
        (Eager.scanner (catalog ∘ nextCall) k (r (key j,false)) (roots j)).run
          (fun a => r (thinType ban a.2,false)))
      (fun p => p.2.2.val) () := by
  classical
  intro ban sub roots
  let get (i : Fin m) : Address Root g os B→ℝ := twoRawForwardGetter pivot r (world i)
  let block (i : Fin m) := (timed (get i) catalog nextCall k (root i) (r (key i,false))).1
  let old (i : Fin m) : List Offer := if i∈skip then [] else
    ((reads (block i)).filter (fun o => decide (o.2.val∉ban))).map (fun o => o.2.val)
  let new (i : Fin m) := (Eager.scanner (catalog ∘ nextCall) k (r (key i,false)) (roots i)).run
          (fun a => r (thinType ban a.2,false))
  have hTrim (i : Fin m) : ((new i).1.map (fun a => a.2.val)).Perm (old i) ∧ (new i).2=true := by
    by_cases hi : i∈skip
    · cases k <;> simp [new,old,roots,hi,Eager.scanner,Eager.eagerStep,Eager.readAll,Eager.tryChronological,Program.run]
    let c := root i
    let d := reducedRoot ban c
    have hJBan : (key i).val∈ban :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hP : (physicalCall c).parent=none ∨
        ∃ T∈ban,(physicalCall c).parent=some T := Or.inr ⟨(key i).val,hJBan,hParent i⟩
    have hMatch := fresh_root_matches_banned_parent ban c d
      (reducedRoot_focus ban c).symm hP (reducedRoot_parent ban c)
    let x (T : OfferType os) := r (T,world i && decide (T.val=pivot))
    have hx : Function.Injective x := fun _ _ he => congrArg Prod.fst (hr he)
    have hLi : (fun a : Address Unit g sub B => x (thinType ban a.2)) =
        (fun a => r (thinType ban a.2,false)) := by
      funext a
      have h := ((mem_trim_iff os ban a.2.val).mp (List.mem_toFinset.mp a.2.property)).2
      have hne : a.2.val≠pivot := fun he => h (he ▸ Finset.mem_insert_self _ _)
      change r (thinType ban a.2,world i && decide (a.2.val=pivot))=_
      simp [hne]
    have H := retained_assay_trim_reset hinit ban x hx k (r (key i,false)) c d hMatch
      (fun a o ho => hInvoke i hi a o ho)
    obtain ⟨hp,hb⟩ := H
    have hPerm := hp.map (Subtype.val : OfferType os→Offer)
    simp only [List.map_map,Function.comp_def] at hPerm
    change ((reads (timed (fun a : Address Unit g sub B => x (thinType ban a.2))
        catalog nextCall k d (r (key i,false))).1).map (fun a => a.2.val)).Perm
      (((reads (block i)).filter (fun o => decide (o.2.val∉ban))).map (fun o => o.2.val)) at hPerm
    have hB : (timed (fun a : Address Unit g sub B => x (thinType ban a.2)) catalog nextCall k d
      (r (key i,false))).2=(timed (get i) catalog nextCall k c (r (key i,false))).2 := hb
    rw [hLi] at hB hPerm
    have he := timed_reads (fun a : Address Unit g sub B => r (thinType ban a.2,false))
      catalog nextCall k d (r (key i,false))
    have hNew : new i=(Eager.scanner (catalog ∘ nextCall) k (r (key i,false)) (catalog d)).run
      (fun a => r (thinType ban a.2,false)) := by simp only [new,roots,ite_eq_right hi]; rfl
    rw [hNew,←he]
    exact ⟨by simpa only [old,ite_eq_right hi] using hPerm,hB.trans (hPass i)⟩
  have hBND (i : Fin m) : (block i).Nodup := by
    have h := timed_canonical_book_nodup (get i) k (r (key i,false)) [root i]
      (by simp) (by intro d hd; rw [List.mem_singleton.mp hd]; exact hDepth i)
    have hp : (timed (get i) catalog nextCall k (root i) (r (key i,false))).2=true := hPass i
    change (timed (get i) catalog nextCall k (root i) (r (key i,false))).1.Nodup
    simpa only [timedBook,hp,ite_true,List.append_nil] using h
  have hND (i : Fin m) : (old i).Nodup := by
    by_cases hi : i∈skip
    · simp [old,hi]
    have ha : ((reads (block i)).map (fun o => o.2.val)).Nodup := by
      apply physically_unique_reads _ (hBND i)
      intro c o d p ho hp he
      exact (hRead i hi i hi c o d p ho hp he).2
    rw [show old i=((reads (block i)).filter (fun o => decide (o.2.val∉ban))).map
      (fun o => o.2.val) by simp [old,hi]]
    exact ((List.filter_sublist).map (fun o : Address Root g os B => o.2.val)).nodup ha
  have hOldDis (i j : Fin m) (hne : i≠j) : (old i).Disjoint (old j) := by
    by_cases hi : i∈skip
    · simp [old,hi]
    by_cases hj : j∈skip
    · simp [old,hj]
    apply List.disjoint_left.mpr
    intro T hT hU
    simp only [old,ite_eq_right hi] at hT
    simp only [old,ite_eq_right hj] at hU
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hT
    obtain ⟨p,hp,hf⟩ := List.mem_map.mp hU
    obtain ⟨c,hc⟩ := mem_reads_iff.mp (List.mem_of_mem_filter ho)
    obtain ⟨d,hd⟩ := mem_reads_iff.mp (List.mem_of_mem_filter hp)
    exact hne (hRead i hi j hj c o d p hc hd (he.trans hf.symm)).1
  refine ⟨fun i => (hTrim i).2,fun i => (hTrim i).1.nodup_iff.mpr (hND i),?_⟩
  intro i j hne
  apply List.disjoint_left.mpr
  intro f hi hj
  exact List.disjoint_left.mp (hOldDis i j hne)
    ((hTrim i).1.mem_iff.mp hi) ((hTrim j).1.mem_iff.mp hj)

end
end JSP960.TrueFourCycle
