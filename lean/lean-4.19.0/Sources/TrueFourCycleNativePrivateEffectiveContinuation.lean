module

public import TrueFourCycleNativeScopedAnnotated
public import TrueFourCycleNativePrivateLogicalCatalog
@[expose] public section

/-! A true effective continuation keeps the original catalogue at
the named core, and excludes named factors *permanently* after it
enters any private occurrence lane. This is an actual finite
scanner with explicit independent scoped coordinates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def logicalEffectiveCatalog (ban : Finset Offer) (c : Call Root g os B) :
    List (Address Root g os B) := by
  classical
  exact if ordinaryPrivateTail ban c.history.back=[] then catalog c
    else (catalog c).filter (fun o=>decide (o.2.val∉ban))

theorem earliestLogicalFace_along_private_child
    (ban : Finset Offer) (o : Address Root g os B) (ho : o.2.val∉ban)
    (hB : o.1.history.back.length<B) (T : OfferType os) :
    earliestLogicalFace ban (nextCall o,T)=earliestLogicalFace ban o := by
  have hO : (nextCall o).history.back=o.2::o.1.history.back := History.push_back_of_lt _ _ hB
  change ((match (ordinaryPrivateTail ban (nextCall o).history.back).getLast? with
    | none => T.val | some U => U.val) = _)
  rw [hO,ordinaryPrivateTail,dite_eq_right ho]
  unfold earliestLogicalFace
  cases hW : ordinaryPrivateTail ban o.1.history.back with
  | nil =>
    simp only [List.getLast?_singleton,List.getLast?_nil]
    rfl
  | cons a as =>
    rw [List.getLast?_cons_cons]
    cases hX : (a::as).getLast? with
    | none => simp at hX
    | some _ => rfl

theorem logicalSeedPort_along_private_child
    (seed : Finset Edge) (ban : Finset Offer) (o : Address Root g os B) (ho : o.2.val∉ban)
    (hB : o.1.history.back.length<B) (T : OfferType os) :
    logicalSeedPort seed ban (nextCall o,T)=logicalSeedPort seed ban o := by
  classical
  unfold logicalSeedPort
  rw [earliestLogicalFace_along_private_child ban o ho hB T]

theorem private_effective_catalog_membership
    (ban : Finset Offer) (e : HostEdge g)
    (c : Call Root g os B) (hC : c.history.back.head?=c.parent)
    (hOutside : ordinaryPrivateTail ban c.history.back≠[])
    (T : OfferType os) (hT : T.val∉ban) :
    logicalPrivateAddress ban e (c,T) hT∈catalog (logicalPrivateReroot ban e c) ↔
      (c,T)∈logicalEffectiveCatalog ban c := by
  have hFront : ∀ f : HostEdge g,f.val∈T.val.edges →
      (f.val∈(physicalCall c).focus ↔ f.val∈physicalFocus (logicalPrivateReroot ban e c).focus) := by
    rw [logicalPrivateReroot_focus_after_start ban e c hOutside]
    simp [physicalCall]
  rw [logicalPrivateAddress_catalog_iff ban e (c,T) hT hC hFront]
  simp [logicalEffectiveCatalog,hOutside,hT]

theorem private_full_depth_child_receiver
    (ban : Finset Offer) (e : HostEdge g) (c : Call Root g os B) (T : OfferType os)
    (hT : T.val∉ban) (hLen : c.history.back.length<B)
    (hOutside : ordinaryPrivateTail ban c.history.back≠[]) :
    logicalPrivateReroot ban e (nextCall (c,T))=nextCall (logicalPrivateAddress ban e (c,T) hT) := by
  apply logicalPrivateReroot_nextCall ban e (c,T) hT hLen
  change ∀ f : HostEdge g,f.val∈T.val.edges →
    (f.val∈(physicalCall c).focus ↔ f.val∈physicalFocus (logicalPrivateReroot ban e c).focus)
  rw [logicalPrivateReroot_focus_after_start ban e c hOutside]
  simp [physicalCall]

theorem scoped_private_clock_when_port_known
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (o : Address Root g os B) (ho : o.2.val∉ban)
    (hPort : logicalSeedPort seed ban o=some e) (r : Rep) :
    predictableScopedReplayClock seed ban o r=(.inr (e,logicalPrivateAddress ban e o ho),r) := by
  simp [predictableScopedReplayClock,ho,hPort]

theorem timed_succ_bit_iff_all_earlier_reject {C O : Type*}
    (p : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (c : C) (t : ℝ) :
    (timed p cat next (k+1) c t).2=true ↔
      ∀ o∈cat c,p o<t → (timed p cat next k (next o) (p o)).2=false := by
  rw [show (timed p cat next (k+1) c t).2 =
      ((scanner (cat∘next) (k+1) t (cat c)).run p).2 from
      congrArg Prod.snd (timed_reads p cat next (k+1) c t),scanner_succ_survives_iff]
  apply forall_congr'
  intro o
  rw [show (timed p cat next k (next o) (p o)).2 =
      ((scanner (cat∘next) k (p o) ((cat∘next) o)).run p).2 from
      congrArg Prod.snd (timed_reads p cat next k (next o) (p o))]

set_option maxHeartbeats 2800000 in
theorem logical_effective_outside_is_private_occurrence_scanner
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (x : ScopeKeys g os B ban Rep→ℝ) (rep : Offer→Rep)
    (k : ℕ) (c : Call Root g os B) (t : ℝ)
    (hCapacity : k+c.history.back.length≤B) (hHead : c.history.back.head?=c.parent)
    (hOutside : ordinaryPrivateTail ban c.history.back≠[])
    (hPort : ∀ a : OfferType os,logicalSeedPort seed ban (c,a)=some e) :
    (timed (fun a=>x (predictableScopedReplayClock seed ban a (rep a.2.val)))
        (logicalEffectiveCatalog ban) nextCall k c t).2 =
      (timed (fun a=>x (.inr (e,a),rep a.2.val)) catalog nextCall k
        (logicalPrivateReroot ban e c) t).2 := by
  classical
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    let get (a : Address Root g os B) := x (predictableScopedReplayClock seed ban a (rep a.2.val))
    let priv (a : Address Unit g (trimOffers os ban) B) := x (.inr (e,a),rep a.2.val)
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let r := logicalPrivateReroot ban e c
    have hLen : c.history.back.length<B := by omega
    have hChild (u : OfferType os) (hu : u.val∉ban) :
        let o := (c,u)
        let a := logicalPrivateAddress ban e o hu
        get o=priv a ∧
          (timed get cat nextCall k (nextCall o) (get o)).2 =
            (timed priv catalog nextCall k (nextCall a) (priv a)).2 := by
      intro o a
      have hTime : get o=priv a :=
        congrArg x (scoped_private_clock_when_port_known seed ban e o hu (hPort u) (rep u.val))
      have hNext := private_full_depth_child_receiver ban e c u hu hLen hOutside
      have hPush : (nextCall o).history.back=u::c.history.back := History.push_back_of_lt _ _ hLen
      have hHd : (nextCall o).history.back.head?=(nextCall o).parent := by
        rw [hPush,List.head?_cons]; rfl
      have hCap : k+(nextCall o).history.back.length≤B := by rw [hPush,List.length_cons]; omega
      have hNew := ordinaryPrivateTail_offcore_next_nonempty ban o hu (by omega)
      have hPr (z : OfferType os) : logicalSeedPort seed ban (nextCall o,z)=some e :=
        (logicalSeedPort_along_private_child seed ban o hu hLen z).trans (hPort u)
      refine ⟨hTime,?_⟩
      have hRec := ih (nextCall o) (get o) hCap hHd hNew hPr
      change (timed get cat nextCall k (nextCall o) (get o)).2 =
        (timed priv catalog nextCall k (logicalPrivateReroot ban e (nextCall o)) (get o)).2 at hRec
      rw [show logicalPrivateReroot ban e (nextCall o)=nextCall a from hNext] at hRec
      simpa only [hTime] using hRec
    change (timed get cat nextCall (k+1) c t).2=(timed priv catalog nextCall (k+1) r t).2
    apply Bool.eq_iff_iff.mpr
    rw [timed_succ_bit_iff_all_earlier_reject,timed_succ_bit_iff_all_earlier_reject]
    constructor
    · intro h a ha ht
      have hC : a.1=r := (catalog_mem.mp ha).1
      let u := thinType ban a.2
      have hu : u.val∉ban := ((mem_trim_iff os ban a.2.val).mp (List.mem_toFinset.mp a.2.property)).2
      have hE : logicalPrivateAddress ban e (c,u) hu=a := Prod.ext hC.symm (Subtype.ext rfl)
      have ho := (private_effective_catalog_membership ban e c hHead hOutside u hu).mp (hE.symm ▸ ha)
      have hX := hChild u hu
      dsimp only at hX
      rw [hE] at hX
      exact hX.2.symm.trans (h _ ho (hX.1.symm ▸ ht))
    · intro h o ho ht
      have ho' : o∈catalog c ∧ o.2.val∉ban := by
        simpa [cat,logicalEffectiveCatalog,hOutside] using ho
      have hC := (catalog_mem.mp ho'.1).1
      rcases o with ⟨d,u⟩
      change d=c at hC
      subst d
      have hu : u.val∉ban := ho'.2
      have ha := (private_effective_catalog_membership ban e c hHead hOutside u hu).mpr ho
      have hX := hChild u hu
      exact hX.2.trans (h _ ha (hX.1 ▸ ht))

end
end JSP960.TrueFourCycle

