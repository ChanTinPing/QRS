module

public import TrueFourCycleForwardPivotGate
public import BookJointSurvivalReset
@[expose] public section

/-! Physical invocation ledger transport across a catalogue reset.
Unlike comparing eager read bags, this keeps the *ordered* fresh-label
birth history and hence the actual extra-resource snapshot. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookJointSurvival.InvocationProgram
noncomputable section

theorem visit_eq_of_same_focus_and_kind
    {O C O' C' : Type*} {g : Graph} {os os' : List Offer}
    (P : Presentation O C g os) (Q : Presentation O' C' g os')
    (c : C) (d : C') (o : O) (p : O')
    (hFocus : (P.data c).focus=(Q.data d).focus) (hKind : P.kind o=Q.kind p) :
    visit P c o=visit Q d p := by
  unfold visit
  rw [hFocus,hKind]

def invocationCode {O C Z : Type*} (stamp : C→O→Z) (xs : List (Action C O)) : List Z :=
  (invocations xs).map (fun p => stamp p.1 p.2)

theorem timedBatch_invocation_relabeled
    {O₁ O₂ C₁ C₂ K Z V : Type*} [LinearOrder V]
    (p : K→V) (k : O₁→K) (l : O₂→K) (c : C₁) (d : C₂) (t : V)
    (stamp₁ : C₁→O₁→Z) (stamp₂ : C₂→O₂→Z)
    (A : O₁→V→List (Action C₁ O₁) × Bool) (B : O₂→V→List (Action C₂ O₂) × Bool)
    (xs : List (O₁×V)) (ys : List (O₂×V))
    (hK : xs.map (fun q => k q.1)=ys.map (fun q => l q.1))
    (hX : ∀ q∈xs,q.2=p (k q.1)) (hY : ∀ q∈ys,q.2=p (l q.1))
    (hHead : ∀ a∈xs,∀ b∈ys,k a.1=l b.1 → stamp₁ c a.1=stamp₂ d b.1)
    (hChild : ∀ a∈xs,∀ b∈ys,k a.1=l b.1 →
      invocationCode stamp₁ (A a.1 a.2).1=invocationCode stamp₂ (B b.1 b.2).1 ∧
      (A a.1 a.2).2=(B b.1 b.2).2) :
    invocationCode stamp₁ (timedBatch A c t xs).1=invocationCode stamp₂ (timedBatch B d t ys).1 ∧
      (timedBatch A c t xs).2=(timedBatch B d t ys).2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons b ys => simp at hK
  | cons q xs ih =>
    cases ys with
    | nil => simp at hK
    | cons r ys =>
      rcases q with ⟨a,v⟩
      rcases r with ⟨b,w⟩
      obtain ⟨he,htail⟩ := List.cons.inj hK
      have hHd := hHead (a,v) List.mem_cons_self (b,w) List.mem_cons_self he
      have hyp := hChild (a,v) List.mem_cons_self (b,w) List.mem_cons_self he
      have hvw : v=w := (hX (a,v) List.mem_cons_self).trans
        ((congrArg p he).trans (hY (b,w) List.mem_cons_self).symm)
      subst w
      have hr := ih ys htail
        (fun q hq => hX q (List.mem_cons_of_mem _ hq))
        (fun q hq => hY q (List.mem_cons_of_mem _ hq))
        (fun q hq r hr hh => hHead q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr) hh)
        (fun q hq r hr hh => hChild q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr) hh)
      have hFaces : (invocations (A a v).1).map (fun q => stamp₁ q.1 q.2)=
          (invocations (B b v).1).map (fun q => stamp₂ q.1 q.2) := hyp.1
      have hTail : (invocations (timedBatch A c t xs).1).map (fun q => stamp₁ q.1 q.2)=
          (invocations (timedBatch B d t ys).1).map (fun q => stamp₂ q.1 q.2) := hr.1
      by_cases hv : v<t
      · cases ha : (A a v).2
        · have hb : (B b v).2=false := hyp.2.symm.trans ha
          simp only [invocationCode,timedBatch,hv,ite_true,ha,hb,Bool.false_eq_true,ite_false,
            invocations_invoke,invocations_append,List.map_append,List.map_cons,hFaces,hTail,hr.2]
          exact ⟨congrArg (fun s => s::_) hHd,trivial⟩
        · have hb : (B b v).2=true := hyp.2.symm.trans ha
          simp only [invocationCode,timedBatch,hv,ite_true,ha,hb,invocations_invoke,List.map_cons,hFaces]
          exact ⟨congrArg (fun s => s::_) hHd,trivial⟩
      · simpa only [timedBatch,hv,ite_false] using hr

theorem timed_invocation_relabeled
    {O₁ O₂ C₁ C₂ K Z V : Type*} [LinearOrder V]
    (prio : K→V) (hPrio : Function.Injective prio) (k : O₁→K) (l : O₂→K)
    (cat₁ : C₁→List O₁) (cat₂ : C₂→List O₂) (next₁ : O₁→C₁) (next₂ : O₂→C₂)
    (Match : C₁→C₂→Prop)
    (stamp₁ : C₁→O₁→Z) (stamp₂ : C₂→O₂→Z)
    (hCat : ∀ c d,Match c d → ((cat₁ c).map k).Perm ((cat₂ d).map l))
    (hLocal : ∀ c d,Match c d → ∀ a∈cat₁ c,∀ b∈cat₂ d,k a=l b →
      stamp₁ c a=stamp₂ d b ∧ Match (next₁ a) (next₂ b))
    (fuel : ℕ) (c : C₁) (d : C₂) (hMatch : Match c d) (t : V) :
    invocationCode stamp₁ (timed (prio ∘ k) cat₁ next₁ fuel c t).1 =
      invocationCode stamp₂ (timed (prio ∘ l) cat₂ next₂ fuel d t).1 ∧
    (timed (prio ∘ k) cat₁ next₁ fuel c t).2=(timed (prio ∘ l) cat₂ next₂ fuel d t).2 := by
  induction fuel generalizing c d t with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    let xs := ordered (prio ∘ k) (cat₁ c)
    let ys := ordered (prio ∘ l) (cat₂ d)
    let A := fun o v => timed (prio ∘ k) cat₁ next₁ j (next₁ o) v
    let B := fun o v => timed (prio ∘ l) cat₂ next₂ j (next₂ o) v
    have hx (a : O₁×V) (ha : a∈xs) : a.2=prio (k a.1) := ordered_mem_value _ _ _ ha
    have hy (b : O₂×V) (hb : b∈ys) : b.2=prio (l b.1) := ordered_mem_value _ _ _ hb
    have hEq := ordered_kind_eq prio hPrio k l (cat₁ c) (cat₂ d) (hCat c d hMatch)
    have hSub (a : O₁×V) (ha : a∈xs) (b : O₂×V) (hb : b∈ys) (h : k a.1=l b.1) :=
      hLocal c d hMatch a.1 (fst_mem_of_ordered ha) b.1 (fst_mem_of_ordered hb) h
    have h := timedBatch_invocation_relabeled prio k l c d t stamp₁ stamp₂ A B xs ys hEq hx hy
      (fun a ha b hb h => (hSub a ha b hb h).1)
      (fun a ha b hb h => by
        have hTime : a.2=b.2 := (hx a ha).trans ((congrArg prio h).trans (hy b hb).symm)
        rw [←hTime]
        exact ih (next₁ a.1) (next₂ b.1) (hSub a ha b hb h).2 a.2)
    simpa only [invocationCode,timed,invocations_append,invocations_readsMap,List.nil_append]
      using h

noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem timed_trim_birth_ledger
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (ban : Finset Offer) (hinit : ∀ T∈os,Eligible g T)
    (prio : OfferType os→ℝ) (hPrio : Function.Injective prio)
    (c : Call Root₁ g os B₁) (d : Call Root₂ g (trimOffers os ban) B₂)
    (hm : TrimMatch ban c d) (n : ℕ) (t : ℝ) :
    let P := actualPresentation Root₁ g os B₁ hinit
    let Q := actualPresentation Root₂ g (trimOffers os ban) B₂
      (fun T hMem => hinit T ((mem_trim_iff os ban T).mp hMem).1)
    let A := timed (fun o => prio o.2) (trimCatalog ban) nextCall n c t
    let B := timed (fun o => prio (thinType ban o.2)) catalog nextCall n d t
    timelineVisits P A.1=timelineVisits Q B.1 ∧ A.2=B.2 := by
  intro P Q A B
  exact timed_invocation_relabeled prio hPrio Prod.snd (fun o : Address Root₂ g (trimOffers os ban) B₂ => thinType ban o.2)
    (trimCatalog ban) catalog nextCall nextCall (TrimMatch ban) (visit P) (visit Q)
    (trimCatalog_type_perm ban)
    (fun c d h a ha b hb hK =>
      ⟨visit_eq_of_same_focus_and_kind P Q c d a b h.1 (congrArg Subtype.val hK),
        reduced_next_matches ban hinit c d h a b ha hb hK⟩)
    n c d hm t

theorem equal_birth_ledger_exact_extra_snapshot
    {O C O' C' : Type*} {g : Graph} {os os' : List Offer}
    (P : Presentation O C g os) (Q : Presentation O' C' g os')
    (A : List (Action C O)) (B : List (Action C' O'))
    (seed : Finset Edge) (seen : Finset ℕ)
    (hVisit : timelineVisits P A=timelineVisits Q B) :
    extraSnapshot P seed seen A=extraSnapshot Q seed seen B := by
  unfold extraSnapshot
  rw [advance_eq_seenAfter,advance_eq_seenAfter]
  change within (seenAfter seen (timelineVisits P A)) g.toFinset \
      (seed∪listedBirthEdges (firstIntroductions seen (timelineVisits P A))) =
    within (seenAfter seen (timelineVisits Q B)) g.toFinset \
      (seed∪listedBirthEdges (firstIntroductions seen (timelineVisits Q B)))
  rw [hVisit]

end
end JSP960.TrueFourCycle
