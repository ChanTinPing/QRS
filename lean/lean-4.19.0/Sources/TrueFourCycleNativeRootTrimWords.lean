module

public import TrueFourCycleNativeRootTrimFailed
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Perm.Subperm
@[expose] public section

/-! For a successful eager root, all earlier children were actually
visited. Under root-only pruning its remaining private read multiset
is a submultiset of the original one. This controls repeated types as
well as the survival bit. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V]

theorem successful_timedBatch_read_words
    (child : O→V→List (Action C O)×Bool) (c : C) (t : V) (ls : List (O×V))
    (h : (timedBatch child c t ls).2=true) :
    reads (timedBatch child c t ls).1 =
      ls.flatMap (fun p=>if p.2<t then reads (child p.1 p.2).1 else []) := by
  induction ls with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨o,v⟩ := x
    by_cases ht : v<t
    · have hb : (child o v).2=false := by
        cases hx : (child o v).2 <;>
          simp only [timedBatch,ht,ite_true,hx,ite_false,Bool.false_eq_true] at h ⊢
      have hh : (timedBatch child c t rest).2=true := by
        simpa only [timedBatch,ht,ite_true,hb,ite_false,Bool.false_eq_true] using h
      simp only [timedBatch,ht,ite_true,hb,ite_false,Bool.false_eq_true,
        reads_invoke,reads_append,List.flatMap_cons,ih hh]
    · have hh : (timedBatch child c t rest).2=true := by
        simpa only [timedBatch,ht,ite_false] using h
      simp only [timedBatch,ht,ite_false,List.flatMap_cons,ih hh,List.nil_append]

theorem successful_timed_root_read_multiset
    (get : O→V) (catalog : C→List O) (next : O→C) (k : ℕ) (c : C) (t : V)
    (h : (timed get catalog next (k+1) c t).2=true) :
    (reads (timed get catalog next (k+1) c t).1).Perm
      (catalog c ++ (catalog c).flatMap (fun o =>
        if get o<t then reads (timed get catalog next k (next o) (get o)).1 else [])) := by
  let f : O×V→List O := fun p => if p.2<t then
    reads (timed get catalog next k (next p.1) p.2).1 else []
  have H : (timedBatch (fun o u => timed get catalog next k (next o) u) c t (ordered get (catalog c))).2=true := h
  simp only [timed,reads_append,reads_readsMap,successful_timedBatch_read_words _ _ _ _ H]
  apply List.Perm.append_left
  have hRaw : (ordered get (catalog c)).Perm ((catalog c).map (fun o=>(o,get o))) :=
    List.mergeSort_perm _ _
  simpa only [List.flatMap_map,Function.comp_def,f] using hRaw.flatMap_right f

private theorem flatMap_sublist_same_indices {I X : Type*} (ls : List I) (f h : I→List X)
    (ha : ∀ i∈ls,f i <+ h i) :
    ls.flatMap f <+ ls.flatMap h := by
  induction ls with
  | nil => exact .slnil
  | cons i ls ih =>
    exact (ha i List.mem_cons_self).append (ih (fun j hj=>ha j (List.mem_cons_of_mem _ hj)))

theorem prune_failed_at_core_root_read_subperm
    {Root₁ Root₂ : Type*} {g : Graph} {os : List Offer} {B₁ B₂ : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (c : Call Root₁ g os B₁) (d : Call Root₂ g (trimOffers os ban) B₂)
    (hMatch : TrimMatch ban c d) (k : ℕ) (t : ℝ)
    (hGood : (timed (fun a=>p a.2) catalog nextCall (k+1) c t).2=true)
    (hSafe : ∀ o∈trimCatalog ban c, p o.2<t →
      ∀ a b,Action.invoke a b∈(timed (fun q=>p q.2) catalog nextCall k (nextCall o) (p o.2)).1 →
        b.2.val∉ban) :
    ((reads (timed (fun a=>p (thinType ban a.2)) catalog nextCall (k+1) d t).1).map
       (fun a=>thinType ban a.2)) <+~
    ((reads (timed (fun a=>p a.2) catalog nextCall (k+1) c t).1).map Prod.snd) := by
  classical
  let O₁ := Address Root₁ g os B₁
  let O₂ := Address Root₂ g (trimOffers os ban) B₂
  let p₁ (a : O₁) := p a.2
  let p₂ (a : O₂) := p (thinType ban a.2)
  let lift (a : O₂) : O₁ := (c,thinType ban a.2)
  let old (a : O₁) : List O₁ := if p₁ a<t then reads (timed p₁ catalog nextCall k (nextCall a) (p₁ a)).1 else []
  let kept (a : O₁) : List O₁ := (old a).filter (fun b=>decide (b.2.val∉ban))
  let new (a : O₂) : List O₂ := if p₂ a<t then reads (timed p₂ catalog nextCall k (nextCall a) (p₂ a)).1 else []
  have hNon (a : O₂) (ha : a∈catalog d) : lift a∈trimCatalog ban c := by
    have h := (trimCatalog_type_perm ban c d hMatch).mem_iff.mpr
      (List.mem_map_of_mem (f:=fun o=>thinType ban o.2) ha)
    obtain ⟨b,hb,hbT⟩ := List.mem_map.mp h
    have hBEq : b=lift a := Prod.ext (catalog_mem.mp (List.mem_of_mem_filter hb)).1 hbT
    exact hBEq ▸ hb
  have hCat : ((catalog d).map lift).Perm (trimCatalog ban c) := by
    have h := ((trimCatalog_type_perm ban c d hMatch).symm.map (fun T=>(c,T)))
    simp only [List.map_map,Function.comp_def] at h
    have hEq : (trimCatalog ban c).map (fun a=>(c,a.2))=trimCatalog ban c := by
      calc
        _ = (trimCatalog ban c).map id := by
          apply List.map_congr_left
          intro a ha
          exact Prod.ext (catalog_mem.mp (List.mem_of_mem_filter ha)).1.symm rfl
        _ = _ := List.map_id _
    rw [hEq] at h
    exact h
  have hLoc (a : O₂) (ha : a∈catalog d) :
      ((new a).map (fun a=>thinType ban a.2)).Perm
      ((kept (lift a)).map Prod.snd) := by
    by_cases ht : p₂ a<t
    · have hM := reduced_next_matches ban hinit c d hMatch (lift a) a (hNon a ha) ha rfl
      have h := (retained_assay_trim_reset hinit ban p hp k (p₂ a) (nextCall (lift a)) (nextCall a)
        hM (hSafe (lift a) (hNon a ha) ht)).1
      exact (by simpa only [new,kept,old,ht,ite_true,p₁,p₂,lift] using h)
    · simp only [new,kept,old,p₁,lift,←show p₂ a=p (thinType ban a.2) from rfl,ht,ite_false,
        List.filter_nil,List.map_nil,List.Perm.nil]
  have hNew := prune_failed_at_core_root_preserves_success hinit ban p hp c d hMatch k t hGood hSafe
  have hf₀ := (successful_timed_root_read_multiset p₁ catalog nextCall k c t hGood).map (fun a=>a.2)
  have hf₁ := (successful_timed_root_read_multiset p₂ catalog nextCall k d t hNew).map
    (fun a=>thinType ban a.2)
  have hCat' := hCat.map (fun a=>a.2)
  rw [List.map_map] at hCat'
  have hPart :
      (((catalog d).flatMap new).map (fun a=>thinType ban a.2)).Perm
      (((trimCatalog ban c).flatMap kept).map Prod.snd) := by
    simp only [List.map_flatMap]
    apply ((List.Perm.flatMap_left (catalog d) hLoc)).trans
    simpa only [List.flatMap_map] using hCat.flatMap_right (fun a=>(kept a).map Prod.snd)
  have hFinal : trimCatalog ban c ++ (trimCatalog ban c).flatMap kept <+
      catalog c ++ (catalog c).flatMap old :=
    List.filter_sublist.append ((flatMap_sublist_same_indices _ kept old (fun _ _=>List.filter_sublist)).trans
      (List.filter_sublist.flatMap old))
  change _ <+~ _
  apply (hf₁.trans (by simpa only [List.map_append,Function.comp_def,lift] using hCat'.append hPart)).subperm.trans
  simpa only [List.map_append] using (hFinal.map Prod.snd).subperm.trans hf₀.symm.subperm

end
end JSP960.TrueFourCycle


