module

public import CriticalQueryTrueResidualForestNativeEarPolygon
public import CriticalQueryTrueResidualForestCyclicExcursion
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

structure ForestEarBlock (V : Type*) where
  outside : List V
  reentry : V
  polygonTail : List V

def ForestEarBlock.word (e : ForestEarBlock V) := e.outside++e.reentry::e.polygonTail

def ForestEarBlock.valid (P : V→Prop) (e : ForestEarBlock V) : Prop :=
  e.outside≠[] ∧ (∀ x∈e.outside,¬P x) ∧ P e.reentry ∧ ∀ x∈e.polygonTail,P x

theorem forest_ear_block_decompose (P : V→Prop) (a : V) (l : List V)
    (hOut : ¬P a) (hLast : P ((a::l).getLast (by simp))) :
    ∃ E : List (ForestEarBlock V), E≠[] ∧
      (∀ e∈E,e.valid P) ∧ E.flatMap ForestEarBlock.word=a::l := by
  classical
  generalize hLen : l.length=n
  induction n using Nat.strong_induction_on generalizing a l with
  | ind n ih =>
    have hHit : ∃ x∈l,P x := by
      cases l with
      | nil => exact False.elim (hOut hLast)
      | cons z l =>
        use (z::l).getLast (by simp)
        refine ⟨List.getLast_mem _,?_⟩
        simpa only [List.getLast_cons (by simp : z::l≠[])] using hLast
    obtain ⟨outside,b,rest,hl,hb,hOutside⟩ := forest_first_hit_exists P l hHit
    by_cases hNext : ∃ x∈rest,¬P x
    · obtain ⟨mid,c,tail,hr,hc,hm⟩ := forest_first_hit_exists (fun x=>¬P x) rest hNext
      have ht : tail.length<n := by
        rw [hl,hr,List.length_append,List.length_cons,List.length_append,List.length_cons] at hLen
        omega
      have hL : P ((c::tail).getLast (by simp)) := by
        have he : a::l=(a::outside++b::mid)++(c::tail) := by simp [hl,hr]
        simpa only [he,List.getLast_append_of_right_ne_nil _ _ (by simp : c::tail≠[])] using hLast
      obtain ⟨E,hE,hValid,hWord⟩ := ih tail.length ht c tail hc hL rfl
      let F : ForestEarBlock V := ⟨a::outside,b,mid⟩
      refine ⟨F::E,List.cons_ne_nil _ _,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · refine ⟨List.cons_ne_nil _ _,?_,hb,?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · exact hOut
            · exact hOutside x hx
          · exact fun x hx=>not_not.mp (hm x hx)
        · exact hValid e he
      · simp [ForestEarBlock.word,F,hWord,hl,hr]
    · let F : ForestEarBlock V := ⟨a::outside,b,rest⟩
      refine ⟨[F],List.cons_ne_nil _ _,?_,?_⟩
      · intro e he
        have he' : e=F := by simpa using he
        subst e
        refine ⟨List.cons_ne_nil _ _,?_,hb,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hOut
          · exact hOutside x hx
        · exact fun x hx=>not_not.mp (fun h=>hNext ⟨x,hx,h⟩)
      · simp [ForestEarBlock.word,F,hl]

theorem forest_ear_word_filter_outside (P : V→Prop) [DecidablePred P]
    (E : List (ForestEarBlock V)) (hE : ∀ e∈E,e.valid P) :
    (E.flatMap ForestEarBlock.word).filter (fun x=>decide (¬P x))=E.flatMap ForestEarBlock.outside := by
  have hSingle (e : ForestEarBlock V) (he : e.valid P) :
      e.word.filter (fun x=>decide (¬P x))=e.outside := by
    unfold ForestEarBlock.word
    have hOut : e.outside.filter (fun x=>decide (¬P x))=e.outside :=
      List.filter_eq_self.mpr (fun x hx=>decide_eq_true (he.2.1 x hx))
    have hIn : (e.reentry::e.polygonTail).filter (fun x=>decide (¬P x))=[] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [he.2.2.1]
      · simp [he.2.2.2 x hx]
    rw [List.filter_append,hOut,hIn,List.append_nil]
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons,List.filter_append,hSingle e (hE e List.mem_cons_self),List.flatMap_cons]
    rw [ih (fun y hy=>hE y (List.mem_cons_of_mem _ hy))]

theorem forest_ear_outside_mass [DecidableEq V] (K : Finset V) (E : List (ForestEarBlock V))
    (hE : ∀ e∈E,e.valid (fun x=>x∈K))
    (hN : (E.flatMap ForestEarBlock.word).Nodup) (q : ℝ) :
    q^((E.flatMap ForestEarBlock.word).toFinset\K).card =
      (E.map (fun e=>q^e.outside.length)).prod := by
  let l := E.flatMap ForestEarBlock.word
  let B := fun x=>decide (x∉K)
  have he : l.toFinset\K=(l.filter B).toFinset := by
    ext x
    simp [B,mem_sdiff,and_comm]
  rw [he,List.toFinset_card_of_nodup (hN.filter _),forest_ear_word_filter_outside _ E hE]
  clear he l B
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons,List.prod_cons,List.flatMap_cons,List.length_append,pow_add]
    congr 1
    apply ih (fun y hy=>hE y (List.mem_cons_of_mem _ hy))
    exact (List.nodup_append.mp hN).2.1

#print axioms forest_ear_outside_mass
#print axioms forest_ear_block_decompose
end
end JSP960.CriticalQuery.FixedSample
