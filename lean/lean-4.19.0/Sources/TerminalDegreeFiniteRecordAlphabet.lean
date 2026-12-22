module

public import TerminalDegreeSharedRecordAtom
public import BookSingleSurvivalCatalog
@[expose] public section

/-! A real aborted or completed record has a finite alphabet.
The length is at most the number of physical clock keys because the
checker never reads a known key twice, including within a trial. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookSingleSurvival Catalog
noncomputable section
variable {E K O V T : Type*} [DecidableEq K]

theorem degree_censored_log_avoids_seen
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) (h : List (O×V)) :
    ∀ q∈(degreeLogEval physical key reject x S h p).1,physical q.1∉S := by
  classical
  induction p generalizing S h with
  | stop v => simp [degreeLogEval]
  | ask o k ih =>
    by_cases hh : physical o∈S ∨ reject h o=true
    · simp [degreeLogEval,hh]
    · simp only [degreeLogEval,ite_eq_right hh,List.mem_cons]
      intro q hq
      rcases hq with rfl|hq
      · exact fun h=>hh (Or.inl h)
      · exact fun h=>ih _ _ _ q hq (mem_insert_of_mem h)

theorem degree_censored_log_nodup_physical
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) (h : List (O×V)) :
    ((degreeLogEval physical key reject x S h p).1.map (fun q=>physical q.1)).Nodup := by
  classical
  induction p generalizing S h with
  | stop v => simp [degreeLogEval]
  | ask o k ih =>
    by_cases hh : physical o∈S ∨ reject h o=true
    · simp [degreeLogEval,hh]
    · simp only [degreeLogEval,ite_eq_right hh,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _ _ _⟩
      intro hv
      obtain ⟨y,hy,hy'⟩:=List.mem_map.mp hv
      exact degree_censored_log_avoids_seen physical key reject x (k (x (key o)))
        (insert (physical o) S) ((o,x (key o))::h) y hy (hy'.symm ▸ mem_insert_self _ _)

theorem degree_censored_log_nodup_keys
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) (h : List (O×V))
    (hC : ∀ o q,key o=key q→physical o=physical q) :
    ((degreeLogEval physical key reject x S h p).1.map (fun q=>key q.1)).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hh
  have hi : i.val<((degreeLogEval physical key reject x S h p).1.map (fun q=>physical q.1)).length :=
    by simpa using i.2
  have hj : j.val<((degreeLogEval physical key reject x S h p).1.map (fun q=>physical q.1)).length :=
    by simpa using j.2
  have hEq : ((degreeLogEval physical key reject x S h p).1.map (fun q=>physical q.1)).get ⟨i.val,hi⟩ =
      ((degreeLogEval physical key reject x S h p).1.map (fun q=>physical q.1)).get ⟨j.val,hj⟩ := by
    simp only [List.get_eq_getElem,List.getElem_map] at hh ⊢
    exact hC _ _ hh
  have hfin := (List.nodup_iff_injective_get.mp
    (degree_censored_log_nodup_physical physical key reject x p S h)) hEq
  have hv := congrArg Fin.val hfin
  exact Fin.ext hv

theorem degree_censored_log_length [Fintype E]
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) (h : List (O×V))
    (hC : ∀ o q,key o=key q→physical o=physical q) :
    (degreeLogEval physical key reject x S h p).1.length≤Fintype.card E := by
  classical
  let a := (degreeLogEval physical key reject x S h p).1.map (fun q=>key q.1)
  have hn : a.Nodup := degree_censored_log_nodup_keys physical key reject x p S h hC
  have h := card_le_univ a.toFinset
  rw [List.toFinset_card_of_nodup hn,List.length_map] at h
  exact h

abbrev DegreeFiniteRecord (O V T : Type*) (C : ℕ) := History (O×V) C × Option T

def degreeBoundedLog [Fintype E]
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (x : E→V)
    (p : Program O V T) (S : Finset K) (h : List (O×V))
    (hC : ∀ o q,key o=key q→physical o=physical q) :
    DegreeFiniteRecord O V T (Fintype.card E) :=
  ((⟨(degreeLogEval physical key reject x S h p).1,
      degree_censored_log_length physical key reject x p S h hC⟩),
      (degreeLogEval physical key reject x S h p).2)

def degreeDropLogBound {C : ℕ} (r : DegreeFiniteRecord O V T C) : DegreeRecord O V T :=
  (r.1.back,r.2)

theorem degree_drop_log_bound_injective {C : ℕ} :
    Function.Injective (degreeDropLogBound (O:=O) (V:=V) (T:=T) (C:=C)) := by
  rintro ⟨⟨a,ha⟩,u⟩ ⟨⟨b,hb⟩,v⟩ h
  have hA : a=b := congrArg Prod.fst h
  have hu : u=v := congrArg Prod.snd h
  subst a u
  rfl

#print axioms degree_censored_log_length
end
end JSP960.TerminalDegreeAdaptive
