module

public import TrueFourCycleNativeAnswerStopLaw
@[expose] public section

/-! Resolve a single repeated raw type into its logical coordinates.
If all actual plus/minus read sets use at most one logical owner for
that type, sequentially changing its coordinates changes each probe
only at the same owner. The two active braces therefore have no
spurious within-type cross term on the clean sector. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Replay
open scoped BigOperators
noncomputable section

variable {O T V A : Type*} {d : ℕ}

def markedTypeHybrid (keys : Fin d↪O) (left right : O→V) (cut : ℕ) (o : O) : V := by
  classical
  exact if ∃ i : Fin d,keys i=o ∧ i.val<cut then right o else left o

theorem marked_type_hybrid_at_owner
    (keys : Fin d↪O) (left right : O→V) (j : Fin d) (cut : ℕ) :
    markedTypeHybrid keys left right cut (keys j) =
      if j.val<cut then right (keys j) else left (keys j) := by
  classical
  unfold markedTypeHybrid
  have h : (∃ i : Fin d,keys i=keys j ∧ i.val<cut)↔j.val<cut := by
    constructor
    · rintro ⟨i,hi,hc⟩
      exact keys.injective hi ▸ hc
    · exact fun hj=>⟨j,rfl,hj⟩
  simp

theorem marked_type_hybrid_off_block
    (keys : Fin d↪O) (left right : O→V) (cut : ℕ) (kind : O→T) (type : T)
    (hKeys : ∀ i,kind (keys i)=type) (o : O) (ho : kind o≠type) :
    markedTypeHybrid keys left right cut o=left o := by
  classical
  unfold markedTypeHybrid
  refine ite_eq_right ?_
  rintro ⟨i,hi,_⟩
  exact ho (hi ▸ hKeys i)

theorem clean_type_single_owner_intermediate_runs
    (P : Program O V A) (kind : O→T) (type : T)
    (keys : Fin d↪O) (j : Fin d) (left right : O→V)
    (hKeys : ∀ i,kind (keys i)=type)
    (hAgree : ∀ o,kind o≠type→left o=right o)
    (hOwn : ∀ q∈(P.run left).1++(P.run right).1,kind q=type→q=keys j)
    (k : ℕ) :
    P.run (markedTypeHybrid keys left right k)=
      if j.val<k then P.run right else P.run left := by
  classical
  by_cases hJ : j.val<k
  · rw [ite_eq_left hJ]
    symm
    apply run_congr_of_reads
    intro q hq
    by_cases hT : kind q=type
    · rw [hOwn q (List.mem_append_right _ hq) hT,marked_type_hybrid_at_owner,ite_eq_left hJ]
    · rw [marked_type_hybrid_off_block keys left right k kind type hKeys q hT,hAgree q hT]
  · rw [ite_eq_right hJ]
    symm
    apply run_congr_of_reads
    intro q hq
    by_cases hT : kind q=type
    · rw [hOwn q (List.mem_append_left _ hq) hT,marked_type_hybrid_at_owner,ite_eq_right hJ]
    · rw [marked_type_hybrid_off_block keys left right k kind type hKeys q hT]

def withinTypeSignedFlip (P : Program O V A) (score : A→ℝ)
    (keys : Fin d↪O) (left right : O→V) (i : Fin d) : ℝ :=
  score (P.run (markedTypeHybrid keys left right (i.val+1))).2-
  score (P.run (markedTypeHybrid keys left right i.val)).2

theorem clean_type_single_owner_flip
    (P : Program O V A) (score : A→ℝ) (kind : O→T) (type : T)
    (keys : Fin d↪O) (j : Fin d) (left right : O→V)
    (hKeys : ∀ i,kind (keys i)=type)
    (hAgree : ∀ o,kind o≠type→left o=right o)
    (hOwn : ∀ q∈(P.run left).1++(P.run right).1,kind q=type→q=keys j)
    (i : Fin d) :
    withinTypeSignedFlip P score keys left right i =
      if i=j then score (P.run right).2-score (P.run left).2 else 0 := by
  classical
  unfold withinTypeSignedFlip
  rw [clean_type_single_owner_intermediate_runs P kind type keys j left right hKeys hAgree hOwn,
    clean_type_single_owner_intermediate_runs P kind type keys j left right hKeys hAgree hOwn]
  by_cases hi : i=j
  · subst i
    simp
  · have hne : i.val≠j.val := fun h=>hi (Fin.ext h)
    rcases lt_trichotomy i.val j.val with hL|he|hR
    · have hJ₀ : ¬ (j.val < i.val) := by omega
      have hJ₁ : ¬ (j.val < i.val+1) := by omega
      simp [hi,hJ₀,hJ₁]
    · exact (hne he).elim
    · have hJ₁ : j.val < i.val+1 := by omega
      simp [hi,hR,hJ₁]

theorem clean_shared_owner_product_of_two_active_flips {A' : Type*}
    (P : Program O V A) (Q : Program O V A') (Pscore : A→ℝ) (Qscore : A'→ℝ)
    (kind : O→T) (type : T) (keys : Fin d↪O) (j : Fin d)
    (a b c d' : O→V)
    (hKeys : ∀ i,kind (keys i)=type)
    (hAB : ∀ o,kind o≠type→a o=b o) (hCD : ∀ o,kind o≠type→c o=d' o)
    (hPO : ∀ q∈(P.run a).1++(P.run b).1,kind q=type→q=keys j)
    (hQO : ∀ q∈(Q.run c).1++(Q.run d').1,kind q=type→q=keys j)
    (passive : Fin d→ℝ) :
    (∑ i,withinTypeSignedFlip P Pscore keys a b i*
       withinTypeSignedFlip Q Qscore keys c d' i*passive i)=
      (Pscore (P.run b).2-Pscore (P.run a).2)*(Qscore (Q.run d').2-Qscore (Q.run c).2)*
        passive j := by
  classical
  simp_rw [clean_type_single_owner_flip P Pscore kind type keys j a b hKeys hAB hPO,
    clean_type_single_owner_flip Q Qscore kind type keys j c d' hKeys hCD hQO]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Converse used by the clean matching: if an intermediate
logical scan is clean, collapse its unread coordinates to the
matching common-type endpoint without changing its trace or answer. -/
theorem clean_type_intermediate_trace_collapses_to_endpoint
    (P : Program O V A) (kind : O→T) (type : T)
    (keys : Fin d↪O) (j : Fin d) (left right : O→V)
    (hKeys : ∀ i,kind (keys i)=type)
    (hAgree : ∀ o,kind o≠type→left o=right o) (k : ℕ)
    (hOwn : ∀ q∈(P.run (markedTypeHybrid keys left right k)).1,kind q=type→q=keys j) :
    P.run (markedTypeHybrid keys left right k)=
      if j.val<k then P.run right else P.run left := by
  classical
  by_cases hJ : j.val<k
  · rw [ite_eq_left hJ]
    apply run_congr_of_reads
    intro q hq
    by_cases hT : kind q=type
    · rw [hOwn q hq hT,marked_type_hybrid_at_owner,ite_eq_left hJ]
    · rw [marked_type_hybrid_off_block keys left right k kind type hKeys q hT,hAgree q hT]
  · rw [ite_eq_right hJ]
    apply run_congr_of_reads
    intro q hq
    by_cases hT : kind q=type
    · rw [hOwn q hq hT,marked_type_hybrid_at_owner,ite_eq_right hJ]
    · rw [marked_type_hybrid_off_block keys left right k kind type hKeys q hT]

end
end JSP960.TrueFourCycle

