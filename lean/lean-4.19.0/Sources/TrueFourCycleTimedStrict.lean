module

public import TrueFourCycleTimedCore
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section
variable {K V : Type*} [DecidableEq V]

theorem privateTimedDeath_eq_sentinel_or_branch
    (v : V) (sentinel : ℝ) (P : Finset V)
    (ls : List (TimedSeparatedEvent K V)) (hv : v ∈ P) :
    privateTimedDeath v sentinel P ls = sentinel ∨
      ∃ F i t, (t,SeparatedCoreEvent.branch i F) ∈ ls ∧
        privateTimedDeath v sentinel P ls = t := by
  induction ls generalizing P with
  | nil => exact Or.inl rfl
  | cons e tail ih =>
    have hd : privateTimedDeath v sentinel P (e::tail) =
      if v ∈ privateTimedAdvance P e then privateTimedDeath v sentinel (privateTimedAdvance P e) tail
      else e.1 := rfl
    by_cases hV : v ∈ privateTimedAdvance P e
    · rw [hd,ite_eq_left hV]
      rcases ih _ hV with he|⟨F,i,t,he,hD⟩
      · exact Or.inl he
      · exact Or.inr ⟨F,i,t,List.mem_cons_of_mem _ he,hD⟩
    · rw [hd,ite_eq_right hV]
      rcases e with ⟨t,e⟩
      cases e with
      | branch i F => exact Or.inr ⟨F,i,t,List.mem_cons_self,rfl⟩
      | core F => exact (hV hv).elim

theorem privateTimedBefore_mem_iff_strict_death
    (v : V) (sentinel t : ℝ) (P : Finset V)
    (ls : List (TimedSeparatedEvent K V)) (hSentinel : t < sentinel)
    (hSort : ls.Pairwise (fun a b => a.1 < b.1)) (hv : v ∈ P)
    (hNoTie : ∀ S i u, (u,SeparatedCoreEvent.branch i S) ∈ ls → u ≠ t) :
    v ∈ privateTimedBefore P ls t ↔ t < privateTimedDeath v sentinel P ls := by
  rw [privateTimedBefore_mem_iff_death v sentinel t P ls hSentinel.le hSort]
  simp only [hv,true_and]
  refine ⟨fun h => lt_of_le_of_ne h ?_,fun h => h.le⟩
  intro he
  rcases privateTimedDeath_eq_sentinel_or_branch v sentinel P ls hv with hD|⟨F,i,u,hu,hD⟩
  · exact hSentinel.ne (he.trans hD)
  · exact hNoTie F i u hu (hD.symm.trans he.symm)

end
end JSP960.TrueFourCycle
