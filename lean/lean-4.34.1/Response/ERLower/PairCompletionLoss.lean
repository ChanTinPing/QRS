module

public import Response.ERLower.PairCompletion
@[expose] public section

/-! The same assignment extends across a uniform one-pool completion,
paying at most one conflict for each newly exposed pair. -/
open Finset Real Equiv Response.ER Response.ER.Probe Response.ER.Profile
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {m h k : ℕ}

def oldPairConflicts (w : PairWord V m) (P : ObservedPairs m h) (σ : V → Fin k) : Finset (Finset (Slots m)) :=
  P.val.filter (fun s => ∃ c : Fin k,∀ x∈s,σ (w x)=c)

theorem prefix_index_card (m h : ℕ) :
    ((univ : Finset (Fin m)).filter (fun i => i.val<m-h)).card=m-h := by
  have hMap : (univ : Finset (Fin m)).filter (fun i => i.val<m-h) =
      (univ : Finset (Fin (m-h))).map (Fin.castLEEmb (Nat.sub_le m h)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨x,rfl⟩
      exact x.isLt
  rw [hMap,card_map,card_univ,Fintype.card_fin]

theorem pairImage_injective (e : Perm (Slots m)) :
    Function.Injective (fun i : Fin m => ({e (i,false),e (i,true)} : Finset (Slots m))) := by
  intro i j hEq
  change ({e (i,false),e (i,true)} : Finset (Slots m))={e (j,false),e (j,true)} at hEq
  have hm : e (i,false)∈({e (j,false),e (j,true)} : Finset (Slots m)) := by rw [← hEq]; simp
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with hh|hh
  · exact congrArg Prod.fst (e.injective hh)
  · exact congrArg Prod.fst (e.injective hh)

theorem completion_conflict_cost (w : PairWord V m) (P : ObservedPairs m h)
    (e : PairCompletions P) (σ : V → Fin k) :
    (Delay.conflicts (read (w ∘ e.val)) σ).card≤(oldPairConflicts w P σ).card+h := by
  let T : Finset (Fin m) := univ.filter (fun i => i.val<m-h)
  let C := Delay.conflicts (read (w ∘ e.val)) σ
  let F := fun i : Fin m => ({e.val (i,false),e.val (i,true)} : Finset (Slots m))
  have hC : C ⊆ (C∩T)∪Tᶜ := by
    intro i hi
    by_cases ht : i∈T <;> simp [hi,ht]
  have hT : T.card=m-h := prefix_index_card m h
  have hCmp : Tᶜ.card≤h := by
    rw [card_compl,Fintype.card_fin,hT]
    omega
  have hMap : (C∩T).image F ⊆ oldPairConflicts w P σ := by
    intro edge he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hp : prefixPairs h e.val=P.val := congrArg Subtype.val e.property
    have hF : F i∈P.val := by
      rw [← hp]
      exact mem_image.mpr ⟨i,(mem_inter.mp hi).2,rfl⟩
    have hc : σ (w (e.val (i,false)))=σ (w (e.val (i,true))) :=
      (mem_filter.mp (mem_inter.mp hi).1).2
    apply mem_filter.mpr
    refine ⟨hF,⟨σ (w (e.val (i,false))),?_⟩⟩
    intro x hx
    rcases (mem_insert.mp hx) with rfl|hx
    · rfl
    · rw [mem_singleton.mp hx,← hc]
  have hs : (C∩T).card ≤ (oldPairConflicts w P σ).card := by
    rw [← card_image_of_injective _ (pairImage_injective e.val)]
    exact card_le_card hMap
  exact (card_le_card hC).trans ((card_union_le _ _).trans (Nat.add_le_add hs hCmp))

end Response.ERLower

#print axioms Response.ERLower.completion_conflict_cost
