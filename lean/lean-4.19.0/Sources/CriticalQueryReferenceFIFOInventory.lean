module

public import CriticalQueryReferenceFIFOConcrete
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
variable {V : Type*} [DecidableEq V]

def RefFIFOInventory (s : RefFIFOState V) : Prop :=
  (∀ v∈s.queue,v∈s.found) ∧
    (∀ v vs,s.scan=some (v,vs)→v∈s.found) ∧
    ∀ v∈s.found,v∈s.processed ∨ v∈s.queue ∨ ∃ vs,s.scan=some (v,vs)

omit [DecidableEq V] in
theorem refFIFO_start_inventory : RefFIFOInventory (refFIFOStart : RefFIFOState V) := by
  simp [RefFIFOInventory,refFIFOStart]

set_option maxHeartbeats 2350000 in
theorem refFIFOUpdate_inventory (R : Finset V) (roots : List V) (cap : ℕ)
    (s : RefFIFOState V) (b : Bool) (h : RefFIFOInventory s) :
    RefFIFOInventory (refFIFOUpdate R roots cap s b) := by
  obtain ⟨hQueue,hScan,hFound⟩ := h
  by_cases hCap : s.found.card≥cap
  · simpa [refFIFOUpdate,hCap,RefFIFOInventory] using And.intro hQueue (And.intro hScan hFound)
  cases hS : s.scan with
  | none =>
    cases hQ : s.queue with
    | nil =>
      cases hR : roots.find? (fun v => decide (v∈R∧v∉s.found)) with
      | none => simpa only [refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOInventory] using
          And.intro hQueue (And.intro hScan hFound)
      | some v =>
        simp only [refFIFOUpdate,hCap,ite_false,hS,hQ,hR,RefFIFOInventory]
        change (∀ u∈([v]:List V),u∈insert v s.found) ∧ (∀ u vs,none=some (u,vs)→u∈insert v s.found) ∧ _
        refine ⟨by simp,by simp,?_⟩
        intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact Or.inr (Or.inl (by simp))
        · have H := hFound u hu
          simp [hS,hQ] at H
          exact Or.inl H
    | cons v Q =>
      simp only [refFIFOUpdate,hCap,ite_false,hS,hQ,RefFIFOInventory]
      refine ⟨fun u hu => hQueue u (by rw [hQ]; exact List.mem_cons_of_mem _ hu),?_,?_⟩
      · intro u us he
        have hv : u=v := (congrArg Prod.fst (Option.some.inj he)).symm
        subst u
        exact hQueue v (by simp [hQ])
      · intro u hu
        rcases hFound u hu with hP|hQ'|⟨us,hs⟩
        · exact Or.inl hP
        · rw [hQ,List.mem_cons] at hQ'
          rcases hQ' with rfl|hm
          · exact Or.inr (Or.inr ⟨_,rfl⟩)
          · exact Or.inr (Or.inl hm)
        · simp [hS] at hs
  | some z =>
    obtain ⟨v,L⟩ := z
    cases L with
    | nil =>
      simp only [refFIFOUpdate,hCap,ite_false,hS,RefFIFOInventory]
      refine ⟨hQueue,by simp,?_⟩
      intro u hu
      rcases hFound u hu with hP|hQ|⟨us,hs⟩
      · exact Or.inl (mem_insert_of_mem hP)
      · exact Or.inr (Or.inl hQ)
      · rw [hS] at hs
        have hv : u=v := (congrArg Prod.fst (Option.some.inj hs)).symm
        subst u
        exact Or.inl (mem_insert_self ..)
    | cons w L =>
      simp only [refFIFOUpdate,hCap,ite_false,hS]
      split
      · refine ⟨?_,?_,?_⟩
        · intro u hu
          rw [List.mem_append,List.mem_singleton] at hu
          exact hu.elim (fun hq => mem_insert_of_mem (hQueue u hq)) (fun he => he ▸ mem_insert_self ..)
        · intro u us hh
          have hv : u=v := (congrArg Prod.fst (Option.some.inj hh)).symm
          subst u
          exact mem_insert_of_mem (hScan v _ hS)
        · intro u hu
          rcases mem_insert.mp hu with rfl|hu
          · exact Or.inr (Or.inl (by simp))
          · rcases hFound u hu with hP|hQ|⟨us,hs⟩
            · exact Or.inl hP
            · exact Or.inr (Or.inl (List.mem_append_left _ hQ))
            · rw [hS] at hs
              have hv : u=v := (congrArg Prod.fst (Option.some.inj hs)).symm
              subst u
              exact Or.inr (Or.inr ⟨_,rfl⟩)
      · refine ⟨hQueue,?_,?_⟩
        · intro u us hh
          have hv : u=v := (congrArg Prod.fst (Option.some.inj hh)).symm
          subst u
          exact hScan v _ hS
        · intro u hu
          rcases hFound u hu with hP|hQ|⟨us,hs⟩
          · exact Or.inl hP
          · exact Or.inr (Or.inl hQ)
          · rw [hS] at hs
            have hv : u=v := (congrArg Prod.fst (Option.some.inj hs)).symm
            subst u
            exact Or.inr (Or.inr ⟨_,rfl⟩)

theorem referenceFIFO_run_inventory (R : Finset V) (roots : List V) (cap n : ℕ)
    (x : Finset V→Bool) (s : RefFIFOState V) (h : RefFIFOInventory s) :
    RefFIFOInventory ((referenceFIFO R roots cap).run x n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (refFIFOUpdate_inventory R roots cap s _ h)

end JSP960.CriticalQuery.Reference
