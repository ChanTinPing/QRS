module

public import CriticalQueryTrueResidualSimplePathsSynchronizedChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

def p3PhysicalParent (ts : List (ℕ×ℕ×ℕ)) (a b : ℕ) : Prop :=
  ∃ w∈ts,w.1=a ∧ (w.2.1=b ∨ w.2.2=b)

theorem list_chain'_imp_members_nodup {V : Type*} {r s : V→V→Prop} {xs : List V}
    (hc : xs.IsChain r) (hn : xs.Nodup)
    (h : ∀ a∈xs,∀ b∈xs,a≠b → r a b → s a b) : xs.IsChain s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hOne,hTail⟩:=List.isChain_cons.mp hc
    obtain ⟨hDiff,hRest⟩:=List.nodup_cons.mp hn
    apply List.isChain_cons.mpr
    refine ⟨?_,ih hTail hRest (fun a ha b hb=>h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro y hy
    have hy' : y∈xs := List.mem_of_mem_head? hy
    exact h x List.mem_cons_self y (List.mem_cons_of_mem _ hy')
      (fun e=>hDiff (e.symm ▸ hy')) (hOne _ hy)

variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

/-- Convert the genuine ancestral links, now with synchronized
face and birth labels, to parent reachability inside the actual
causal reordering of the two selected spines. -/
theorem p3_physical_spine_reach
    (hi : ∀ T∈os,Eligible g T) (P : TrialSpine plan fuel get)
    (hReg : Regular (physicalCall P.start)) (hN : (trialsTrace plan fuel get).Nodup)
    (born : Address Root g os L→ℕ)
    (hI : Set.InjOn born (↑P.addresses.toFinset : Set (Address Root g os L)))
    (hBorn : ∀ o∈P.addresses,BornOver o (born o))
    (ts : List (ℕ×ℕ×ℕ))
    (hSync : ∀ o∈P.addresses,∃ w∈ts,born o=w.1 ∧ faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ))
    (last : Address Root g os L) (hLast : P.addresses.getLast?=some last) :
    ∀ o∈P.addresses,ReflTransGen (p3PhysicalParent ts) (born last) (born o) := by
  have hC := path_actual_ancestor_face_chain hi P.start get fuel P.limit P.path P.conditions hReg born hBorn
  have hC' : P.addresses.IsChain (fun a b=>p3PhysicalParent ts (born b) (born a)) := by
    apply list_chain'_imp_members_nodup hC (P.addresses_nodup hN)
    intro a ha b hb hne hab
    obtain ⟨w,hw,he,hface⟩:=hSync b hb
    have hBirth : born a≠w.1 := fun h=>
      hne (hI (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) (h.trans he.symm))
    erw [hface] at hab
    simp only [mem_insert,mem_singleton,hBirth,false_or] at hab
    exact ⟨w,hw,he.symm,hab.imp Eq.symm Eq.symm⟩
  have hB : (P.addresses.map born).IsChain (fun a b=>p3PhysicalParent ts b a) :=
    (List.isChain_map born).mpr hC'
  have hl : (P.addresses.map born).getLast?=some (born last) := by simp [List.getLast?_map,hLast]
  exact fun o ho=>path_reverse_chain_old_from_last _ _ hB _ hl _ (List.mem_map.mpr ⟨o,ho,rfl⟩)

end
end JSP960.TerminalDegreeAdaptive.ManySpines

