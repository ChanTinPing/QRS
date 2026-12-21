module

public import TrueFourCycleNativeConeGateRoute
public import Mathlib.Data.Finset.Option
@[expose] public section

/-! Move a charged physical port one step back along each genuine
named-gate route. Removing the last parent in every route drops
at most one distinct gate per history. The remaining paired
ports have distinct rims; only oppositely directed adjacent
ports can share a spoke. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped List BigOperators
noncomputable section

theorem reachable_gates_missing_incoming_card_le
    {J A : Type*} [Fintype J] [DecidableEq A] (jobs : J→List A) :
    let groups := Finset.univ.biUnion (fun j=> (jobs j).toFinset)
    let paid := Finset.univ.biUnion (fun j=> (jobs j).dropLast.toFinset)
    (groups\paid).card≤Fintype.card J := by
  classical
  intro groups paid
  let ends := Finset.univ.biUnion (fun j=>(jobs j).getLast?.toFinset)
  have hSub : groups\paid⊆ends := by
    intro a ha
    obtain ⟨ha,hNo⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ha
    have hList : a∈jobs j := List.mem_toFinset.mp hj
    have hN : jobs j≠[] := fun h=>by simp [h] at hList
    have hEq := List.dropLast_append_getLast hN
    have hM : a∈(jobs j).dropLast++[(jobs j).getLast hN] := hEq.symm ▸ hList
    rcases List.mem_append.mp hM with hD|hE
    · exact (hNo (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hD⟩)).elim
    · have he := List.mem_singleton.mp hE
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ _,?_⟩
      rw [Option.mem_toFinset,he]
      change (jobs j).getLast?=some ((jobs j).getLast hN)
      exact List.getLast?_eq_some_iff.mpr ⟨_,hEq.symm⟩
  apply (Finset.card_le_card hSub).trans
  have hc (j : J) : ((jobs j).getLast?.toFinset).card≤1 := by
    cases h : (jobs j).getLast? <;> simp
  exact (Finset.card_biUnion_le).trans
    (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hc j))

variable {L : ℕ}

def coneChargeSpoke (dir : Bool) : Fin L→Fin (L+1) :=
  fun i=>if dir then i.succ else i.castSucc

def coneIncomingCharge (v : ℕ) (vs : Fin (L+1)↪ℕ) (dir : Bool) (i : Fin L) : Finset Edge :=
  {coneSpoke v vs (coneChargeSpoke dir i),coneRim vs i}

theorem distinct_cone_incoming_charges_intersect_only_at_turn
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : Fin L→Bool) (i j : Fin L) (hij : i.val<j.val) :
    ¬Disjoint (coneIncomingCharge v vs (dir i) i) (coneIncomingCharge v vs (dir j) j) ↔
      dir i=true ∧ dir j=false ∧ j.val=i.val+1 := by
  classical
  have hne : i≠j := fun h=>hij.ne (congrArg Fin.val h)
  have hSp : ¬Disjoint (coneIncomingCharge v vs (dir i) i) (coneIncomingCharge v vs (dir j) j) ↔
      coneChargeSpoke (dir i) i=coneChargeSpoke (dir j) j := by
    rw [Finset.not_disjoint_iff]
    constructor
    · rintro ⟨e,he,hf⟩
      simp only [coneIncomingCharge,Finset.mem_insert,Finset.mem_singleton] at he hf
      rcases he with he|he <;> rcases hf with hf|hf
      · exact coneSpoke_injective v vs hv (he.symm.trans hf)
      · exact (coneSpoke_ne_coneRim v vs hv _ _ (he.symm.trans hf)).elim
      · exact (coneSpoke_ne_coneRim v vs hv _ _ (hf.symm.trans he)).elim
      · exact (hne (coneRim_injective vs (he.symm.trans hf))).elim
    · intro h
      exact ⟨coneSpoke v vs (coneChargeSpoke (dir i) i),by simp [coneIncomingCharge],
        by rw [h]; simp [coneIncomingCharge]⟩
  rw [hSp]
  constructor
  · intro hh
    have he := congrArg Fin.val hh
    cases hi : dir i <;> cases hj : dir j <;>
      simp [coneChargeSpoke,hi,hj] at he ⊢ <;> omega
  · rintro ⟨hi,hj,hEq⟩
    apply Fin.ext
    simp [coneChargeSpoke,hi,hj,hEq]

/-- Remove just the high index of every true-to-false change. No
pair of retained physical incoming ports shares even one lane. -/
def coneSeamDrop {L : ℕ} (S : Finset (Fin L)) (dir : Fin L→Bool) : Finset (Fin L) := by
  classical
  exact S.filter (fun j=>∃ i∈S,dir i=true ∧ dir j=false ∧ j.val=i.val+1)

theorem retained_cone_incoming_charges_pairwise_disjoint
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (S : Finset (Fin L)) (dir : Fin L→Bool) :
    ∀ ⦃i⦄, i∈S\coneSeamDrop S dir → ∀ ⦃j⦄,j∈S\coneSeamDrop S dir → i≠j →
      Disjoint (coneIncomingCharge v vs (dir i) i) (coneIncomingCharge v vs (dir j) j) := by
  classical
  have linear (i j : Fin L) (hi : i∈S\coneSeamDrop S dir) (hj : j∈S\coneSeamDrop S dir)
      (hlt : i.val<j.val) :
      Disjoint (coneIncomingCharge v vs (dir i) i) (coneIncomingCharge v vs (dir j) j) := by
    by_contra hc
    have hh := (distinct_cone_incoming_charges_intersect_only_at_turn v vs hv dir i j hlt).mp hc
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hj).1,i,(Finset.mem_sdiff.mp hi).1,hh⟩)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne (show i.val≠j.val from fun e=>hne (Fin.ext e)) with h|h
  · exact linear i j hi hj h
  · exact (linear j i hj hi h).symm

end
end JSP960.TrueFourCycle

