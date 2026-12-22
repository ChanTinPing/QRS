module

public import TrueFourCycleNativeOppositePortCoverage
@[expose] public section

/-! The first named step from an endpoint has the expected
direction even on a non-induced physical host. All subsequent
named steps follow the same ordinal direction. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival
noncomputable section
variable {L : ℕ}

theorem native_cone_first_named_step
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {o : O} (ho : o∈P.catalog c) (j : Fin L) (hKind : P.kind o=τ j)
    (hF : (P.data c).focus={coneSpoke v vs (if dir then 0 else Fin.last L)}) :
    (if dir then j.val=0 else j.val+1=L) ∧
    (P.data (P.next o)).focus={coneSpoke v vs (if dir then j.succ else j.castSucc),coneRim vs j} := by
  classical
  obtain ⟨e,he,heT⟩ := (P.sound c o ho).2.2
  have heq : e=coneSpoke v vs (if dir then 0 else Fin.last L) :=
    Finset.mem_singleton.mp (hF ▸ he)
  have hT : coneSpoke v vs (if dir then 0 else Fin.last L)∈faceEdges (τ j) :=
    heq ▸ (hKind ▸ mem_faceEdges.mpr heT)
  have hI := (coneSpoke_incident_gate_iff v vs hv _ _ j (hτ j)).mp hT
  have heq' : (if dir then (0 : Fin (L+1)) else Fin.last L)=(if dir then j.castSucc else j.succ) := by
    cases dir
    · rcases hI with h|h
      · have hV := congrArg Fin.val h
        simp at hV
        omega
      · exact h
    · rcases hI with h|h
      · exact h
      · have hV := congrArg Fin.val h
        simp at hV
  have hIndex : if dir then j.val=0 else j.val+1=L := by
    have hV := congrArg Fin.val heq'
    cases dir
    · simpa using hV.symm
    · simpa using hV.symm
  refine ⟨hIndex,?_⟩
  have hNe : coneSpoke v vs j.castSucc≠coneSpoke v vs j.succ := by
    intro h
    have hE := congrArg Fin.val (coneSpoke_injective v vs hv h)
    simp at hE
  have hNe₀ := coneSpoke_ne_coneRim v vs hv j.castSucc j
  have hNe₁ := coneSpoke_ne_coneRim v vs hv j.succ j
  rw [P.childFocus c o ho,hKind,hF,heq']
  change faceEdges (τ j) \ _ = _
  rw [coneFace_exact_edges v vs hv _ j (hτ j)]
  cases dir
  · ext f
    simp only [Bool.false_eq_true,ite_false,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h₀|h₁|h₂,hN⟩
      · exact Or.inl h₀
      · exact (hN h₁).elim
      · exact Or.inr h₂
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,hNe⟩
      · exact ⟨Or.inr (Or.inr rfl),hNe₁.symm⟩
  · ext f
    simp only [ite_true,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h₀|h₁|h₂,hN⟩
      · exact (hN h₀).elim
      · exact Or.inl h₁
      · exact Or.inr h₂
    · rintro (rfl|rfl)
      · exact ⟨Or.inr (Or.inl rfl),hNe.symm⟩
      · exact ⟨Or.inr (Or.inr rfl),hNe₀.symm⟩

end
end JSP960.TrueFourCycle

