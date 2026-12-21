module

public import TrueFourCycleNativeConeDirectedGate
public import TrueFourCycleNativeCoreExactSplit
@[expose] public section

/-! Executable order in the preplanted cone: every available next
named gate has the actual candidate in the true roster, and there
is no second candidate with a different index. The endpoints have
no additional named gate beyond the end of the declared path. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival
noncomputable section
variable {L : ℕ} {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem coneNamedOffer_injective (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ}) :
    Function.Injective τ := by
  intro i j he
  have hi : coneRim vs i∈faceEdges (τ i) := (coneRim_incident_gate_iff v vs hv (τ i) i i (hτ i)).mpr rfl
  exact (coneRim_incident_gate_iff v vs hv (τ j) i j (hτ j)).mp (he ▸ hi)

theorem actual_named_forward_catalog_iff
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (c : Call Root g os B) (prev next : Fin L)
    (hP : (physicalCall c).parent=some (τ prev).val)
    (hF : (physicalCall c).focus={coneSpoke v vs prev.succ,coneRim vs prev}) :
    (c,τ next)∈catalog c ↔ next.val=prev.val+1 := by
  constructor
  · intro ho
    exact (native_cone_next_gate_forward (actualPresentation Root g os B hinit) v vs hv
      (fun j=>(τ j).val) hτ ho prev next hP rfl (by rw [show
        ((actualPresentation Root g os B hinit).data c).focus=(physicalCall c).focus from rfl,hF])).1
  · intro hNext
    apply catalog_mem.mpr
    refine ⟨rfl,?_⟩
    change some (τ next).val≠(physicalCall c).parent ∧
      ∃ e∈(physicalCall c).focus,e∈(τ next).val.edges
    rw [hP,hF]
    refine ⟨?_,coneSpoke v vs prev.succ,by simp,?_⟩
    · intro he
      have hh := (coneNamedOffer_injective v vs hv (fun j=>(τ j).val) hτ) (Option.some.inj he)
      have hh' := congrArg Fin.val hh
      omega
    · apply mem_faceEdges.mp
      apply (coneSpoke_incident_gate_iff v vs hv (τ next).val prev.succ next (hτ next)).mpr
      exact Or.inl (Fin.ext (show prev.val+1=next.val from hNext.symm))

theorem actual_named_backward_catalog_iff
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (c : Call Root g os B) (prev next : Fin L)
    (hP : (physicalCall c).parent=some (τ prev).val)
    (hF : (physicalCall c).focus={coneSpoke v vs prev.castSucc,coneRim vs prev}) :
    (c,τ next)∈catalog c ↔ prev.val=next.val+1 := by
  constructor
  · intro ho
    exact (native_cone_next_gate_backward (actualPresentation Root g os B hinit) v vs hv
      (fun j=>(τ j).val) hτ ho prev next hP rfl (by rw [show
        ((actualPresentation Root g os B hinit).data c).focus=(physicalCall c).focus from rfl,hF])).1
  · intro hNext
    apply catalog_mem.mpr
    refine ⟨rfl,?_⟩
    change some (τ next).val≠(physicalCall c).parent ∧
      ∃ e∈(physicalCall c).focus,e∈(τ next).val.edges
    rw [hP,hF]
    refine ⟨?_,coneSpoke v vs prev.castSucc,by simp,?_⟩
    · intro he
      have hh := (coneNamedOffer_injective v vs hv (fun j=>(τ j).val) hτ) (Option.some.inj he)
      have hh' := congrArg Fin.val hh
      omega
    · apply mem_faceEdges.mp
      apply (coneSpoke_incident_gate_iff v vs hv (τ next).val prev.castSucc next (hτ next)).mpr
      exact Or.inr (Fin.ext (show prev.val=next.val+1 from hNext))

end
end JSP960.TrueFourCycle

