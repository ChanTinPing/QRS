module

public import TrueFourCycleNativeRecordedConeInterval
public import TrueFourCycleNativeConeOldNewBudget
@[expose] public section

/-! Every touched port of one directed prefix lies on a single
maximal finite witnessed gate interval. It is enough to pick one
longest route; the port inventory is determined by ordinal distance
from the actual starting caller, not by noncanonical call labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem recorded_cone_indices
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (r : C) (i : Fin L)
    (hp : (P.data r).parent=some (τ i))
    (hf : (P.data r).focus⊆coneIncomingCharge v vs dir i)
    {c : C} {ls : List (Fin L×O)} (hR : recordedConeRoute P τ xs r ls c) :
    (i::ls.map Prod.fst).IsChain (fun a b=>if dir then b.val=a.val+1 else a.val=b.val+1) ∧
    ∀ k (hk : k<ls.length),
      if dir then (ls[k]).1.val=i.val+k+1 else (ls[k]).1.val+k+1=i.val := by
  have hA := hR.actual hCh
  cases dir
  · have h := actual_cone_gate_route_backward P v vs hv τ hτ r i ls hp hf hA
    refine ⟨h,?_⟩
    intro k hk
    have hI := descending_cone_route_index i (ls.map Prod.fst) h k (by simpa using hk)
    rw [List.getElem_map] at hI
    exact hI
  · have h := actual_cone_gate_route_forward P v vs hv τ hτ r i ls hp hf hA
    refine ⟨h,?_⟩
    intro k hk
    have hI := ascending_cone_route_index i (ls.map Prod.fst) h k (by simpa using hk)
    rw [List.getElem_map] at hI
    exact hI

set_option maxHeartbeats 1700000 in
theorem actual_directed_prefix_has_maximal_witnessed_port_interval
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (hCh : Chronology P seen xs) (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (r : C) (i : Fin L)
    (hp : (P.data r).parent=some (τ i))
    (hf : (P.data r).focus⊆coneIncomingCharge v vs dir i) :
    ∃ c ls, recordedConeRoute P τ xs r ls c ∧
      (i::ls.map Prod.fst).IsChain (fun a b=>if dir then b.val=a.val+1 else a.val=b.val+1) ∧
      ∀ a,oldTouchedConePort P seed ({r} : Set C) xs a →
        ∃ j∈i::ls.map Prod.fst,a∈coneIncomingCharge v vs dir j := by
  classical
  let Good (m : ℕ) := ∃ c ls,recordedConeRoute P τ xs r ls c ∧ ls.length=m
  have hZero : Good 0 := ⟨r,[],rfl,rfl⟩
  let M := Nat.findGreatest Good L
  obtain ⟨c,ls,hR,hSize⟩ : Good M := Nat.findGreatest_spec (by omega : 0≤L) hZero
  obtain ⟨hChain,hIdx⟩ := recorded_cone_indices P dir v vs hv τ hτ hCh r i hp hf hR
  refine ⟨c,ls,hR,hChain,?_⟩
  rintro a ⟨d,hd,ha⟩
  have hInit : ∀ c∈({r} : Set C),∃ j,(P.data c).parent=some (τ j) ∧
      (P.data c).focus⊆coneIncomingCharge v vs dir j := by
    intro c hc
    have he : c=r := hc
    subst c
    exact ⟨i,hp,hf⟩
  obtain ⟨j₀,j,c₀,hc₀,hP₀,hPd,hFd,_⟩ :=
    actual_named_prefix_directional_stage P dir v vs hv τ hτ
      (coneIncomingCharge v vs dir) (fun _=>rfl) hCh hCore hInit hd
  have hec : c₀=r := hc₀
  subst c₀
  have ej₀ : j₀=i := coneNamedOffer_injective v vs hv τ hτ (Option.some.inj (hP₀.symm.trans hp))
  obtain ⟨r',hr',j₁,j',ls',hR',hP₁,hPd',hSz,_⟩ :=
    actual_named_prefix_reports_complete_stage_interval P dir v vs hv τ hτ hCh hCore hInit hd
  have her : r'=r := hr'
  subst r'
  have ej₁ : j₁=i := coneNamedOffer_injective v vs hv τ hτ (Option.some.inj (hP₁.symm.trans hp))
  have ej' : j'=j := coneNamedOffer_injective v vs hv τ hτ (Option.some.inj (hPd'.symm.trans hPd))
  subst j₀
  subst j₁
  subst j'
  have hBound : ls'.length≤L := by cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hSz <;> omega
  have hSize' : ls'.length≤ls.length := hSize ▸ Nat.le_findGreatest hBound (show Good ls'.length from ⟨d,ls',hR',rfl⟩)
  refine ⟨j,?_,hFd ha⟩
  by_cases hz : ls'.length=0
  · have he : j=i := by
      apply Fin.ext
      cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hSz <;> omega
    simp [he]
  · have hk : ls'.length-1<ls.length := by omega
    have hK := hIdx (ls'.length-1) hk
    have hJ : (ls[ls'.length-1]).1=j := by
      apply Fin.ext
      cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hK hSz <;> omega
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨ls[ls'.length-1],List.getElem_mem hk,hJ⟩

end
end JSP960.TrueFourCycle

