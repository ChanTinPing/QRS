module

public import TrueFourCycleNativeNamedPathReplay
public import TrueFourCycleNativeConeNamedRoster
@[expose] public section

/-! The clean recursion is instantiated by the actual internal callers
in either orientation of a complete open cone. No oracle for the next
candidate or for its two-resource child call is assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {L : ℕ} {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def directionalConeCall (dir : Bool) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (τ : Fin L→OfferType os) :
    Set (Call Root g os B) :=
  {c | ∃ i, (physicalCall c).parent=some (τ i).val ∧
    (physicalCall c).focus={coneSpoke v vs (if dir then i.succ else i.castSucc),coneRim vs i}}

theorem actual_directional_cone_catalog
    (hinit : ∀ T∈os,Eligible g T) (dir : Bool)
    (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (ban : Finset Offer) (hB : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (c : Call Root g os B) (hc : c∈directionalConeCall dir v vs τ) :
    (∀ a b, a∈catalog c → a.2.val∈ban → b∈catalog c → b.2.val∈ban → a=b) ∧
    (∀ o∈catalog c, o.2.val∈ban → nextCall o∈directionalConeCall dir v vs τ) := by
  obtain ⟨i,hPar,hFocus⟩ := hc
  let P := actualPresentation Root g os B hinit
  have hStep (o : Address Root g os B) (ho : o∈catalog c) (hb : o.2.val∈ban) :
      ∃ j, o=(c,τ j) ∧ (physicalCall (nextCall o)).parent=some (τ j).val ∧
        (if dir then j.val=i.val+1 else i.val=j.val+1) ∧
        (physicalCall (nextCall o)).focus={coneSpoke v vs (if dir then j.succ else j.castSucc),coneRim vs j} := by
    obtain ⟨j,hj⟩ := (hB o.2.val (List.mem_toFinset.mp o.2.property)).mp hb
    have eqO : o=(c,τ j) := Prod.ext (catalog_mem.mp ho).1 (Subtype.ext hj.symm)
    refine ⟨j,eqO,?_,?_⟩
    · exact (P.childParent c o ho).trans (congrArg some hj.symm)
    · cases dir
      · have hPorts := native_cone_next_gate_backward P v vs hv (fun j=>(τ j).val) hτ ho i j
          hPar hj.symm (by change (physicalCall c).focus ⊆ _; rw [hFocus]; simp)
        exact hPorts
      · have hPorts := native_cone_next_gate_forward P v vs hv (fun j=>(τ j).val) hτ ho i j
          hPar hj.symm (by change (physicalCall c).focus ⊆ _; rw [hFocus]; simp)
        exact hPorts
  constructor
  · intro a b ha hba hb hbb
    obtain ⟨j,ej,_,hj,_⟩ := hStep a ha hba
    obtain ⟨k,ek,_,hk,_⟩ := hStep b hb hbb
    have hEq : j=k := by
      apply Fin.ext
      cases dir <;> simp only [Bool.false_eq_true,↓reduceIte] at hj hk <;> omega
    simp only [ej,ek,hEq]
  · intro o ho hbo
    obtain ⟨j,_,hp,_,hf⟩ := hStep o ho hbo
    exact ⟨j,hp,hf⟩

def actualConeCoreCandidate (ban : Finset Offer) (c : Call Root g os B)
    (o : Address Root g os B) : Prop := o∈catalog c ∧ o.2.val∈ban

noncomputable def actualConeCoreGate (ban : Finset Offer) (c : Call Root g os B) :
    Option (Address Root g os B) := by
  classical
  exact if h : ∃ o, actualConeCoreCandidate ban c o then some (Classical.choose h) else none

theorem actual_cone_gate_selector
    (ban : Finset Offer) (c : Call Root g os B)
    (hUnique : ∀ a b, a∈catalog c → a.2.val∈ban → b∈catalog c → b.2.val∈ban → a=b)
    (o : Address Root g os B) :
    actualConeCoreCandidate ban c o ↔ actualConeCoreGate ban c=some o := by
  classical
  unfold actualConeCoreGate
  split
  · rename_i h
    obtain ⟨hCat,hBan⟩ := Classical.choose_spec h
    constructor
    · rintro ⟨ha,hba⟩
      exact congrArg some (hUnique _ _ hCat hBan ha hba)
    · intro h
      rw [←Option.some.inj h]
      exact Classical.choose_spec _
  · rename_i h
    exact iff_of_false (fun ho=>h ⟨o,ho⟩) (by simp)

set_option maxHeartbeats 1800000 in
theorem actual_clean_directional_cone_replay
    {B' : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (seen : Finset ℕ) (seed : Finset Edge)
    (full : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (hCh : Chronology (actualPresentation Root g os B hinit) seen full)
    (hCa : Causal (actualPresentation Root g os B hinit).next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hR : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen full=∅)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (hBanInternal : ∀ T∈ban,faceEdges T⊆seed)
    (dir : Bool) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hRoster : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (k : ℕ) (t : ℝ) (c : Call Root g os B) (hc : c∈directionalConeCall dir v vs τ)
    (hBlock : (timed (fun a=>p a.2) catalog nextCall k c t).1 ⊆full) :
    (timed (fun a=>p a.2) catalog nextCall k c t).2 =
      actualNamedPathReplay (B':=B') p ban (actualConeCoreGate ban) k c t := by
  apply actual_clean_named_path_replay hinit seen seed full roots hCh hCa hCanon hAll hR hZero
    p hp ban hBan hBanInternal (directionalConeCall dir v vs τ) (actualConeCoreGate ban) _ _ k t c hc hBlock
  · intro d hd o
    exact actual_cone_gate_selector ban d
      (actual_directional_cone_catalog hinit dir v vs hv τ hτ ban hRoster d hd).1 o
  · intro d hd o ho
    obtain ⟨hU,hC⟩ := actual_directional_cone_catalog hinit dir v vs hv τ hτ ban hRoster d hd
    obtain ⟨hCat,hB⟩ := (actual_cone_gate_selector ban d hU o).mpr ho
    exact hC o hCat hB

end
end JSP960.TrueFourCycle

