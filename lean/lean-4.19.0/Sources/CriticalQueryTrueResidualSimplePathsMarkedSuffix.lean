module

public import CriticalQueryTrueResidualSimplePathsPhysicalStage
public import CriticalQueryTrueResidualSimplePathsEndpoints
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
variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

/-- Every retained birth of the true two-arm chart connects to a genuine
endpoint of the extra without going outside the retained suffix. -/
theorem p3_two_spine_suffix_connects_marks
    (hi : ∀ T∈os,Eligible g T) (P Q : TrialSpine plan fuel get)
    (hPReg : Regular (physicalCall P.start)) (hQReg : Regular (physicalCall Q.start))
    (hN : (trialsTrace plan fuel get).Nodup)
    (born : Address Root g os L→ℕ)
    (hI : ∀ a∈addresses P Q, ∀ b∈addresses P Q, born a=born b → a=b)
    (hBorn : ∀ o∈addresses P Q,BornOver o (born o))
    (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ)) (hD : degreeDagTriples U ts)
    (hInventory : ∀ y,y∈ts.map Prod.fst → ∃ o∈addresses P Q,born o=y)
    (hSync : ∀ o∈addresses P Q,∃ w∈ts,born o=w.1 ∧ faceVerts o.2.1=({w.1,w.2.1,w.2.2}:Finset ℕ))
    (l : Address Root g os L) (hl : P.addresses.getLast?=some l) (y : ℕ)
    (hQ : Q.addresses=[] ∨ ∃ q,Q.addresses.getLast?=some q ∧ born q=y)
    (k z : ℕ) (hz : z∈ts.map Prod.fst) (hRet : k≤p3PhysicalStage U ts z) :
    ∃ v, (v=born l ∨ v=y) ∧ ReflTransGen (fun a b => p3PhysicalParent ts a b ∧
      k≤p3PhysicalStage U ts a ∧ k≤p3PhysicalStage U ts b) v z := by
  obtain ⟨o,ho,rfl⟩:=hInventory z hz
  rcases List.mem_append.mp ho with ho|ho
  · have hm (a : Address Root g os L) (ha : a∈P.addresses) : a∈addresses P Q := List.mem_append_left _ ha
    have hI' : Set.InjOn born (↑P.addresses.toFinset : Set (Address Root g os L)) :=
      fun a ha b hb=>hI a (hm a (List.mem_toFinset.mp ha)) b (hm b (List.mem_toFinset.mp hb))
    exact ⟨born l,Or.inl rfl,p3_physical_suffix_reach U ts hD k hRet
      (p3_physical_spine_reach hi P hPReg hN born hI'
        (fun a ha=>hBorn a (hm a ha)) ts (fun a ha=>hSync a (hm a ha)) l hl o ho)⟩
  · obtain hEmpty|⟨q,hq,rfl⟩:=hQ
    · simp [hEmpty] at ho
    have hm (a : Address Root g os L) (ha : a∈Q.addresses) : a∈addresses P Q := List.mem_append_right _ ha
    have hI' : Set.InjOn born (↑Q.addresses.toFinset : Set (Address Root g os L)) :=
      fun a ha b hb=>hI a (hm a (List.mem_toFinset.mp ha)) b (hm b (List.mem_toFinset.mp hb))
    exact ⟨born q,Or.inr rfl,p3_physical_suffix_reach U ts hD k hRet
      (p3_physical_spine_reach hi Q hQReg hN born hI'
        (fun a ha=>hBorn a (hm a ha)) ts (fun a ha=>hSync a (hm a ha)) q hq o ho)⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

