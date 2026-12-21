module

public import TerminalDegreeActualForkTriples
@[expose] public section

/-! At a real fork, both first child rows continue the same last birth
of the common stem. This identifies the bridge in marked ancestry
without requiring an artificial ordering between the two arms. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout RareCover
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_follow_respects_append (c : Call R g os L) (a b : List (OfferType os)) :
    follow c (a++b)=follow (follow c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => simp [follow,ih]

theorem degree_follow_focus_last_birth
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L)
    (get : Address R g os L→ℝ) (fuel : ℕ) (t : ℝ)
    (stem : List (OfferType os))
    (hP : pathConditions get fuel c t stem) (hReg : Regular (physicalCall c))
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c stem,BornOver o (born o)) :
    ∀ e∈(physicalCall (follow c stem)).focus,
    ∀ z,((ancestryAddresses c stem).map born).getLast?=some z→e.1=z ∨ e.2=z := by
  induction stem using List.reverseRecOn with
  | nil => simp [ancestryAddresses]
  | append_singleton a b ih =>
    intro e he z hz
    let d := follow c a
    let o : Address R g os L := (d,b)
    have ha := pathConditions_prefix get c fuel t a [b] hP
    have hRegD : Regular (physicalCall d) := degree_regular_along_conditioned_path hi c a fuel t get hReg ha
    obtain ⟨u,hu⟩:=degree_ancestry_suffix_legal get c fuel t a [b] hP
    have hC : o∈catalog d := by
      cases hh : fuel-a.length with
      | zero => rw [hh] at hu; exact hu.elim
      | succ n =>
        rw [hh] at hu
        exact hu.1.1
    have hO : o∈ancestryAddresses c (a++[b]) := by
      rw [degree_ancestry_append]
      exact List.mem_append_right _ (by simp [o,d,ancestryAddresses])
    have hLast : born o=z := by
      rw [degree_ancestry_append,List.map_append] at hz
      simpa [o,d,ancestryAddresses] using hz
    have hCalls : follow c (a++[b])=nextCall o := by rw [degree_follow_respects_append]; rfl
    rw [hCalls] at he
    rw [←hLast]
    exact degree_next_focus_contains_birth hi hC hRegD (hZ o hO) e he

#print axioms degree_follow_focus_last_birth
end
end JSP960.TerminalDegreeAdaptive
