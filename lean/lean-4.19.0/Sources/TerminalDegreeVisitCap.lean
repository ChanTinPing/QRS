module

public import TerminalDegreePrivateMarkedPath
public import TerminalDegreeAdaptiveUniformGate
@[expose] public section

/-! A visit cap is paid by a count of distinct *entered* route codes,
not by multiplying an individual deep-route probability by the number
of whole possible visit trees. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
open JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition LongBin
open JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

theorem degree_count_markov {I A : Type*} [Fintype A]
    (P : FiniteLaw A) (S : Finset I) (site : I→A→Prop) (bad : A→Prop)
    (C : ℝ) (hC : 0<C)
    (h : ∀ x,bad x→C≤∑ i∈S,@ite ℝ (site i x) (Classical.propDecidable _) 1 0) :
    probability P bad≤(∑ i∈S,probability P (site i))/C := by
  classical
  apply (le_div_iff₀ hC).mpr
  unfold probability
  rw [Finset.sum_mul,Finset.sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hb : bad x
  · rw [ite_eq_left hb]
    calc
      _≤(P.mass x)*(∑ i∈S,if site i x then (1:ℝ) else 0) := by
        have hh := h x hb
        exact mul_le_mul_of_nonneg_left hh (P.nonneg x)
      _=_:=by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases hi : site i x <;> simp [hi]
  · rw [ite_eq_right hb,zero_mul]
    exact sum_nonneg (fun _ _=>ite_nonneg (P.nonneg x) le_rfl)

section Actual
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _

def degreeTraceEntries (xs : List (Event (Address R g os L))) :
    Finset (Option (Address R g os L)) := by
  classical
  exact (xs.filterMap (fun e=> match e with | .enter o=>some (some o) | .read _=>none)).toFinset

def degreeRouteRoster (c : Call R g os L) (fuel : ℕ) :
    Finset (List (OfferType os)) :=
  (range (fuel+1)).biUnion (routes c)

def degreeActivatedRoutes (c : Call R g os L) (fuel : ℕ) (t : ℝ)
    (get : Address R g os L→ℝ) : Finset (List (OfferType os)) := by
  classical
  exact (degreeRouteRoster c fuel).filter (pathConditions get fuel c t)

theorem degree_entered_count_by_actual_routes
    (c : Call R g os L) (fuel : ℕ) (t : ℝ) (get : Address R g os L→ℝ) :
    (degreeTraceEntries (canonicalVisits c fuel t get).1).card ≤
      (degreeActivatedRoutes c fuel t get).card := by
  classical
  unfold degreeActivatedRoutes
  let used := (degreeRouteRoster c fuel).filter (pathConditions get fuel c t)
  let last := fun p : List (OfferType os)=>(ancestryAddresses c p).getLast?
  have hb : degreeTraceEntries (canonicalVisits c fuel t get).1 ⊆ used.image last := by
    intro e he
    unfold degreeTraceEntries at he
    have hm := List.mem_toFinset.mp he
    obtain ⟨v,hv,hEq⟩:=List.mem_filterMap.mp hm
    cases v with
    | read o => cases hEq
    | enter o =>
      change some (some o)=some e at hEq
      obtain rfl:=Option.some.inj hEq
      obtain ⟨p,_,hL,hLast,_,hc⟩:=actual_path_with_competitor_losses c fuel t get o hv
      have hRoute := actual_route get fuel c t p hc
      have hMem : p∈degreeRouteRoster c fuel :=
        mem_biUnion.mpr ⟨p.length,mem_range.mpr (by omega),hRoute⟩
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hMem,hc⟩,hLast⟩
  exact (card_le_card hb).trans card_image_le

end Actual
#print axioms degree_count_markov
#print axioms degree_entered_count_by_actual_routes
end
end JSP960.TerminalDegreeAdaptive
