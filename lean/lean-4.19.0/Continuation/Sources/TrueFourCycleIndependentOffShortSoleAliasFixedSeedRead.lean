module

public import TrueFourCycleIndependentOffShortSoleAliasActualWheelOfferLabels
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private def offShortAliasSeedOnRim (x : ℕ) (z : Option ℕ) (R : List ℕ) : Finset Edge :=
  match R with
  | [] => ∅
  | a::rest =>
    match rest.getLast? with
    | none => ∅
    | some b =>
      match z with
      | none => offShortAliasWheelSeed x a b rest.dropLast
      | some v => offShortAliasExtendedWheelSeed x a b v rest.dropLast

/-- Decoder for the actual fixed label bank: the type of template is
a two-way finite tag, never an additional vertex parameter. -/
def offShortAliasSeedOnLine (shared : Bool) (V : List ℕ) : Finset Edge :=
  match shared,V with
  | false,x::R => offShortAliasSeedOnRim x none R
  | true,x::z::R => offShortAliasSeedOnRim x (some z) R
  | _,_ => ∅

def offShortAliasFixedSeed (N u : ℕ) (shared : Bool) (q : Fin (u+1)→Fin N) : Finset Edge :=
  offShortAliasSeedOnLine shared (List.ofFn fun j=>(q j).val)

theorem off_short_alias_seed_on_line_distinct (x a b : ℕ) (R : List ℕ) :
    offShortAliasSeedOnLine false (x::a::R++[b])=offShortAliasWheelSeed x a b R := by
  simp [offShortAliasSeedOnLine,offShortAliasSeedOnRim,List.cons_append]

theorem off_short_alias_seed_on_line_shared (x z a b : ℕ) (R : List ℕ) :
    offShortAliasSeedOnLine true (x::z::a::R++[b])=offShortAliasExtendedWheelSeed x a b z R := by
  simp [offShortAliasSeedOnLine,offShortAliasSeedOnRim,List.cons_append]

theorem off_short_alias_fixed_seed_read (N u : ℕ) (shared : Bool) (V : List ℕ)
    (hL : V.length=u+1) (hN : ∀ x∈V,x<N) :
    offShortAliasFixedSeed N u shared (offShortAliasListLabelCode N u V hL hN)=
      offShortAliasSeedOnLine shared V := by
  unfold offShortAliasFixedSeed
  congr 1
  apply List.ext_get
  · simp [hL]
  · intro i hi hj
    rw [List.get_ofFn]
    rfl

theorem off_short_alias_live_seed_valid (N : ℕ) (G : Graph) (S : Finset Edge)
    (hG : G.Sublist (physicalCompleteGraph N)) (hS : S⊆G.toFinset) :
    bflMomentSeedValid (range N) S := by
  intro e he
  obtain ⟨hLt,hN⟩ := physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp (hS he)))
  exact ⟨hLt,Finset.mem_range.mpr (hLt.trans hN),Finset.mem_range.mpr hN⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
