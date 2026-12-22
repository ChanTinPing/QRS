module

public import TrueFourCycleNativeFrozenStages
@[expose] public section

/-! A genuine capped job clock has values at all roster types, even if
that job never reached the type in its eager trace. Use the total bank
on the type, not an arbitrary extension from previously read marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def canonicalMixedPriority (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ)
    (t : Offer) : ℝ :=
  if h : t∈os.toFinset then J.get (J.root,⟨t,h⟩) else 0

theorem physicalStage_canonicalMixedPriority
    (hi : ∀ T∈os,Eligible g T) (J : PhysicalTimedStage (Call Root g os B) Rep)
    (x : Offer→Rep→ℝ) (t : OfferType os) :
    canonicalMixedPriority (J.actual (actualPresentation Root g os B hi) x) t.val =
      x t.val (J.select t.val) := by
  simp only [canonicalMixedPriority,dite_eq_left t.property,PhysicalTimedStage.actual]
  rfl

theorem physicalStage_canonicalMixedPriority_get
    (hi : ∀ T∈os,Eligible g T) (J : PhysicalTimedStage (Call Root g os B) Rep)
    (x : Offer→Rep→ℝ) :
    let P := actualPresentation Root g os B hi
    (J.actual P x).get=fun o=>canonicalMixedPriority (J.actual P x) o.2.val := by
  intro P
  funext o
  exact (physicalStage_canonicalMixedPriority hi J x o.2).symm

theorem physicalStages_canonicalMixedPriority_exact
    (hi : ∀ T∈os,Eligible g T) (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (x : Offer→Rep→ℝ)
    (hInj : Function.Injective (fun z : OfferType os×Rep => x z.1.val z.2)) :
    let P := actualPresentation Root g os B hi
    let stages := Js.map (fun J=>J.actual P x)
    ∀ J ∈ stages, (J.get=fun o=>canonicalMixedPriority J o.2.val) ∧
       Function.Injective (fun t : OfferType os=>canonicalMixedPriority J t.val) := by
  intro P stages J hJ
  obtain ⟨K,_,rfl⟩ := List.mem_map.mp hJ
  refine ⟨physicalStage_canonicalMixedPriority_get hi K x,?_⟩
  intro t u h
  change canonicalMixedPriority (K.actual (actualPresentation Root g os B hi) x) t.val =
    canonicalMixedPriority (K.actual (actualPresentation Root g os B hi) x) u.val at h
  rw [physicalStage_canonicalMixedPriority hi K x t,
    physicalStage_canonicalMixedPriority hi K x u] at h
  exact congrArg Prod.fst (@hInj (t,K.select t.val) (u,K.select u.val) h)

theorem physicalStages_canonicalMixedPriority_raw_cap
    (hi : ∀ T∈os,Eligible g T) (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (x : Offer→Rep→ℝ) (k : ℕ)
    (hCap : ∀ J∈Js, ¬rawOfferWalkWithin os.toFinset (fun t=>x t (J.select t)) k) :
    let P := actualPresentation Root g os B hi
    let stages := Js.map (fun J=>J.actual P x)
    ∀ J ∈ stages, ¬rawOfferWalkWithin os.toFinset (canonicalMixedPriority J) k := by
  intro P stages J hJ
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hJ
  rintro ⟨l,hl,hm,hw,hOrd⟩
  apply hCap K hK
  refine ⟨l,hl,hm,hw,?_⟩
  rw [List.pairwise_iff_getElem] at hOrd ⊢
  intro i j hi0 hj0 hij
  have h := hOrd i j hi0 hj0 hij
  have hI := physicalStage_canonicalMixedPriority hi K x ⟨l[i],hm _ (List.getElem_mem hi0)⟩
  have hJ := physicalStage_canonicalMixedPriority hi K x ⟨l[j],hm _ (List.getElem_mem hj0)⟩
  change canonicalMixedPriority (K.actual P x) l[j] < canonicalMixedPriority (K.actual P x) l[i] at h
  rwa [hI,hJ] at h

end
end JSP960.TrueFourCycle

