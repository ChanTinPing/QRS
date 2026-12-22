module

public import TrueFourCycleEffectiveRelativeCoreRowDefect
public import TrueFourCycleEffectiveRelativeCoreParent
public import BookPrivateCavityLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {E T : Type*} [DecidableEq T]

/-- Preserve excluded rows on the original carrier. Retained rows never read a
deleted child, so the excluded rows do not enter the retained cavity calls. -/
def effectiveDirectedCoreCatalogue (C : Catalog (E:=E) (T:=T))
    (keep : E→Prop) (keepType : T→Prop) : Catalog (E:=E) (T:=T) where
  offers e := if keep e then (C.offers e).filter
    (fun t=>keepType t ∧ keep (C.left e t) ∧ keep (C.right e t))
    else C.offers e
  left := C.left
  right := C.right

omit [DecidableEq T] in
theorem effective_directed_core_catalogue_offer {C : Catalog (E:=E) (T:=T)}
    {keep : E→Prop} {keepType : T→Prop} {e : E} (he : keep e) (t : T) :
    t∈(effectiveDirectedCoreCatalogue C keep keepType).offers e ↔
      t∈C.offers e ∧ keepType t ∧ keep (C.left e t) ∧ keep (C.right e t) := by
  simp [effectiveDirectedCoreCatalogue,he]

omit [DecidableEq T] in
theorem effective_directed_core_catalogue_removed {C : Catalog (E:=E) (T:=T)}
    {keep : E→Prop} {keepType : T→Prop} {e : E} (he : ¬ keep e) :
    (effectiveDirectedCoreCatalogue C keep keepType).offers e=C.offers e := by
  simp [effectiveDirectedCoreCatalogue,he]

inductive EffectiveCoreCallReach (C : Catalog (E:=E) (T:=T)) (e : E) : E→Prop where
  | root : EffectiveCoreCallReach C e e
  | left {f : E} {t : T} : EffectiveCoreCallReach C e f → t∈C.offers f → EffectiveCoreCallReach C e (C.left f t)
  | right {f : E} {t : T} : EffectiveCoreCallReach C e f → t∈C.offers f → EffectiveCoreCallReach C e (C.right f t)

omit [DecidableEq T] in
theorem effective_core_calls_stay_retained {C : Catalog (E:=E) (T:=T)}
    {keep : E→Prop} {keepType : T→Prop} {root q : E} (he : keep root)
    (h : EffectiveCoreCallReach (effectiveDirectedCoreCatalogue C keep keepType) root q) : keep q := by
  induction h with
  | root => exact he
  | left _ ht ih => exact ((effective_directed_core_catalogue_offer ih _).mp ht).2.2.1
  | right _ ht ih => exact ((effective_directed_core_catalogue_offer ih _).mp ht).2.2.2

def effectiveRowPresentHit (C : Catalog (E:=E) (T:=T))
    (J : E→T→ℝ→ℝ) (e : E) (t : T) (s : ℝ) : ℝ :=
  if t∈C.offers e then J e t s else 0

theorem effective_omitted_slot_quotient (C : Catalog (E:=E) (T:=T))
    (J : E→T→ℝ→ℝ) (e : E) (t : T) (s : ℝ)
    (h : effectiveRowPresentHit C J e t s<1) :
    C.omit J e t s=C.survive J e s/(1-effectiveRowPresentHit C J e t s) := by
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  by_cases hT : t∈C.offers e
  · rw [effectiveRowPresentHit,ite_eq_left hT,mul_comm]
    exact (survive_eq_mul_omit C J hT s).symm
  · simp [effectiveRowPresentHit,hT,Catalog.omit,Catalog.survive,Finset.erase_eq_of_notMem]

#print axioms effective_core_calls_stay_retained
#print axioms effective_omitted_slot_quotient
end
end JSP960.TrueFourCycle

