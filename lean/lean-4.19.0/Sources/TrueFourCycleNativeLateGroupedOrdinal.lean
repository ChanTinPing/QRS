module

public import TrueFourCycleNativeLateActualMismatchChart
public import TrueFourCycleNativeRankedClockChambers
@[expose] public section

/-! Group the logical repivot order by physical type. Away from
a differently owned read of the pivot's own physical type, each
logical selector then agrees exactly with its original physical
ordinal selector. Different physical types never cause a slot
discrepancy merely because the effective tape is larger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {P Q : Type*} [Fintype Q] {m d : ℕ}

def groupedClockOrdinalKey (raw : Q→P) (phys : P≃Fin m) (within : Q≃Fin d)
    (q : Q) : Fin m ×ₗ Fin d :=
  toLex (phys (raw q),within q)

omit [Fintype Q] in
theorem groupedClockOrdinalKey_injective (raw : Q→P) (phys : P≃Fin m) (within : Q≃Fin d) :
    Function.Injective (groupedClockOrdinalKey raw phys within) := by
  intro p q h
  exact within.injective (congrArg Prod.snd (toLex.injective h))

def groupedClockOrdinal (raw : Q→P) (phys : P≃Fin m) (within : Q≃Fin d) : Q≃Fin d :=
  let _ : LinearOrder Q := LinearOrder.lift' (groupedClockOrdinalKey raw phys within)
    (groupedClockOrdinalKey_injective raw phys within)
  (Fintype.orderIsoFinOfCardEq Q (Fintype.card_congr within |>.trans (Fintype.card_fin d))).symm.toEquiv

theorem grouped_clock_ordinal_preserves_strict_physical_order (raw : Q→P) (phys : P≃Fin m)
    (within : Q≃Fin d) (u v : Q) (h : phys (raw u)<phys (raw v)) :
    groupedClockOrdinal raw phys within u<groupedClockOrdinal raw phys within v := by
  letI : LinearOrder Q := LinearOrder.lift' (groupedClockOrdinalKey raw phys within)
    (groupedClockOrdinalKey_injective raw phys within)
  apply (Fintype.orderIsoFinOfCardEq Q
    (Fintype.card_congr within |>.trans (Fintype.card_fin d))).symm.strictMono
  change groupedClockOrdinalKey raw phys within u<groupedClockOrdinalKey raw phys within v
  rw [groupedClockOrdinalKey,groupedClockOrdinalKey,Prod.Lex.toLex_lt_toLex]
  exact .inl h

theorem grouped_clock_ordinal_selectors_agree_outside_alias (raw : Q→P) (phys : P≃Fin m)
    (within : Q≃Fin d) (q a : Q) (h : raw q≠raw a∨q=a) :
    let num := groupedClockOrdinal raw phys within
    (∀ b : Bool,scopedFullSelector num (num a) b q=
      scopedFullSelector phys (phys (raw a)) b (raw q)) ∧
    scopedPrefixSelector num (num a).val q=scopedPrefixSelector phys (phys (raw a)).val (raw q) ∧
    scopedPrefixSelector num ((num a).val+1) q=
      scopedPrefixSelector phys ((phys (raw a)).val+1) (raw q) := by
  intro num
  rcases h with hn|rfl
  · have hp : phys (raw q)≠phys (raw a) := fun he=>hn (phys.injective he)
    have hq : num q≠num a := fun he=>hn (congrArg raw (num.injective he))
    refine ⟨fun b=>by simp [scopedFullSelector,hq,hp],?_⟩
    rcases lt_or_gt_of_ne hp with hl|hr
    · have hL := grouped_clock_ordinal_preserves_strict_physical_order raw phys within q a hl
      change (num q).val<(num a).val at hL
      change (phys (raw q)).val<(phys (raw a)).val at hl
      have h₀ : ¬(num a).val≤(num q).val := by omega
      have h₁ : ¬(num a).val+1≤(num q).val := by omega
      have h₂ : ¬(phys (raw a)).val≤(phys (raw q)).val := by omega
      have h₃ : ¬(phys (raw a)).val+1≤(phys (raw q)).val := by omega
      simp [scopedPrefixSelector,h₀,h₁,h₂,h₃]
    · have hL := grouped_clock_ordinal_preserves_strict_physical_order raw phys within a q hr
      change (num a).val<(num q).val at hL
      change (phys (raw a)).val<(phys (raw q)).val at hr
      have h₀ : (num a).val≤(num q).val := by omega
      have h₁ : (num a).val+1≤(num q).val := by omega
      have h₂ : (phys (raw a)).val≤(phys (raw q)).val := by omega
      have h₃ : (phys (raw a)).val+1≤(phys (raw q)).val := by omega
      simp [scopedPrefixSelector,h₀,h₁,h₂,h₃]
  · simp [scopedFullSelector,scopedPrefixSelector]

end
end JSP960.TrueFourCycle
