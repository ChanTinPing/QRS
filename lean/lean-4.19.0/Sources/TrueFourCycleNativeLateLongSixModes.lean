module

public import TrueFourCycleNativeLateSixStageAlias
public import TrueFourCycleNativeLateOldNamedClockBank
@[expose] public section

/-! The old programme directions are read off the fixed six
positions, not from any clocks or from the random pivotal paths.
Both closure phases have the explicit no-direction tag. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {Root : Type*} {g : Graph} {os : List Offer} {B L m : ℕ}

def canonicalSixConeMode (j : Fin 3) : Option Bool :=
  if j=0 then some true else if j=1 then some false else none

def sixPhysicalConeMode
    (phys : OfferType os≃Fin m) (p : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    Fin (sixGroupedPhysicalStages phys p r t).length→Option Bool :=
  fun j=>canonicalSixConeMode (sixSelectorRoot (Fin.cast List.length_ofFn j))

theorem six_physical_cone_mode_reads_only_its_literal_root
    (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (phys : OfferType os≃Fin m) (p : OfferType os)
    (e₀ e₁ e₂ : HostEdge g)
    (hE₀ : e₀.val=coneSpoke v vs 0)
    (hE₁ : e₁.val=coneSpoke v vs (Fin.last L))
    (hE₂ : e₂.val=conePathClosure vs)
    (r : Fin 3→Root) (t : Fin 3→ℝ) :
    let R (j : Fin 3) : Call Root g os B :=
      rootCall (r j) (if j=0 then {e₀} else if j=1 then {e₁} else {e₂})
    let Js := sixGroupedPhysicalStages phys p R t
    let mode := sixPhysicalConeMode phys p R t
    (∀ j : Fin Js.length, (physicalCall Js[j.val].root).focus={coneInitialPort v vs (mode j)}) ∧
    (∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none) := by
  classical
  intro R Js mode
  have hAt (j : Fin Js.length) :
      Js[j.val].root=R (sixSelectorRoot (Fin.cast List.length_ofFn j)) := by
    simp only [Js,sixGroupedPhysicalStages,List.getElem_ofFn]
    rfl
  constructor
  · intro j
    rw [hAt]
    let k := sixSelectorRoot (Fin.cast List.length_ofFn j)
    change (physicalCall (R k)).focus={coneInitialPort v vs (canonicalSixConeMode k)}
    by_cases h₀ : k=0 <;> by_cases h₁ : k=1 <;>
      simp [R,physicalCall,physicalFocus,rootCall,canonicalSixConeMode,
        coneInitialPort,hE₀,hE₁,hE₂,h₀,h₁]
  · intro J hJ
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hJ
    have hf : J.root=R (sixSelectorRoot (Fin.cast List.length_ofFn ⟨j,hj⟩)) :=
      (congrArg PhysicalTimedStage.root he).symm.trans (hAt ⟨j,hj⟩)
    rw [hf]
    exact ⟨rfl,rfl⟩

end
end JSP960.TrueFourCycle

