module

public import TrueFourCycleNativeCapacityTrace
public import TrueFourCycleNativeLateGenuineActualPaths
public import TrueFourCycleCanonicalBraceInputs
@[expose] public section

/-! When the scalar cut and the local cutoff are identical, changing the
logical history capacity q to 2q does not change the original six-sweep
extra count. The independent effective laws are intentionally absent. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def lowerCapacityRawJob (b : ℕ)
    (J : MixedJob (Address Root g os B) (Call Root g os B) ℝ) :
    MixedJob (Address Root g os b) (Call Root g os b) ℝ :=
  ⟨fun z=>J.get (J.root,z.2),lowerCapacityCall b J.root,J.cutoff⟩

theorem lower_capacity_mixed_raw
    (hinit : ∀ U∈os,Eligible g U) (b : ℕ) (hb : b≤B) (q : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hJs : ∀ J∈Js,∀ z,J.get z=J.get (J.root,z.2)) :
    mixedTrace (actualPresentation Root g os b hinit) q (Js.map (lowerCapacityRawJob b)) =
      (mixedTrace (actualPresentation Root g os B hinit) q Js).map (lowerCapacityAction b) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    have hJ : J.get=(fun z=>J.get (J.root,z))∘Prod.snd :=
      funext (hJs J List.mem_cons_self)
    have hT := raw_timed_project_capacity b hb (fun z=>J.get (J.root,z)) q J.root J.cutoff
    simp only [List.map_cons,mixedTrace,List.map_append]
    rw [ih (fun A hA=>hJs A (List.mem_cons_of_mem _ hA))]
    apply congrArg (fun l=>l++_)
    change (timed ((fun z : OfferType os=>J.get (J.root,z))∘Prod.snd) catalog nextCall q
      (lowerCapacityCall b J.root) J.cutoff).1 =
        ((timed J.get catalog nextCall q J.root J.cutoff).1.map (lowerCapacityAction b))
    conv_rhs => rw [hJ]
    exact congrArg Prod.fst hT

theorem true_raw_six_lower_jobs
    (b : ℕ) (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    (List.ofFn (trueRawSixJob phys T r t x)).map (lowerCapacityRawJob b) =
      List.ofFn (trueRawSixJob phys T (fun j=>lowerCapacityCall b (r j)) t x) := by
  rw [List.map_ofFn]
  rfl

theorem true_raw_six_extra_ignores_capacity
    (hinit : ∀ U∈os,Eligible g U) (b : ℕ) (hb : b≤B) (q : ℕ)
    (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (seed : Finset Edge) (seen : Finset ℕ) :
    extraSnapshot (actualPresentation Root g os b hinit) seed seen
      (mixedTrace (actualPresentation Root g os b hinit) q
        (List.ofFn (trueRawSixJob phys T (fun j=>lowerCapacityCall b (r j)) t x))) =
    extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (mixedTrace (actualPresentation Root g os B hinit) q
        (List.ofFn (trueRawSixJob phys T r t x))) := by
  rw [←true_raw_six_lower_jobs,lower_capacity_mixed_raw hinit b hb q]
  · exact lower_capacity_extra hinit _ _ _
  · intro J hJ z
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    rfl

end
end JSP960.TrueFourCycle
