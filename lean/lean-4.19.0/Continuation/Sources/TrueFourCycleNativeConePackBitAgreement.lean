module

public import TrueFourCycleNativeConePortPack
public import TrueFourCycleEffectiveFinitePathCovariance
@[expose] public section

/-! All three literal routed seed bits agree with their measured
cone pack on the common shallow-private event. The a.e. guard is
finite, with coordinates checked before any gate state is tested. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def nativeEffectivePathRead (ban : Finset Offer) (q : ℕ)
    (r : Call Root g os B) (s : ℝ) (get : EffectiveScopedBase g os B ban→ℝ) : ℝ :=
  pathBoolWeight ((timed (get∘realRoutedEffectiveKey (Root:=Root) ban)
    (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) q (.inl r) s).2)

def nativeUsedConePort (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (clos : HostEdge g) (e : HostEdge g) : Prop :=
  (∃ j,e=sp j)∨(∃ j,e=ri j)∨e=clos

set_option maxHeartbeats 13000000 in
theorem native_effective_cone_pack_bits_off_raw_depth_failure
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i)
    (clos : HostEdge g) (hC : clos.val=conePathClosure xs)
    (r : Fin 3→Call Root g os B)
    (hF₀ : (physicalCall (r 0)).focus={coneSpoke v xs 0})
    (hF₁ : (physicalCall (r 1)).focus={coneSpoke v xs (Fin.last L)})
    (hF₂ : (physicalCall (r 2)).focus={clos.val})
    (hP : ∀ i,(r i).parent=none) (hSup : ∀ i,supportedFocus (r i))
    (d q : ℕ) (hq : d+1+L≤q) (t : Fin 3→ℝ) (ht : ∀ i,t i≤1) :
    ∀ᵐ x : EffectiveScopedBase g os B ban→ℝ ∂(PriorityClockLaw.clockMeasure clockMeasure),
      (∀ e,nativeUsedConePort sp ri clos e →
        ¬RawReach (effectivePortClock ban x e) catalog nextCall (d+1) (outsideSingleCall ban B e) 2) →
      let z := nativeEffectiveConePortPack ban d τ sp ri clos x
      nativeEffectivePathRead ban q (r 0) (t 0) x=effectivePathLeftRead (t 0) z.1 ∧
      nativeEffectivePathRead ban q (r 1) (t 1) x=effectivePathRightRead (t 1) z.1 ∧
      nativeEffectivePathRead ban q (r 2) (t 2) x=pathBoolWeight (decide (t 2<z.2)) := by
  classical
  let I := EffectiveScopedBase g os B ban
  let ν : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hTie : ∀ᵐ x ∂ν,∀ (j : I) (i : Fin 3),x j≠t i :=
    Filter.eventually_all.mpr (fun j=>Filter.eventually_all.mpr (fun i=>
      Measure.ae_eval_ne (fun _ : I=>clockMeasure) j (t i)))
  filter_upwards [PriorityClockLaw.ae_injective (I:=I) clockMeasure,
    iid_clock_coordinates_unit (I:=I),hTie] with x hInj hUnit hFixed hRaw
  let H : Set ℝ := {s| (∃ i : Fin 3,s=t i)∨∃ j : Fin L,s=x (.inl (τ j))}
  have hTime (s : ℝ) (hs : s∈H) : s<2 := by
    rcases hs with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact lt_of_le_of_lt (ht i) (by norm_num)
    · exact lt_of_le_of_lt ((hUnit (.inl (τ j))).2) (by norm_num)
  have hMark (j : Fin L) : x (.inl (τ j))∈H := .inr ⟨j,rfl⟩
  have hNoTie (e : HostEdge g) (s : ℝ) (hs : s∈H)
      (a : Address Unit g (trimOffers os ban) B) : effectivePortClock ban x e a≠s := by
    rcases hs with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact hFixed (.inr (e,a)) i
    · exact fun h=>Sum.noConfusion (hInj h)
  have hA (e : HostEdge g) (he : (∃ i : Fin (L+1),e=sp i)∨(∃ i : Fin L,e=ri i)) :
      ¬RawReach (effectivePortClock ban x e) catalog nextCall (d+1) (outsideSingleCall ban B e) 2 :=
    hRaw e (he.elim Or.inl (fun h=>.inr (.inl h)))
  have hl := actual_left_routed_cone_equals_separated_path hinit ban x v xs hV τ hτ hBan
    (r 0) hF₀ (hP 0) (hSup 0) sp ri hSp hRi d q hq H hTime hMark hA
    (fun e _ s hs a _=>hNoTie e s hs a) (t 0) (.inl ⟨0,rfl⟩)
  have hr := actual_right_routed_cone_equals_separated_path hinit ban x v xs hV τ hτ hBan
    (r 1) hF₁ (hP 1) (hSup 1) sp ri hSp hRi d q hq H hTime hMark hA
    (fun e _ s hs a _=>hNoTie e s hs a) (t 1) (.inl ⟨1,rfl⟩)
  have hc := actual_routed_closure_is_its_own_port_life hinit ban x v xs hV hL τ hτ hBan clos hC
    (r 2) hF₂ (hP 2) (hSup 2) d q (by omega) (hRaw clos (.inr (.inr rfl)))
    (t 2) (by have := ht 2; linarith) (fun a _=>hFixed (.inr (clos,a)) 2)
  refine ⟨congrArg pathBoolWeight hl,congrArg pathBoolWeight hr,?_⟩
  unfold nativeEffectivePathRead
  congr 1
  apply Bool.eq_iff_iff.mpr
  refine hc.trans ?_
  change (t 2 < effectivePortLife ban x clos d) ↔
    decide (t 2 < effectivePortLife ban x clos d) = true
  simp only [decide_eq_true_eq]

end
end JSP960.TrueFourCycle
