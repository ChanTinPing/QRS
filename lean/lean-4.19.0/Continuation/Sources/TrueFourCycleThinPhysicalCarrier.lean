module

public import TrueFourCycleThinEmptySelector
public import TrueFourCycleIndependentOffFreshActualSpokeLink
public import TrueFourCycleIndependentOffFreshDeepNativeEndpointRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offThinSpokeLabel (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (v : effectivePhysicalSpoke G u) : ℕ :=
  (offFreshSpokeNeighborEquiv G u hs v).val

theorem off_thin_spoke_label_injective (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) :
    Function.Injective (offThinSpokeLabel G u hs) :=
  fun _ _ h => (offFreshSpokeNeighborEquiv G u hs).injective (Subtype.ext h)

theorem off_thin_spoke_link_label (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (v w : effectivePhysicalSpoke G u) :
    offFreshSpokePhysicalLink G u v w ↔
      OffThinPhysicalLink G u.val (offThinSpokeLabel G u hs v) (offThinSpokeLabel G u hs w) := by
  rw [off_fresh_spoke_link_is_live_neighbor_link G u hs v w]
  unfold offThinSpokeLabel offFreshPhysicalLink OffThinPhysicalLink
  constructor
  · rintro ⟨hne,hv,hw,hev,hew,hedge⟩
    exact ⟨hv.symm,hw.symm,hne,hev,hew,hedge⟩
  · rintro ⟨hv,hw,hne,hev,hew,hedge⟩
    exact ⟨hne,hv.symm,hw.symm,hev,hew,hedge⟩

def offThinSpokeBans (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (B : Finset ℕ) : Finset (effectivePhysicalSpoke G u) :=
  Finset.univ.filter fun v=>offThinSpokeLabel G u hs v ∈ B

theorem off_thin_spoke_bans_card_le (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (B : Finset ℕ) :
    (offThinSpokeBans G u hs B).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn (offThinSpokeLabel G u hs)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · exact (off_thin_spoke_label_injective G u hs).injOn

/-- Read every coordinate of an actual counted finite tape in the
exact physical labels used for grafting original words and masks. -/
theorem off_thin_mapped_spoke_tape_iff
    (G : Graph) (u : GraphVertex G) (hs : ∀ e∈G.toFinset,e.1<e.2)
    (s t : effectivePhysicalSpoke G u) (B : Finset ℕ) (R : List (effectivePhysicalSpoke G u)) :
    let label := offThinSpokeLabel G u hs
    let L := R.map label
    let U := label s::L
    offThinReachedCode R∈offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u)
      R.length s t (offThinSpokeBans G u hs B) ↔
      U.IsChain (OffThinPhysicalLink G u.val) ∧ L.getLast?.getD (label s)=label t ∧
      (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
        ¬(i=0 ∧ j=L.length) → U[i]≠U[j]) ∧
      (∀ (j : ℕ) (hj : j<U.length), 0<j → j<L.length → U[j]∉B) := by
  intro label L U
  obtain hinj := off_thin_spoke_label_injective G u hs
  refine (off_thin_simple_endpoint_iff_list (offFreshSpokePhysicalLink G u)
    s t (offThinSpokeBans G u hs B) R).trans ?_
  have hAdj : U.IsChain (OffThinPhysicalLink G u.val) ↔
      (s::R).IsChain (offFreshSpokePhysicalLink G u) := by
    change ((s::R).map label).IsChain _ ↔ _
    rw [List.isChain_map]
    exact ⟨fun h=>h.imp (fun v w h=> (off_thin_spoke_link_label G u hs v w).mpr h),
      fun h=>h.imp (fun v w h=> (off_thin_spoke_link_label G u hs v w).mp h)⟩
  have hEnd : L.getLast?.getD (label s)=label (R.getLast?.getD s) := by
    unfold L
    rw [List.getLast?_map]
    cases R.getLast? <;> rfl
  have hLen : U.length=(s::R).length := by simp [U,L]
  have hElem (i : ℕ) (hi : i<U.length) : U[i]=label ((s::R)[i]'(by rwa [←hLen])) := by
    change ((s::R).map label)[i]'hi=_
    rw [List.getElem_map]
  have hL : L.length=R.length := by simp [L]
  constructor
  · rintro ⟨hChain,hT,hRep,hBan⟩
    refine ⟨hAdj.mpr hChain,by rw [hEnd,hT],?_,?_⟩
    · intro i j hi hj hij hNo hEq
      exact hRep i j (by omega) (by omega) hij (by omega) (hinj (by simpa only [hElem] using hEq))
    · intro j hj hp hlt hB
      rw [hElem] at hB
      exact hBan j (by omega) hp (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩)
  · rintro ⟨hChain,hT,hRep,hBan⟩
    refine ⟨hAdj.mp hChain,hinj (hEnd.symm.trans hT),?_,?_⟩
    · intro i j hi hj hij hNo hEq
      have hf := hRep i j (by omega) (by omega) hij (by omega)
      exact hf (by simpa only [hElem] using congrArg label hEq)
    · intro j hj hp hlt hB
      have h := hBan j (by omega) hp (by omega)
      rw [hElem] at h
      exact h (Finset.mem_filter.mp hB).2


theorem off_thin_chain_actual_neighbors (G : Graph) (x : ℕ) (U : List ℕ)
    (hLen : 1<U.length) (hChain : U.IsChain (OffThinPhysicalLink G x)) :
    ∀ v∈U, v≠x ∧ edge x v∈G.toFinset := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  by_cases hNext : i+1<U.length
  · have h := List.isChain_iff_getElem.mp hChain i (by omega)
    exact ⟨h.1.symm,h.2.2.2.1⟩
  · have h := List.isChain_iff_getElem.mp hChain (i-1) (by omega)
    have hEq : i-1+1=i := by omega
    simpa only [List.get_eq_getElem,hEq] using And.intro h.2.1.symm h.2.2.2.2.1

/-- Every label in a real path on this link has exactly one spoke.
Lift their natural list to the exact finite spectral alphabet. -/
theorem off_thin_spoke_list_lift (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (L : List ℕ)
    (hL : ∀ v∈L,v≠u.val ∧ edge u.val v∈G.toFinset) :
    ∃! R : List (effectivePhysicalSpoke G u), R.map (offThinSpokeLabel G u hs)=L := by
  let E := offFreshSpokeNeighborEquiv G u hs
  let R := L.pmap (fun v hv=>E.symm ⟨v,hv⟩) hL
  have hR : R.map (offThinSpokeLabel G u hs)=L := by
    unfold R
    rw [List.map_pmap]
    change L.pmap (fun v hv=>(E (E.symm ⟨v,hv⟩)).val) hL=_
    simp
  refine ⟨R,hR,?_⟩
  intro W hW
  exact (List.map_inj_right (@off_thin_spoke_label_injective G u hs)).mp
    (hW.trans hR.symm)

/-- Retained physical rim reached lists, with no copy of the starting
label. The image and inverse both use the same live spectral link
carrier as the mass bound. -/
def offThinPhysicalRimListRoster (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (m : ℕ) (s t : effectivePhysicalSpoke G u)
    (B : Finset ℕ) : Finset (List ℕ) :=
  (offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) m s t
    (offThinSpokeBans G u hs B)).image fun w=>
      (offFreshTapeReached m w).map (offThinSpokeLabel G u hs)

theorem off_thin_physical_rim_list_card (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (m : ℕ) (s t : effectivePhysicalSpoke G u)
    (B : Finset ℕ) :
    (offThinPhysicalRimListRoster G u hs m s t B).card =
      (offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) m s t
        (offThinSpokeBans G u hs B)).card := by
  unfold offThinPhysicalRimListRoster
  apply Finset.card_image_of_injOn
  intro w _ v _ h
  apply off_fresh_tape_reached_injective m
  exact (List.map_inj_right (@off_thin_spoke_label_injective G u hs)).mp h

theorem off_thin_reached_code_cast {I : Type*} (m : ℕ) (w : OffFreshWalkCode I m) :
    let R := offFreshTapeReached m w
    let h : R.length=m := off_fresh_tape_reached_length m w
    cast (congrArg (OffFreshWalkCode I) h) (offThinReachedCode R) = w := by
  intro R h
  apply off_fresh_tape_reached_injective m
  have hRd : ∀ (m : ℕ) (L : List I) (hL : L.length=m),
      offFreshTapeReached m (cast (congrArg (OffFreshWalkCode I) hL) (offThinReachedCode L))=L := by
    intro j L hL
    subst j
    exact off_thin_reached_code_readback L
  exact hRd m R h

/-- The physical endpoint roster is exactly the list geometry used
in both native admission and native readback. Restricting the actual
ban list to the link does not remove any relevant forbidden label. -/
theorem off_thin_physical_rim_list_mem_iff (G : Graph) (u : GraphVertex G)
    (hs : ∀ e∈G.toFinset,e.1<e.2) (m : ℕ) (hm : 0< m)
    (s t : effectivePhysicalSpoke G u) (B : Finset ℕ) (L : List ℕ)
    (hlen : L.length=m) :
    let label := offThinSpokeLabel G u hs
    let U := label s::L
    L∈offThinPhysicalRimListRoster G u hs m s t B ↔
      U.IsChain (OffThinPhysicalLink G u.val) ∧ L.getLast?.getD (label s)=label t ∧
      (∀ (i j : ℕ) (hi : i<U.length) (hj : j<U.length), i<j →
        ¬(i=0 ∧ j=L.length) → U[i]≠U[j]) ∧
      (∀ (j : ℕ) (hj : j<U.length), 0<j → j<L.length → U[j]∉B) := by
  intro label U
  unfold offThinPhysicalRimListRoster
  constructor
  · intro h
    obtain ⟨w,hw,hwL⟩ := Finset.mem_image.mp h
    let R := offFreshTapeReached m w
    change R.map label=L at hwL
    subst L
    have hR : R.length=m := off_fresh_tape_reached_length m w
    apply (off_thin_mapped_spoke_tape_iff G u hs s t B R).mp
    have hCast : cast (congrArg (OffFreshWalkCode (effectivePhysicalSpoke G u)) hR)
        (offThinReachedCode R)=w := off_thin_reached_code_cast m w
    have hmem (j : ℕ) (hj : R.length=j) :
        cast (congrArg (OffFreshWalkCode (effectivePhysicalSpoke G u)) hj) (offThinReachedCode R) ∈
          offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) j s t (offThinSpokeBans G u hs B) ↔
        offThinReachedCode R ∈ offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) R.length s t
          (offThinSpokeBans G u hs B) := by
      subst j
      rfl
    apply (hmem m hR).mp
    rw [hCast]
    exact hw
  · intro h
    have hNeighbors := off_thin_chain_actual_neighbors G u.val U
      (by simp [U,hlen]; omega) h.1
    obtain ⟨R,hMap,_⟩ := off_thin_spoke_list_lift G u hs L
      (fun v hv=>hNeighbors v (List.mem_cons_of_mem _ hv))
    have hR : R.length=m := by rw [←List.length_map label,hMap,hlen]
    clear hlen
    subst m
    change R.map label=L at hMap
    subst L
    have hw := (off_thin_mapped_spoke_tape_iff G u hs s t B R).mpr h
    exact Finset.mem_image.mpr ⟨offThinReachedCode R,hw,
      by rw [off_thin_reached_code_readback]⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
