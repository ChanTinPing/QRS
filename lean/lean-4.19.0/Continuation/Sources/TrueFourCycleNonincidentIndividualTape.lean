module

public import TrueFourCycleNonincidentNativePhysicalScan
public import TrueFourCycleNonincidentNativeRankTail
public import TrueFourCycleNonincidentPhysicalPrefixMass
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set FirstRead
open scoped Classical
noncomputable section
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

/-- A single physically observed ON clock per remaining eligible offer.
The pivot gets the true coordinate, all others get false, and no
physical priority is drawn from the fixed OFF slot. -/
def NativeNonincidentCase.activePhysicalKey
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) :
    OfferType K.os↪ClockWithout off := by
  classical
  let pivot := K.label K.pivot
  refine ⟨fun u=>⟨K.embed (u,decide (u=pivot)),?_⟩,?_⟩
  · intro he
    have hh : (u,decide (u=pivot))=(pivot,false) :=
      K.embed.injective (he.trans K.offType.symm)
    have heq : u=pivot := congrArg Prod.fst hh
    have heBool := congrArg Prod.snd hh
    simp [heq] at heBool
  · intro A B h
    exact congrArg Prod.fst (K.embed.injective (congrArg Subtype.val h))

theorem native_active_physical_projection_preserving
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph}
    {seed : Finset Edge} {y n : ℕ} (K : NativeNonincidentCase I off z g seed y n) :
    MeasurePreserving (fun x : ClockWithout off→ℝ=>x ∘ K.activePhysicalKey)
      (PriorityClockLaw.clockMeasure clockMeasure)
      (PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  exact clock_marginal_embedding clockMeasure K.activePhysicalKey

theorem native_forward_active_value
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (x : ClockWithout off→ℝ)
    (T : Offer) (hT : T∈K.os) :
    nativeForwardPriority K.label K.pivot (K.localTape x) true T =
      (x ∘ K.activePhysicalKey) ⟨T,List.mem_toFinset.mpr hT⟩ := by
  classical
  rw [native_forward_coordinate_value K.label K.pivot (K.localTape x) T hT true]
  let u : OfferType K.os := ⟨T,List.mem_toFinset.mpr hT⟩
  have hEq : (T=(K.label K.pivot).val)↔u=K.label K.pivot :=
    ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  simp only [Bool.true_and,hEq]
  have hkey (i : OfferType K.os) :
      (K.activePhysicalKey i).val = K.embed (i,decide (i=K.label K.pivot)) := rfl
  by_cases h : u=K.label K.pivot
  · simp [u,h,NativeNonincidentCase.localTape,NativeNonincidentCase.localFree,fillOffClock]
    apply congrArg x
    apply Subtype.ext
    rw [hkey]
    simp
  · have hne : (u,false)≠(K.label K.pivot,false) := fun he=>h (congrArg Prod.fst he)
    simp [u,h,NativeNonincidentCase.localTape,NativeNonincidentCase.localFree,fillOffClock,hne]
    apply congrArg x
    apply Subtype.ext
    rw [hkey]
    simp [show (⟨T,List.mem_toFinset.mpr hT⟩ : OfferType K.os) ≠ K.label K.pivot from h]

/-- On the kept OFF roster the physical priority agrees with the very
same active tape. This avoids pretending the two compared survival
events have independently sampled exterior clocks. -/
theorem native_forward_off_active_value
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (x : ClockWithout off→ℝ)
    (T : Offer) (hT : T∈K.os) (hNe : T≠z) :
    nativeForwardPriority K.label K.pivot (K.localTape x) false T =
      (x ∘ K.activePhysicalKey) ⟨T,List.mem_toFinset.mpr hT⟩ := by
  rw [←native_forward_active_value K x T hT]
  rw [native_forward_coordinate_value K.label K.pivot (K.localTape x) T hT false,
    native_forward_coordinate_value K.label K.pivot (K.localTape x) T hT true]
  have h := show T≠(K.label K.pivot).val by simpa only [K.tag] using hNe
  simp [h]


theorem opened_order_equal_of_clocks_equal_on_roster
    (os : List Offer) (p q : Offer→ℝ) (s : ℝ) (hN : os.Nodup)
    (hI : Set.InjOn p {T | T∈os}) (h : ∀ T∈os,p T=q T) :
    openedOrder os p s=openedOrder os q s := by
  classical
  have hI' : Set.InjOn q {T | T∈os} := fun {A} hA {B} hB hEq=>
    hI hA hB ((h A hA).trans (hEq.trans (h B hB).symm))
  have hP := (List.perm_ext_iff_of_nodup (openedOrder_nodup hN p s)
    (openedOrder_nodup hN q s)).mpr (by
      intro T
      rw [mem_openedOrder,mem_openedOrder]
      by_cases hT : T∈os <;> simp [hT,h])
  let R (A B : Offer) := p A<p B ∨ A=B
  let : Std.Antisymm R := ⟨by
    intro A B hAB hBA
    rcases hAB with hAB|rfl
    · rcases hBA with hBA|rfl
      · exact False.elim (lt_asymm hAB hBA)
      · rfl
    · rfl⟩
  refine List.Perm.eq_of_pairwise' (r:=R) ?_ ?_ hP
  · exact (openedOrder_sorted hN p hI s).imp Or.inl
  · apply (openedOrder_sorted hN q hI' s).imp_of_mem
    intro A B hA hB hAB
    exact Or.inl (by rw [h A ((mem_openedOrder _ _ _ _).mp hA).1,
      h B ((mem_openedOrder _ _ _ _).mp hB).1]; exact hAB)

def NativeNonincidentCase.directPhysicalDiff
    {I : Type*} {off : I} {z : Offer} {g : Graph}
    {seed : Finset Edge} {y n : ℕ} (K : NativeNonincidentCase I off z g seed y n)
    (s : ℝ) (x : OfferType K.os→ℝ) : Prop :=
  let A := openedOrder (K.os.filter fun T=>decide (T≠z)) (forwardNamedPrio x) s
  let B := openedOrder K.os (forwardNamedPrio x) s
  (K.e.val∈(scan g A).1 ∧ K.e.val∉(scan g B).1) ∨
  (K.e.val∈(scan g B).1 ∧ K.e.val∉(scan g A).1)

theorem native_physical_diff_same_clock_coupling
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (s : ℝ) :
    ∀ᵐ x : ClockWithout off→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,
      K.physicalDiff s x ↔ K.directPhysicalDiff s (x ∘ K.activePhysicalKey) := by
  classical
  filter_upwards [ae_fill_off_one_injective_unit off] with x hX
  let r := K.localTape x
  have hComp (j : OfferType K.os×Bool) : r j=fillOffClock off 1 x (K.embed j) := by
    by_cases hj : j=(K.label K.pivot,false)
    · subst j
      simp [r,NativeNonincidentCase.localTape,fillOffClock,K.offType]
    · have hj' : K.embed j≠off := fun h=>hj (K.embed.injective (h.trans K.offType.symm))
      simp [r,NativeNonincidentCase.localTape,NativeNonincidentCase.localFree,fillOffClock,hj,hj']
  have hr : Function.Injective r := by
    intro a b hab
    apply K.embed.injective
    apply hX.1
    simpa only [hComp a,hComp b] using hab
  have hR (b : Bool) := native_forward_priority_inj_on K.label K.pivot r hr b
  let m := K.os.filter fun T=>decide (T≠z)
  let f := forwardNamedPrio (x ∘ K.activePhysicalKey)
  have hOn : openedOrder K.os (nativeForwardPriority K.label K.pivot r true) s =
      openedOrder K.os f s := by
    apply opened_order_equal_of_clocks_equal_on_roster _ _ _ _ K.rosterUnique (hR true)
    intro T hT
    unfold f
    rw [native_forward_active_value K x T hT]
    exact (forwardNamedPrio_on_type _ ⟨T,List.mem_toFinset.mpr hT⟩).symm
  have hOff : openedOrder m (nativeForwardPriority K.label K.pivot r false) s =
      openedOrder m f s := by
    apply opened_order_equal_of_clocks_equal_on_roster _ _ _ _ (K.rosterUnique.filter _)
      ((hR false).mono (fun _ hA=>List.mem_of_mem_filter hA))
    intro T hT
    obtain ⟨hT,hNe⟩ := List.mem_filter.mp hT
    unfold f
    rw [native_forward_off_active_value K x T hT (by simpa using hNe)]
    exact (forwardNamedPrio_on_type _ ⟨T,List.mem_toFinset.mpr hT⟩).symm
  unfold NativeNonincidentCase.physicalDiff NativeNonincidentCase.directPhysicalDiff
  dsimp only
  rw [hOn,hOff]

theorem native_physical_diff_exact_iid_mass
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (s : ℝ)
    (hMeas : MeasurableSet {x : OfferType K.os→ℝ | K.directPhysicalDiff s x}) :
    (PriorityClockLaw.clockMeasure clockMeasure) {x | K.physicalDiff s x} =
      (PriorityClockLaw.clockMeasure clockMeasure) {x | K.directPhysicalDiff s x} := by
  calc
    _ = (PriorityClockLaw.clockMeasure clockMeasure)
        ((fun x : ClockWithout off→ℝ=>x ∘ K.activePhysicalKey) ⁻¹' {x | K.directPhysicalDiff s x}) :=
      measure_congr ((native_physical_diff_same_clock_coupling K s).mono fun _ hx=>hx)
    _ = _ := (native_active_physical_projection_preserving K).measure_preimage hMeas.nullMeasurableSet


/-- A physical cutoff order is a deterministic finite function of the
threshold bits and pair-comparison bits of its roster. -/
theorem opened_order_measurable_fibers
    {Ω : Type*} [MeasurableSpace Ω] (os : List Offer) (get : Ω→Offer→ℝ)
    (hGet : ∀ T,Measurable fun x=>get x T) (s : ℝ) :
    MeasurableFibers (fun x=>openedOrder os (get x) s) := by
  classical
  let J := Fin os.length
  let key : J→Offer := os.get
  let tape (x : Ω) : (J⊕(J×J))→Bool := fun j=>match j with
    | .inl i => decide (get x (key i)≤s)
    | .inr ij => decide (get x (key ij.1)≤get x (key ij.2))
  have hTape : MeasurableFibers tape := by
    intro v
    simp only [funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    cases j with
    | inl i =>
      cases h : v (Sum.inl i)
      · simpa [tape,h] using measurableSet_lt measurable_const (hGet (key i))
      · simpa [tape,h] using measurableSet_le (hGet (key i)) measurable_const
    | inr ij =>
      cases h : v (Sum.inr ij)
      · simpa [tape,h] using measurableSet_lt (hGet (key ij.2)) (hGet (key ij.1))
      · simpa [tape,h] using measurableSet_le (hGet (key ij.1)) (hGet (key ij.2))
  let out (v : (J⊕(J×J))→Bool) := (((List.finRange os.length).filter
    (fun j=>v (.inl j))).mergeSort (fun i j=>v (.inr (i,j)))).map key
  have hEq (x : Ω) : out (tape x)=openedOrder os (get x) s := by
    have hList : (List.finRange os.length).map key=os := by
      exact List.map_get_finRange os
    have hTrans : (((List.finRange os.length).filter
        (fun j=>decide (get x (key j)≤s))).map key) =
      os.filter (fun T=>decide (get x T≤s)) := by
      exact (List.filter_map (l:=List.finRange os.length) (f:=key) (p:=fun T=>decide (get x T≤s))).symm.trans (by rw [hList])
    unfold out openedOrder
    simp only [tape]
    rw [List.map_mergeSort (s:=fun A B=>decide (get x A≤get x B)) (by intros; rfl),hTrans]
  have hh := hTape.comp out
  rw [show out ∘ tape=(fun x=>openedOrder os (get x) s) from funext hEq] at hh
  exact hh

theorem native_direct_physical_diff_measurable
    {I : Type*} {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (s : ℝ) :
    MeasurableSet {x : OfferType K.os→ℝ | K.directPhysicalDiff s x} := by
  classical
  let get : (OfferType K.os→ℝ)→Offer→ℝ := fun x=>forwardNamedPrio x
  have hGet T : Measurable fun x=>get x T := by
    by_cases hh : T∈K.os.toFinset
    · simpa [get,forwardNamedPrio,hh] using
        (measurable_pi_apply (⟨T,hh⟩:OfferType K.os))
    · simp [get,forwardNamedPrio,hh]
  let off := K.os.filter fun T=>decide (T≠z)
  have hA := (opened_order_measurable_fibers off get hGet s).event
    (fun l=>K.e.val∈(scan g l).1)
  have hB := (opened_order_measurable_fibers K.os get hGet s).event
    (fun l=>K.e.val∈(scan g l).1)
  exact (hA.inter hB.compl).union (hB.inter hA.compl)

theorem native_nonincident_actual_iid_projection
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (s : ℝ) :
    (PriorityClockLaw.clockMeasure clockMeasure) {x | K.physicalDiff s x} =
      (PriorityClockLaw.clockMeasure clockMeasure) {x | K.directPhysicalDiff s x} :=
  native_physical_diff_exact_iid_mass K s (native_direct_physical_diff_measurable K s)


/-- Final local interface: actual physical survival marginals under the
same independent priority roster are paid by the canonical padded-tape
cutoff event. The caller can average this inequality over the real
accepted prefix; it does not need to sample an independent false world. -/
theorem actual_nonincident_survival_marginals_paid
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph} {seed : Finset Edge} {y n : ℕ}
    (K : NativeNonincidentCase I off z g seed y n) (s : ℝ) (hs : s≤1) :
    let μ : Measure (OfferType K.os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν : Measure (ClockWithout off→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let A : Set (OfferType K.os→ℝ) := {x | K.e.val∈
      (scan g (openedOrder (K.os.filter fun T=>decide (T≠z)) (forwardNamedPrio x) s)).1}
    let B : Set (OfferType K.os→ℝ) := {x | K.e.val∈
      (scan g (openedOrder K.os (forwardNamedPrio x) s)).1}
    |(μ A).toReal-(μ B).toReal|≤(ν {x | nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}).toReal := by
  classical
  intro μ ν A B
  let get : (OfferType K.os→ℝ)→Offer→ℝ := fun x=>forwardNamedPrio x
  have hGet T : Measurable fun x=>get x T := by
    by_cases hh : T∈K.os.toFinset
    · simpa [get,forwardNamedPrio,hh] using
        (measurable_pi_apply (⟨T,hh⟩:OfferType K.os))
    · simp [get,forwardNamedPrio,hh]
  have hA : MeasurableSet A := (opened_order_measurable_fibers
      (K.os.filter fun T=>decide (T≠z)) get hGet s).event (fun l=>K.e.val∈(scan g l).1)
  have hB : MeasurableSet B := (opened_order_measurable_fibers
      K.os get hGet s).event (fun l=>K.e.val∈(scan g l).1)
  let : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hM := actual_coupled_survival_marginal_change μ A B hA hB
  have hSet : (A\B)∪(B\A)={x | K.directPhysicalDiff s x} := by
    ext x
    rfl
  rw [hSet,←native_nonincident_actual_iid_projection K s] at hM
  have hAE := native_nonincident_ambient_physical_scan_ae K s hs
  have hE : ν {x | K.physicalDiff s x} =
      ν {x | nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e} :=
    measure_congr (hAE.mono fun _ hx=>hx.symm)
  rwa [hE] at hM

end
end JSP960.TrueFourCycle
