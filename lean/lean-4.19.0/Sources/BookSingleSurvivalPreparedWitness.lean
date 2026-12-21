module

public import BookSingleSurvivalPathLayout
@[expose] public section

/-!
# Prepare the prospective off-pattern experiment from two actual paths

At each non-root parent used by the retained paths, take the complete
eager candidate list, remove the selected children, and stop each
remaining competitor at the largest selected priority at that parent.
The first-level tests remain omitted, exactly as in the tilted proof.
-/
namespace JSP960.BookSingleSurvival.PreparedWitness
open MeasureTheory Set
open TerminalInvariants RemovalProcess Catalog Eager Visits
open PriorCompetition SelectedChildren CompetitionCones CompetitionConditioning
open OffPathTiming PathProjection PathLayout WitnessTilt
open scoped List
universe u
noncomputable section

variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

def addressAt_prefix_append (a b : List (OfferType os))
    (i : Fin a.length) : Fin (a++b).length :=
  ⟨i.1, by rw [List.length_append]; omega⟩

omit [Fintype Root] [DecidableEq Root] in
theorem addressAtAppend (c : Call Root g os L) (a b : List (OfferType os))
    (i : Fin a.length) :
    addressAt c a i = addressAt c (a++b) (addressAt_prefix_append a b i) := by
  unfold addressAt
  apply Prod.ext
  · change follow c (a.take i.1) = follow c ((a++b).take i.1)
    rw [List.take_append_of_le_length i.2.le]
  · exact (List.getElem_append_left i.2).symm

omit [Fintype Root] [DecidableEq Root] in
theorem Layout.clock_on_path (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (i : Slots X.lenStem X.lenLeft X.lenRight) :
    (∃ j : Fin (X.stem++X.left).length,
      X.clock focus i = addressAt (rootCall X.r (focus X.r)) (X.stem++X.left) j) ∨
    (∃ j : Fin (X.stem++X.right).length,
      X.clock focus i = addressAt (rootCall X.s (focus X.s)) (X.stem++X.right) j) := by
  rcases i with (i | i) | i
  · exact Or.inl ⟨_,addressAtAppend _ _ _ _⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

omit [Fintype Root] [DecidableEq Root] in
theorem pathConditions_decreases
    (get : Address Root g os L → ℝ) (fuel : Nat) (c : Call Root g os L)
    (t : ℝ) (p : List (OfferType os)) (h : pathConditions get fuel c t p) :
    decreases get c t p := by
  induction p generalizing c fuel t with
  | nil => exact True.intro
  | cons q qs ih =>
    cases fuel with
    | zero => exact h.elim
    | succ n => exact ⟨h.1.2.1,ih n _ _ h.2⟩

def slotTime {a b c : Nat} (x : Triple a b c) : Slots a b c → ℝ
  | .inl (.inl i) => x.1.1 i
  | .inl (.inr i) => x.1.2 i
  | .inr i => x.2 i

theorem slotTime_measure {a b c : Nat} (i : Slots a b c) :
    Measurable (fun x : Triple a b c => slotTime x i) := by
  rcases i with (i | i) | i
  · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  · exact (measurable_pi_apply _).comp measurable_snd

theorem slotTime_pick {a b c : Nat} (t : Slots a b c → ℝ) (i : Slots a b c) :
    slotTime (threePick t) i = t i := by
  rcases i with (i | i) | i <;> rfl

/-- A genuine candidate at a selected non-root call that is not itself
retained. Its ignored competitors are not limited to those traversed. -/
def prospective (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Address Root g os L) : Prop :=
  o ∈ catalog o.1 ∧ o.1.history.back ≠ [] ∧
    ¬selected X.r X.s (X.stem++X.left) (X.stem++X.right) o.1.root (word o) ∧
    ∃ j : Slots X.lenStem X.lenLeft X.lenRight, (X.clock focus j).1 = o.1

abbrev Opps (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :=
  {o : Address Root g os L // prospective X focus o}

local instance (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    Fintype (Opps X focus) := by
  classical
  exact Fintype.ofFinite _

local instance (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) :
    DecidableEq (Opps X focus) := Classical.decEq _

def siblingSlots (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) : Finset (Slots X.lenStem X.lenLeft X.lenRight) := by
  classical
  exact Finset.univ.filter (fun j => (X.clock focus j).1 = o.1.1)

omit [Fintype Root] [DecidableEq Root] in
theorem siblingSlots_spec (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) (i : Slots X.lenStem X.lenLeft X.lenRight) :
    i ∈ siblingSlots X focus o ↔ (X.clock focus i).1 = o.1.1 := by
  classical
  simp [siblingSlots]

omit [Fintype Root] [DecidableEq Root] in
theorem siblingSlots_nonempty (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) : (siblingSlots X focus o).Nonempty := by
  obtain ⟨j,hj⟩ := o.2.2.2.2
  exact ⟨j,(siblingSlots_spec X focus o j).mpr hj⟩

def maxCut (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (x : Triple X.lenStem X.lenLeft X.lenRight) (o : Opps X focus) : ℝ :=
  (siblingSlots X focus o).sup' (siblingSlots_nonempty X focus o) (slotTime x)

omit [Fintype Root] [DecidableEq Root] in
theorem maxCut_measurable (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) : Measurable (fun x => maxCut X focus x o) := by
  have hh := Finset.measurable_sup' (siblingSlots_nonempty X focus o) (fun j _ => slotTime_measure j)
  convert hh using 1
  funext x
  exact (Finset.sup'_apply (C:=fun _ : Triple X.lenStem X.lenLeft X.lenRight => ℝ)
    (siblingSlots_nonempty X focus o) (fun j y => slotTime y j) x).symm

omit [Fintype Root] [DecidableEq Root] in
theorem exists_maxCut (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (x : Triple X.lenStem X.lenLeft X.lenRight) (o : Opps X focus) :
    ∃ j ∈ siblingSlots X focus o, maxCut X focus x o = slotTime x j := by
  exact Finset.exists_mem_eq_sup' (siblingSlots_nonempty X focus o) (slotTime x)

omit [Fintype Root] [DecidableEq Root] in
theorem prospect_nonroot (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) :
    NonrootOff (selected X.r X.s (X.stem++X.left) (X.stem++X.right)) o.1 := by
  obtain ⟨j,hj⟩ := o.2.2.2.2
  have hSel := X.clock_selected focus j
  let p := o.1.1.history.back.reverse
  have hp : p ≠ [] := by
    intro hh
    exact o.2.2.1 (List.reverse_eq_nil_iff.mp hh)
  have hpref : p <+: word (X.clock focus j) := by
    unfold word
    rw [hj]
    exact List.prefix_append ..
  have hSelP := selected_prefix_closed X.r X.s (X.stem++X.left) (X.stem++X.right)
    _ _ _ hSel hpref hp
  exact ⟨o.2.2.2.1,p,o.1.2,rfl,hp,by simpa only [hj] using hSelP⟩

omit [Fintype Root] [DecidableEq Root] in
theorem prospect_encoded (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Opps X focus) : Encoded focus o.1 := by
  have aux (r : Root) (p : List (OfferType os)) (h : p.length ≤ L+1)
      (j : Fin p.length)
      (he : (addressAt (rootCall (L:=L) r (focus r)) p j).1 = o.1.1) : Encoded focus o.1 := by
    have hTag := congrArg Call.root he
    simp only [addressAt_root] at hTag
    refine ⟨p.take j.1,?_ ,?_⟩
    · rw [List.length_take]
      have := j.2
      omega
    · rw [← hTag,← he]
      rfl
  obtain ⟨j,hj⟩ := o.2.2.2.2
  rcases Layout.clock_on_path X focus j with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact aux X.r _ X.hLeft i ((congrArg Prod.fst hi).symm.trans hj)
  · exact aux X.s _ X.hRight i ((congrArg Prod.fst hi).symm.trans hj)

def clockBox (a b c : Nat) : Set (Triple a b c) :=
  {x | ∀ j, slotTime x j ∈ Icc (0:ℝ) 1}

theorem clockBox_measurable (a b c : Nat) : MeasurableSet (clockBox a b c) := by
  have he : clockBox a b c = ⋂ (j : Slots a b c), (fun x => slotTime x j) ⁻¹' Icc (0:ℝ) 1 := by
    ext x
    simp [clockBox]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (slotTime_measure j)

omit [Fintype Root] [DecidableEq Root] in
theorem maxCut_in_box (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (y : Triple X.lenStem X.lenLeft X.lenRight) (hy : y ∈ clockBox _ _ _)
    (o : Opps X focus) : maxCut X focus y o ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,_,hj⟩ := exists_maxCut X focus y o
  rw [hj]
  exact hy j

def prepared (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (totalFuel : Nat) (hCap : totalFuel ≤ L+1) :
    ValidTemplate Root g os L (Opps X focus) X.lenStem X.lenLeft X.lenRight where
  r := X.r
  s := X.s
  aPath := X.stem ++ X.left
  bPath := X.stem ++ X.right
  focus := focus
  clock := X.clock focus
  clockInj := X.clock_injective focus
  clockSelected := X.clock_selected focus
  off := Subtype.val
  offInj := Subtype.val_injective
  offIsOff := prospect_nonroot X focus
  offEncoded := prospect_encoded X focus
  fuel := fun o => totalFuel - o.1.1.history.back.length - 1
  cap := fun o => by
    have hh := o.1.1.history.bounded
    omega
  cut := maxCut X focus
  cutMeas := maxCut_measurable X focus
  G := threeOrders X.lenStem X.lenLeft X.lenRight ∩ clockBox X.lenStem X.lenLeft X.lenRight
  GMeas := (((PriorityClockLaw.measurable_chamber _).prod
    (PriorityClockLaw.measurable_chamber _)).prod (PriorityClockLaw.measurable_chamber _)).inter
      (clockBox_measurable _ _ _)
  GOrders := inter_subset_left

omit [Fintype Root] [DecidableEq Root] in
theorem path_off_failed_at_index (r : Root) (focus : Finset (HostEdge g))
    (p : List (OfferType os)) (hCap : p.length ≤ L+1) (j : Fin p.length)
    (fuel : Nat) (t : ℝ) (get : Address Root g os L → ℝ)
    (hPath : pathConditions get fuel (rootCall r focus) t p)
    (o : Address Root g os L) (hOwner : (addressAt (rootCall r focus) p j).1 = o.1)
    (hCat : o ∈ catalog o.1) (hTime : get o < get (addressAt (rootCall r focus) p j)) :
    rawFailed o (fuel - o.1.history.back.length - 1) get := by
  let pre := p.take j.1
  let after := p.drop (j.1+1)
  have hLen : pre.length = j.1 := by
    unfold pre
    rw [List.length_take,min_eq_left j.2.le]
  have hs : pre ++ p[j.1] :: after = p := by
    unfold pre after
    rw [← List.drop_eq_getElem_cons j.2,List.take_append_drop]
  have hOwn : follow (rootCall r focus) pre = o.1 := hOwner
  have h1 := chain_competitor_failed get fuel (rootCall r focus) t pre after p[j.1]
    (hs.symm ▸ hPath) o (hOwn.symm ▸ hCat) hTime
  have hLen' : o.1.history.back.length = pre.length := by
    rw [← hOwner]
    change (follow (rootCall r focus) pre).history.back.length = pre.length
    rw [follow_history _ _ (by simp [rootCall,History.empty,hLen]; have := j.2; omega)]
    simp [rootCall,History.empty]
  rwa [hLen']

omit [Fintype Root] [DecidableEq Root] in
/-- The actual reached entries (with the true chronological earlier
loss implication) satisfy the automatically prepared pattern event. -/
theorem paths_imply_prepared_needs
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (fuel : Nat) (hCap : fuel ≤ L+1) (get : Address Root g os L → ℝ) (t u : ℝ)
    (hL : pathConditions get fuel (rootCall X.r (focus X.r)) t (X.stem++X.left))
    (hR : pathConditions get fuel (rootCall X.s (focus X.s)) u (X.stem++X.right))
    (hUnit : ∀ j, get (X.clock focus j) ∈ Icc (0:ℝ) 1) :
    get ∈ WitnessTilt.Shape.needs (prepared X focus fuel hCap) := by
  let x := threePick (fun j => get (X.clock focus j))
  change x ∈ (threeOrders X.lenStem X.lenLeft X.lenRight ∩ clockBox X.lenStem X.lenLeft X.lenRight) ∧
    ∀ o : Opps X focus,
    get o.1 < maxCut X focus x o → rawFailed o.1 (fuel - o.1.1.history.back.length - 1) get
  have hx : x ∈ clockBox _ _ _ := by
    intro j
    rw [show slotTime x j = get (X.clock focus j) from slotTime_pick _ _]
    exact hUnit j
  refine ⟨⟨X.in_orders focus get t u (pathConditions_decreases _ _ _ _ _ hL)
    (pathConditions_decreases _ _ _ _ _ hR),hx⟩,?_⟩
  intro o h
  obtain ⟨j,hj,hcut⟩ := exists_maxCut X focus x o
  have hh : get o.1 < get (X.clock focus j) := by
    rw [hcut] at h
    exact (slotTime_pick (fun j => get (X.clock focus j)) j) ▸ h
  have ho := (siblingSlots_spec X focus o j).mp hj
  rcases Layout.clock_on_path X focus j with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact path_off_failed_at_index X.r _ _ X.hLeft i fuel t get hL o.1
      ((congrArg Prod.fst hi).symm.trans ho) o.2.1 (hi ▸ hh)
  · exact path_off_failed_at_index X.s _ _ X.hRight i fuel u get hR o.1
      ((congrArg Prod.fst hi).symm.trans ho) o.2.1 (hi ▸ hh)

end
end JSP960.BookSingleSurvival.PreparedWitness
