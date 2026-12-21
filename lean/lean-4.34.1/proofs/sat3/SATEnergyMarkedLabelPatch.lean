module

public import SATEnergyIidLabelRead
public import SATEnergyMarkedRelayThreeInputs
@[expose] public section

/-!
# Partition clock labels by the two actual marked child addresses

Group zero is unmodified at every live name of the removed-star
scene. The two new groups give exactly the two child arrays, and an
injective coordinate assignment makes the full patched array i.i.d.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

def patchLabelIndex (k : ℕ) : TapeAddress → Fin 3 × TapeAddress
  | [] => (0,[])
  | (s,n,b)::l => if s=true ∧ n=k then (branchSidePort b,l) else (0,(s,n,b)::l)

theorem patchLabelIndex_inside (k : ℕ) (s : Bool) (n : ℕ) (b : Bool) (l : TapeAddress)
    (h : s=true ∧ n=k) : patchLabelIndex k ((s,n,b)::l) = (branchSidePort b,l) := by
  change (if s=true ∧ n=k then _ else _) = _
  rw [ite_eq_left h]

theorem patchLabelIndex_outside (k : ℕ) (s : Bool) (n : ℕ) (b : Bool) (l : TapeAddress)
    (h : ¬(s=true ∧ n=k)) : patchLabelIndex k ((s,n,b)::l) = (0,(s,n,b)::l) := by
  change (if s=true ∧ n=k then _ else _) = _
  rw [ite_eq_right h]

theorem patchLabelIndex_inj (k : ℕ) : Function.Injective (patchLabelIndex k) := by
  intro x y h
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons a l =>
      rcases a with ⟨s,n,b⟩
      by_cases hc : s=true ∧ n=k
      · rw [patchLabelIndex_inside k s n b l hc] at h
        exact (branchSidePort_nonzero b (congrArg Prod.fst h).symm).elim
      · rw [patchLabelIndex_outside k s n b l hc] at h
        exact congrArg Prod.snd h
  | cons a l =>
    rcases a with ⟨s,n,b⟩
    cases y with
    | nil =>
      by_cases hc : s=true ∧ n=k
      · rw [patchLabelIndex_inside k s n b l hc] at h
        exact (branchSidePort_nonzero b (congrArg Prod.fst h)).elim
      · rw [patchLabelIndex_outside k s n b l hc] at h
        exact congrArg Prod.snd h
    | cons c u =>
      rcases c with ⟨t,m,d⟩
      by_cases h1 : s=true ∧ n=k <;> by_cases h2 : t=true ∧ m=k
      · rw [patchLabelIndex_inside k s n b l h1,patchLabelIndex_inside k t m d u h2] at h
        have he := congrArg Prod.fst h
        have hb : b=d := by cases b <;> cases d <;> simp [branchSidePort] at he ⊢
        obtain ⟨rfl,rfl⟩ := h1
        obtain ⟨rfl,rfl⟩ := h2
        have hl : l=u := congrArg Prod.snd h
        rw [hb,hl]
      · rw [patchLabelIndex_inside k s n b l h1,patchLabelIndex_outside k t m d u h2] at h
        exact (branchSidePort_nonzero b (congrArg Prod.fst h)).elim
      · rw [patchLabelIndex_outside k s n b l h1,patchLabelIndex_inside k t m d u h2] at h
        exact (branchSidePort_nonzero d (congrArg Prod.fst h).symm).elim
      · rw [patchLabelIndex_outside k s n b l h1,patchLabelIndex_outside k t m d u h2] at h
        exact congrArg Prod.snd h

abbrev ThreeHalfLabels := (Fin 3 → TapeAddress → ℕ → Option Bool × Bool) × (Fin 3 → TapeAddress → Bool)

def physicalThreeLabels (δ : UnitInterval) : Measure ThreeHalfLabels :=
  (Measure.infinitePi (fun _ : Fin 3 => Measure.infinitePi (fun _ : TapeAddress => temporalSiteLabels δ))).prod
    (Measure.infinitePi (fun _ : Fin 3 => Measure.infinitePi (fun _ : TapeAddress => probeMeasure fairBitLaw)))

def readHalfLabelGroup (Z : ThreeHalfLabels) (i : Fin 3) : HalfClockLabels := (Z.1 i,Z.2 i)

def patchHalfLabels (k : ℕ) (Z : ThreeHalfLabels) : HalfClockLabels :=
  (fun a => Z.1 (patchLabelIndex k a).1 (patchLabelIndex k a).2,
    fun a => Z.2 (patchLabelIndex k a).1 (patchLabelIndex k a).2)

theorem physicalPatchLabels_exact (δ : UnitInterval) (k : ℕ) :
    Measure.map (patchHalfLabels k) (physicalThreeLabels δ) = isolatedLabelLaw δ := by
  let g := fun x : Fin 3 → TapeAddress → ℕ → Option Bool × Bool =>
    fun a : TapeAddress => x (patchLabelIndex k a).1 (patchLabelIndex k a).2
  let h := fun x : Fin 3 → TapeAddress → Bool =>
    fun a : TapeAddress => x (patchLabelIndex k a).1 (patchLabelIndex k a).2
  have h1 : Measurable g := Measurable.of_eval (fun a =>
    (measurable_pi_apply (patchLabelIndex k a).2).comp (measurable_pi_apply (patchLabelIndex k a).1))
  have h2 : Measurable h := Measurable.of_eval (fun a =>
    (measurable_pi_apply (patchLabelIndex k a).2).comp (measurable_pi_apply (patchLabelIndex k a).1))
  unfold physicalThreeLabels isolatedLabelLaw
  change Measure.map (Prod.map g h) _ = _
  rw [← Measure.map_prod_map _ _ h1 h2,iid_read_from_independent_arrays _ _ (patchLabelIndex_inj k),
    iid_read_from_independent_arrays _ _ (patchLabelIndex_inj k)]

theorem patchMarkedChildLabels (k : ℕ) (b : Bool) (Z : ThreeHalfLabels) :
    labelBelow (patchHalfLabels k Z) (true,k,b) = readHalfLabelGroup Z (branchSidePort b) := by
  simp only [labelBelow,patchHalfLabels,readHalfLabelGroup,patchLabelIndex,eq_self,true_and,ite_true]

theorem patchOffPathLabels (p : WholeStar) (Z : ThreeHalfLabels) (i : Fin 3)
    (rr : ChildHistoryFamily (gatherStar p)) (L : ℕ) :
    isolatedClock i L (gatherStar p,assembledHalf _ rr,patchHalfLabels p.1.1 Z) =
      isolatedClock i L (gatherStar p,assembledHalf _ rr,readHalfLabelGroup Z 0) := by
  let w := starClockWorld i _ rr (readHalfLabelGroup Z 0)
  let z := starClockWorld i _ rr (patchHalfLabels p.1.1 Z)
  have hz : z = relabelClock w z.2 := rfl
  have ha (l : TapeAddress) (hl : l ∈ boundedAddresses l.length (gatherStar p)) :
      patchLabelIndex p.1.1 l = (0,l) := by
    cases l with
    | nil => rfl
    | cons a l =>
      have hk := ((cons_mem_boundedAddresses l.length (gatherStar p) a l).mp hl).1
      rcases a with ⟨s,n,b⟩
      have hn : ¬(s=true ∧ n=p.1.1) := by
        rintro ⟨rfl,rfl⟩
        exact (Nat.lt_irrefl p.1.1) hk
      simp only [patchLabelIndex,hn,ite_false]
  have hl : LiveLabelsAgree w z.2 := by
    constructor
    · rintro ⟨j,l⟩ hj
      by_cases hji : j=i
      · subst j
        have hL : l ∈ boundedAddresses l.length (gatherStar p) := by simpa only [w,rootVariableExists,starClockWorld_own_bare] using hj
        simp only [z,w,isolateClockHalf,ite_true,patchHalfLabels,readHalfLabelGroup,ha l hL]
      · simp only [z,w,isolateClockHalf,hji,ite_false]
    · rintro ⟨j,l⟩ hj
      by_cases hji : j=i
      · subst j
        have hL : l ∈ boundedAddresses l.length (gatherStar p) := by simpa only [w,rootVariableExists,starClockWorld_own_bare] using hj
        simp only [z,w,isolateClockHalf,ite_true,patchHalfLabels,readHalfLabelGroup,ha l hL]
      · simp only [z,w,isolateClockHalf,hji,ite_false]
  change firstClock L (trueCavityReq z (actualClockHistory z L) none i) =
    firstClock L (trueCavityReq w (actualClockHistory w L) none i)
  have hm := liveLabels_rootQuery hl i L
  rw [← hz] at hm
  rw [hm]

#print axioms physicalPatchLabels_exact
#print axioms patchOffPathLabels
end Response.SATModel.EnergyBridge
