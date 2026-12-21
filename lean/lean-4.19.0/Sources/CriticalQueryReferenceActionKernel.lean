module

public import CriticalQueryReferenceActionMarks
public import CriticalQueryReferenceVisibleCount
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def referenceActionKnownOut (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (s : RefFIFOState V) (y : Finset V→Bool) : VisibleFIFOReport J W := by
  classical
  let A := R\s.found
  let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  exact if g s ∧ s.processed.card<R.card then
    match s.queue.head? with
    | none => none
    | some v => some (referenceVisibleReport (bin s) W A.card
        (fun i z => y {(I.symm i).val,referenceMarkEndpoint v s.queue.tail.toFinset z}))
  else none

def referenceActionOut (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (i : ℕ) (y : Finset V→Bool) : VisibleFIFOReport J W :=
  referenceActionKnownOut R g W bin (referenceActionState R g y i) y

def referenceNoneAction (W : ℕ) : FiniteLaw (VisibleFIFOReport J W) :=
  mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _ => none)

def referenceActionFineKernel (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (s : RefFIFOState V) : FiniteLaw (VisibleFIFOReport J W) := by
  classical
  let A := R\s.found
  exact if g s ∧ s.processed.card<R.card then
    match s.queue.head? with
    | none => referenceNoneAction W
    | some _ => mapLaw (referenceVisibleReportLaw (bin s) q hp hq W A.card) some
  else referenceNoneAction W

theorem referenceNoneAction_event (W : ℕ) (E : VisibleFIFOReport J W→Prop) [DecidablePred E] :
    eventProb (referenceNoneAction W) E=if E none then 1 else 0 := by
  classical
  unfold referenceNoneAction
  rw [reference_event_mapLaw]
  unfold eventProb
  by_cases he : E none <;> simp [he,Function.comp_def,nilLaw]

theorem reference_action_output_given_augmented_tape
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (x : Finset V→Bool) (E : VisibleFIFOReport J W→Prop) [DecidablePred E] :
    let F := referenceActionAugmentedTape R g i
    let t := referenceActionState R g x i
    let p := bitField (E:=Finset V) q hp.le hq.le
    eventProb p (fun y => F y=F x∧E (referenceActionOut R g W bin i y)) =
      eventProb p (fun y => F y=F x)*eventProb (referenceActionFineKernel R g W q hp.le hq.le bin t) E := by
  classical
  dsimp only
  let G := referenceActionAugmentedTape R g i
  let t := referenceActionState R g x i
  let p := bitField (E:=Finset V) q hp.le hq.le
  let Z (y : Finset V→Bool) := G y=G x
  let Q (y : Finset V→Bool) := referenceActionKnownOut R g W bin t y
  have hSt : (fun y => Z y∧E (referenceActionOut R g W bin i y)) = (fun y => Z y∧E (Q y)) := by
    funext y
    apply propext
    constructor <;> rintro ⟨hy,hE⟩
    · refine ⟨hy,?_⟩
      have h := referenceActionState_known R g i y x (congrArg Prod.fst hy)
      simpa only [referenceActionOut,Q,h] using hE
    · refine ⟨hy,?_⟩
      have h := referenceActionState_known R g i y x (congrArg Prod.fst hy)
      simpa only [referenceActionOut,Q,h] using hE
  change eventProb p (fun y => Z y∧E (referenceActionOut R g W bin i y))=
    eventProb p Z*eventProb (referenceActionFineKernel R g W q hp.le hq.le bin t) E
  rw [hSt]
  have hNone (hQ : ∀ y,Q y=none)
      (hk : referenceActionFineKernel R g W q hp.le hq.le bin t=referenceNoneAction W) :
      eventProb p (fun y => Z y∧E (Q y)) =
        eventProb p Z * eventProb (referenceActionFineKernel R g W q hp.le hq.le bin t) E := by
    rw [hk,referenceNoneAction_event]
    simp_rw [hQ]
    by_cases he : E none <;> simp [he,eventProb]
    exact sum_congr rfl (fun y _ => by by_cases hy : Z y <;> simp [hy])
  by_cases hG : g t ∧ t.processed.card<R.card
  · cases hQ : t.queue with
    | nil =>
      apply hNone
      · intro y
        simp [Q,referenceActionKnownOut,hG,hQ]
      · simp [referenceActionFineKernel,hG,hQ]
    | cons v S =>
      let A := R\t.found
      let D := t.queue.tail.toFinset
      let n := referenceActionTime R g x i
      let M := referenceActionSupplement R g x i
      let I := Fintype.equivFinOfCardEq (Fintype.card_coe A)
      let Z₀ (y : Finset V→Bool) := (referenceFullFIFO R).readTrace y n refFIFOStart=
        (referenceFullFIFO R).readTrace x n refFIFOStart ∧ ∀ e∈M,y e=x e
      have hE : Z=Z₀ := funext fun y => propext (referenceActionAugmentedTape_fiber R g i x y)
      have hPos : 0<eventProb p Z₀ :=
        eventProb_of_positive_atom _ _ x ⟨rfl,fun _ _ => rfl⟩ (er_bit_atom_positive hp hq x)
      have hC := referenceActionState_clean R g x i
      change RefFIFOBatchClean R t at hC
      have hN := List.nodup_cons.mp (hQ ▸ hC.nodup)
      have hD : v∉D := by simp [D,hQ,hN.1]
      have hBset : insert v D=t.queue.toFinset := by simp [D,hQ]
      have hB : insert v D⊆t.found := by rw [hBset,hC.all]; exact subset_union_right
      have hBP : Disjoint (insert v D) t.processed := by rw [hBset]; exact hC.disjoint.symm
      have hA : Disjoint A t.found := sdiff_disjoint
      have hAP : Disjoint A t.processed := disjoint_of_subset_right hC.procSub hA
      have hM : ∀ e∈M,e⊆t.found := referenceActionSupplement_internal R g x i
      have hh := reference_fifo_physical_visible_conditional R R.toList (R.card+1) n W q hp hq
        x M A D v hD (bin t) hC.scan hM hA hB hAP hBP (fun z => E (some z))
      have hAdj := (div_eq_iff hPos.ne').mp hh
      let row (y : Finset V→Bool) := referenceVisibleReport (bin t) W A.card
        (fun k z => y {(I.symm k).val,referenceMarkEndpoint v D z})
      change eventProb p (fun y => Z₀ y∧E (some (row y))) =
        eventProb (referenceVisibleReportLaw (bin t) q hp.le hq.le W A.card) (E∘some)*
          eventProb p Z₀ at hAdj
      have hOut (y : Finset V→Bool) : Q y=some (row y) := by
        simp [Q,referenceActionKnownOut,hG,hQ,row,A,I,D]
      rw [hE]
      simp_rw [hOut]
      unfold referenceActionFineKernel
      simp only [hG,if_true,hQ,List.head?_cons,true_and]
      rw [reference_event_mapLaw]
      exact hAdj.trans (mul_comm _ _)
  · apply hNone
    · intro y; simp [Q,referenceActionKnownOut,hG]
    · simp [referenceActionFineKernel,hG]

end
end JSP960.CriticalQuery.Reference
