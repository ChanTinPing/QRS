module

public import CriticalQueryActualLateReferenceRosterKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem reference_graph_agrees_inside_pair_roster
    (U : Finset V) (x y : Finset V→Bool)
    (h : ∀ e∈U.powersetCard 2,x e=y e) :
    referenceRosterGraph U x=referenceRosterGraph U y := by
  ext a b
  change (a∈U ∧ b∈U ∧ a≠b ∧ x {a,b}=true)↔(a∈U ∧ b∈U ∧ a≠b ∧ y {a,b}=true)
  by_cases h1 : a∈U ∧ b∈U ∧ a≠b
  · have h2 : ({a,b} : Finset V)∈U.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset h1.1 (singleton_subset_iff.mpr h1.2.1),by simp [h1.2.2]⟩
    rw [h _ h2]
  · constructor <;> intro a <;> exact (h1 ⟨a.1,a.2.1,a.2.2.1⟩).elim

omit [Fintype V] in
theorem reference_internal_pairs_agree (U : Finset V) (x y : Finset V→Bool)
    (h : ∀ e∈U.powersetCard 2,x e=y e) :
    literalInducedPairs (referenceRosterGraph U x) U=literalInducedPairs (referenceRosterGraph U y) U := by
  ext ab
  rcases ab with ⟨a,b⟩
  by_cases h1 : a∈U ∧ b∈U ∧ a≠b
  · have h2 : ({a,b} : Finset V)∈U.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset h1.1 (singleton_subset_iff.mpr h1.2.1),by simp [h1.2.2]⟩
    simp [literalInducedPairs,referenceRosterGraph,h _ h2]
  · have h0 : ¬(a∈U ∧ b∈U ∧ a≠b) := h1
    simp only [literalInducedPairs,mem_filter,Finset.mem_product,Prod.fst,Prod.snd,referenceRosterGraph]
    constructor <;> intro h <;> exact (h0 ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩).elim

omit [Fintype V] [DecidableEq V] in
theorem reference_zero_bits_triangle_free (U : Finset V) :
    erTriangleFree U (fun _=>false) := by
  intro t ht hp
  have hC := triangleMask_card ht
  obtain ⟨e,he⟩:=card_pos.mp (by rw [hC]; decide)
  exact Bool.noConfusion (hp e he)

theorem reference_remaining_bits_factor
    (U : Finset V) (q : ℝ) (hq : 0≤q) (h1 : q≤1)
    (H : (Finset V→Bool)→Prop)
    (hH : ∀ x y : Finset V→Bool,(∀ e∈U.powersetCard 2,x e=y e)→(H x↔H y)) :
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    eventProb (bitField (E:=Finset V) q hq h1) H=
      eventProb (bitField (E:={e // e∉P}) q hq h1) (fun x=>H (inflateRemainder P x)) := by
  classical
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  let p := bitField (E:=Finset V) q hq h1
  let B := fun x : {e // e∉P}→Bool=>H (inflateRemainder P x)
  have he := eventProb_bit_split P q hq h1 (fun _=>True) B
  dsimp only at he
  rw [eventProb_true,one_mul] at he
  have hB : (fun w : Finset V→Bool=>True ∧ B ((split (fun e=>e∈P) w).2))=H := by
    funext w
    apply propext
    simp only [true_and,B]
    apply hH
    intro e he
    have hN : e∉P := fun hh=>(mem_sdiff.mp hh).2 he
    simp [inflateRemainder,hN,split]
  change eventProb p H=eventProb (bitField (E:={e // e∉P}) q hq h1) B
  calc
    _=eventProb p (fun w=>True∧B ((split (fun e=>e∈P) w).2)) := congrArg (eventProb p) hB.symm
    _=_ := he

set_option maxHeartbeats 1050000 in
theorem reference_first_late_empty_canonical_remainder
    {I : Type*} [Fintype I] [DecidableEq I] (R : Finset V) (W K T j : ℕ)
    (hW : R.card≤W+2) (hj : j≤T) (hT : T≤R.card)
    (x : Finset V→Bool) (hTF : erTriangleFree R x)
    (hStop : firstLateEmpty K T (refMacroCountPath R W T x)=some j)
    (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (f : I↪V)
    (hf : (univ : Finset I).map f=(R\(referenceActionState R (fun _=>True) x j).found))
    (H : Finset (I×I)→Prop) :
    let U := R\(referenceActionState R (fun _=>True) x j).found
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let p₀ := bitField (E:=Finset I) q hq.le hq1.le
    let A (y : Finset V→Bool) := referenceActionTape R (fun _=>True) j y=referenceActionTape R (fun _=>True) j x ∧
      firstLateEmpty K T (refMacroCountPath R W T y)=some j
    let E (y : Finset V→Bool) := H (readEnumerationPairs f (literalInducedPairs (referenceRosterGraph U y) U))
    let E₀ (y : Finset I→Bool) := H (literalInducedPairs (referenceRosterGraph univ y) univ)
    eventProb p (fun y=>A y ∧ (erTriangleFree R y ∧ E y))/eventProb p (fun y=>A y∧erTriangleFree R y)=
      eventProb p₀ (fun y=>erTriangleFree univ y ∧ E₀ y)/eventProb p₀ (erTriangleFree univ) := by
  classical
  let U := R\(referenceActionState R (fun _=>True) x j).found
  let P := (univ : Finset (Finset V))\U.powersetCard 2
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let p₁ := bitField (E:={e // e∉P}) q hq.le hq1.le
  let A := fun y : Finset V→Bool=>erTriangleFree U (inflateRemainder P (fun e=>y e.val))
  let E := fun y : Finset V→Bool=>H (readEnumerationPairs f (literalInducedPairs (referenceRosterGraph U y) U))
  let B := fun y : {e // e∉P}→Bool=>E (inflateRemainder P y)
  have hEq (y : Finset V→Bool) (e : Finset V) (he : e∈U.powersetCard 2) :
      inflateRemainder P (fun a=>y a.val) e=y e := by
    have hN : e∉P := fun h=>(mem_sdiff.mp h).2 he
    simp [inflateRemainder,hN]
  have hBE (y : Finset V→Bool) : B (fun e=>y e.val) ↔ E y := by
    unfold B E
    rw [reference_internal_pairs_agree U _ _ (hEq y)]
  have hPos : 0<eventProb p₁ (fun y=>erTriangleFree U (inflateRemainder P y)) := by
    let z : {e // e∉P}→Bool := fun _=>false
    have h0 : inflateRemainder P z=(fun _=>false) := by funext a; simp [inflateRemainder,z]
    refine eventProb_of_positive_atom p₁ _ z ?_ (er_bit_atom_positive hq hq1 z)
    rw [h0]
    exact reference_zero_bits_triangle_free U
  have hPost := reference_first_late_empty_conditional_residual R W K T j hW hj hT x hTF hStop q hq hq1 hPos B
  dsimp only
  let Z := fun y=>referenceActionTape R (fun _=>True) j y=referenceActionTape R (fun _=>True) j x ∧
    firstLateEmpty K T (refMacroCountPath R W T y)=some j
  change eventProb p (fun y=>Z y ∧ (erTriangleFree R y ∧ B (fun e=>y e.val))) /
    eventProb p (fun y=>Z y∧erTriangleFree R y)=
    eventProb p₁ (fun y=>erTriangleFree U (inflateRemainder P y) ∧ B y) /
      eventProb p₁ (fun y=>erTriangleFree U (inflateRemainder P y)) at hPost
  simp_rw [hBE] at hPost
  refine hPost.trans ?_
  have hF := reference_remaining_bits_factor U q hq.le hq1.le (fun y=>erTriangleFree U y ∧ E y)
    (fun a b h=>by
      apply and_congr (erTriangleFree_congr_inside U a b h)
      unfold E
      rw [reference_internal_pairs_agree U a b h])
  have hD := reference_remaining_bits_factor U q hq.le hq1.le (erTriangleFree U)
    (erTriangleFree_congr_inside U)
  dsimp only at hF hD
  rw [←hF,←hD]
  simpa only [hf] using reference_roster_labelled_tf_common_conditional f univ q hq.le hq1.le H

#print axioms reference_first_late_empty_canonical_remainder
end
end JSP960.CriticalQuery.FixedSample
