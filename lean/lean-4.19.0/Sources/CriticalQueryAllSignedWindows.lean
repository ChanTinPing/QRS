module

public import CriticalQueryCanonicalEarlyLaw
public import CriticalQueryObservedIntervalMGF
@[expose] public section

/-! Two-sided simultaneous signed concentration for every admissible short
interval of the actual chronological path, including later chosen ones. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

omit [Fintype V] [DecidableEq V] [Fintype I] in
private theorem sum_list_map_neg (g : V→ℝ) (xs : List V) :
    (xs.map (fun x=> -g x)).sum = -(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,neg_add_rev,add_comm]

omit [Fintype V] [Fintype I] in
private theorem centeredScore_negate (g : V→ℝ) (xs : List V) (U H : Finset V) (q : ℕ) :
    centeredScore (fun x=> -g x) xs U q H = -centeredScore g xs U q H := by
  unfold centeredScore rawScore
  simp only [neg_mul,sum_list_map_neg,mul_neg]
  ring

omit [Fintype I] [Fintype V] in
private theorem score_negate (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V→ℝ) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hs : List (Arrival (V:=V))) (z : Arrival (V:=V)) :
    predictableScore G (fun x=> -g x) schedule good hs z =
      -predictableScore G g schedule good hs z := by
  unfold predictableScore
  split
  · cases h : schedule hs <;> simp only [canonicalCenteredScore,centeredScore_negate,neg_zero]
  · exact neg_zero.symm

omit [Fintype I] [Fintype V] in
private theorem interval_negate (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V→ℝ) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (n : ℕ) (hs : List (Arrival (V:=V))) (tr : Path (Arrival (V:=V)) n) (off len : ℕ) :
    intervalScalar (innovationOnPath (predictableScore G (fun x=> -g x) schedule good) n hs tr) off len =
      -intervalScalar (innovationOnPath (predictableScore G g schedule good) n hs tr) off len := by
  simp only [intervalScalar,←sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : off+x<n
  · simp only [innovationOnPath,dite_eq_left h,score_negate]
  · simp [innovationOnPath,h]

local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem actual_simultaneous_two_sided_windows
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I→V→ℝ)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (b v L : ℝ) (W : ℕ) (hb : 0<b) (hv : 0<v) (hW : 0<W) (hL : 0≤L) (hLR : L≤v*(W:ℝ))
    (n : ℕ) (hs : List (Arrival (V:=V))) (hf : ∀ i x,|f i x|≤b)
    (hA : ∀ hist,good hist→BatchScoreCap G v (schedule hist)) :
    eventMass (pathLaw (fun h=>arrivalLaw G (schedule h)) hs n)
      (fun tr=>∃ (i : I) (off len : ℕ),len≤W ∧ off+len≤n ∧ intervalThreshold b v W L≤
        |intervalScalar (innovationOnPath (predictableScore G (f i) schedule good) n hs tr)
          off len|)≤(2*(Fintype.card I:ℝ)*((n:ℝ)+1)^2)*Real.exp (-L) := by
  classical
  let J := {j : I × Fin (n+1) × Fin (n+1) × Bool //
    j.2.2.1.val≤W ∧ j.2.1.val+j.2.2.1.val≤n}
  let g (j : J) (x : V) := if j.val.2.2.2 then -f j.val.1 x else f j.val.1 x
  let off (j : J) := j.val.2.1.val
  let len (j : J) := j.val.2.2.1.val
  have hg (j : J) (x : V) : |g j x|≤b := by
    simp only [g]
    split
    · rw [abs_neg]; exact hf _ _
    · exact hf _ _
  have h := simultaneous_actual_chronological_intervals G g schedule good off len b v W L
    hb hv (Nat.cast_pos.mpr hW) hL hLR n hs
    (fun j=>Nat.cast_le.mpr j.property.1) (fun j=>j.property.2) hg hA
  have hCard : (Fintype.card J:ℝ)≤2*(Fintype.card I:ℝ)*((n:ℝ)+1)^2 := by
    have hC : Fintype.card J≤Fintype.card (I × Fin (n+1) × Fin (n+1) × Bool) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hc := (Nat.cast_le (α:=ℝ)).mpr hC
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat] at hc
    exact hc.trans_eq (by ring)
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right hCard (Real.exp_nonneg _)))
  unfold eventMass
  apply sum_le_sum_of_subset_of_nonneg _ (fun tr _ _=>(pathLaw _ hs n).nonneg tr)
  intro tr ht
  obtain ⟨i,a,l,hl,han,hv⟩ := (mem_filter.mp ht).2
  have ha : a<n+1 := by omega
  have hn : l<n+1 := by omega
  let value := intervalScalar (innovationOnPath (predictableScore G (f i) schedule good) n hs tr) a l
  have hv' : intervalThreshold b v W L≤value ∨ intervalThreshold b v W L≤ -value := by
    by_cases sign : 0≤value
    · left; exact (abs_of_nonneg sign) ▸ hv
    · right; exact (abs_of_neg (lt_of_not_ge sign)) ▸ hv
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases hv' with hplus|hminus
  · let j : J := ⟨(i,⟨a,ha⟩,⟨l,hn⟩,false),hl,han⟩
    exact ⟨j,hplus⟩
  · let j : J := ⟨(i,⟨a,ha⟩,⟨l,hn⟩,true),hl,han⟩
    refine ⟨j,?_⟩
    change intervalThreshold b v W L ≤ intervalScalar
      (innovationOnPath (predictableScore G (fun x=> -f i x) schedule good) n hs tr) a l
    rw [interval_negate]
    exact hminus

#print axioms actual_simultaneous_two_sided_windows
end
end JSP960.CriticalQuery.FixedSample

/-! A single full-window probability bound simultaneously controls
every actual partial tape. No per-prefix probability losses are needed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {Z : Type*}

theorem time_read_of_takeTape (n m : ℕ) (hm : m≤n) (hs : List Z) (tr : Path Z n) (i : Fin m) :
    pathReadAt m hs (takeTape n m hm tr) i =
      pathReadAt n hs tr ⟨i.val,i.isLt.trans_le hm⟩ := by
  induction n generalizing m hs with
  | zero => exact (Nat.not_lt_zero _ (i.isLt.trans_le hm)).elim
  | succ n ih =>
    cases m with
    | zero => exact i.elim0
    | succ m =>
      refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · change pathReadAt (m+1) hs (takeTape (n+1) (m+1) hm tr) j.succ =
          pathReadAt (n+1) hs tr (Fin.succ ⟨j.val,j.isLt.trans_le (Nat.le_of_succ_le_succ hm)⟩)
        simpa only [takeTape,pathReadAt,Fin.cases_succ] using
          ih m (Nat.le_of_succ_le_succ hm) (tr.1::hs) tr.2 j

theorem interval_scalar_of_takeTape (d : List Z→Z→ℝ) (n m : ℕ) (hm : m≤n)
    (hs : List Z) (tr : Path Z n) (off len : ℕ) (hEnd : off+len≤m) :
    intervalScalar (innovationOnPath d m hs (takeTape n m hm tr)) off len =
      intervalScalar (innovationOnPath d n hs tr) off len := by
  unfold intervalScalar
  apply sum_congr rfl
  intro j hj
  have hJ := mem_range.mp hj
  have hjm : off+j<m := by omega
  simp only [innovationOnPath,dite_eq_left hjm,dite_eq_left (hjm.trans_le hm)]
  rw [time_read_of_takeTape]

#print axioms interval_scalar_of_takeTape
end
end JSP960.CriticalQuery.FixedSample
