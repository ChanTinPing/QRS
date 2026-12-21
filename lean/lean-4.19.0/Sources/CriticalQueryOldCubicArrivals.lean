module

public import CriticalQueryActualOldSquareBill
public import CriticalQueryActualTraceRead
public import CriticalQueryRareActiveTail
@[expose] public section

/-!
# True cubic tally from stopped neighborhood arrivals
Only labels never processed are paid via the ordinary rare factorial
rate. For the at most K actually processed labels the maximum sampled
degree pays them separately, avoiding any own-row codegree assumption.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem countArrivals_eq_sum {Z : Type*} (inc : List Z→Z→ℕ) (n : ℕ)
    (hs : List Z) (tr : Path Z n) :
    countArrivals inc n hs tr=∑ j : Fin n,birthsOnPath inc n hs tr j := by
  induction n generalizing hs with
  | zero => simp [countArrivals]
  | succ n ih =>
    rw [countArrivals,Fin.sum_univ_succ,ih (tr.1::hs) tr.2]
    simp only [birthsOnPath,Fin.cases_zero,Fin.cases_succ]

omit [Fintype V] in
theorem TrueChronology.known_neighbor_births (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K) (hS : S⊆P) (w : V) :
    (hostHits G w (knownRetained (C.state K))).card =
       ∑ j : Fin K,(hostHits G w (C.births j.val)).card := by
  rw [C.known_union hS K le_rfl]
  have he : hostHits G w ((range K).biUnion C.births)=
      (range K).biUnion (fun j=>hostHits G w (C.births j)) := by
    ext z
    simp only [hostHits,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨j,hj,hz⟩,ha⟩
      exact ⟨j,hj,hz,ha⟩
    · rintro ⟨j,hj,hz,ha⟩
      exact ⟨⟨j,hj,hz⟩,ha⟩
  rw [he,card_biUnion]
  · exact (Fin.sum_univ_eq_sum_range (fun j=>(hostHits G w (C.births j)).card) K).symm
  · intro i hi j hj hne
    have hI : i<K := mem_range.mp (show i∈range K from hi)
    have hJ : j<K := mem_range.mp (show j∈range K from hj)
    have hd : Disjoint (C.births i) (C.births j) := by
      rcases lt_or_gt_of_ne hne with hi'|hj'
      · exact C.births_disjoint hS i j hi' hJ
      · exact (C.births_disjoint hS j i hj' hI).symm
    exact disjoint_of_subset_right (filter_subset _ _) (disjoint_of_subset_left (filter_subset _ _) hd)

omit [Fintype V] in
theorem TrueChronology.cubic_tally_with_guard (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K) (hS : S⊆P) (M : ℕ)
    (hM : ∀ w∈P,hitsNat G S w≤M) (before : V→ℕ)
    (hBefore : ∀ w∈P,w∉(C.state K).processed→
      (hostHits G w (knownRetained (C.state K))).card≤before w) :
    C.cubicTally K≤(K:ℝ)*(M.choose 3:ℝ)+∑ w∈P,(before w |>.choose 3:ℝ) := by
  let W := P.filter (fun w=>w∈(C.state K).processed)
  let U := P.filter (fun w=>w∉(C.state K).processed)
  have hP : P=W∪U := by ext z; simp [U,W]; tauto
  have hDU : Disjoint W U := disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hW : W.card≤K :=
    (card_le_card (fun z hz=>(mem_filter.mp hz).2)).trans (C.processed_card K le_rfl)
  have hD : (C.state K).processed⊆knownRetained (C.state K) := subset_union_left
  have hDs := hD.trans (C.retained_subset hS K le_rfl)
  let score : V→ℝ := fun w => (hitsNat G (C.state K).processed w |>.choose 3:ℝ)
  have h1 : ∑ w∈W,score w ≤ (K:ℝ)*(M.choose 3:ℝ) := by
    have hCap (w : V) (hw : w∈W) : score w≤(M.choose 3:ℝ) := by
      have hh := card_le_card (filter_subset_filter (G.Adj w) hDs)
      exact (Nat.cast_le (α:=ℝ)).2 (Nat.choose_le_choose 3 (hh.trans (hM w (mem_filter.mp hw).1)))
    apply (sum_le_sum hCap).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by positivity)
  have h2 : ∑ w∈U,score w≤∑ w∈P,(before w |>.choose 3:ℝ) := by
    have hl (w : V) (hw : w∈U) : score w≤(before w |>.choose 3:ℝ) := by
      have hh := card_le_card (filter_subset_filter (G.Adj w) hD)
      exact (Nat.cast_le (α:=ℝ)).2 (Nat.choose_le_choose 3 (hh.trans
        (hBefore w (mem_filter.mp hw).1 (mem_filter.mp hw).2)))
    exact (sum_le_sum hl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _=>by positivity)
  calc
    C.cubicTally K = ∑ w∈W∪U,score w := congrArg (fun q : Finset V=>∑ w∈q,score w) hP
    _ = (∑ w∈W,score w)+∑ w∈U,score w := sum_union hDU
    _ ≤ _ := add_le_add h1 h2

theorem true_arrival_third_moment (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] (B a : ℝ)
    (hB : 0≤B) (ha : 0≤a) (h : ∀ hs,good hs→ActionBudget G w B a (schedule hs))
    (K : ℕ) (hs : List (Arrival (V:=V))) :
    pathMean (pathLaw (fun hist=>arrivalLaw G (schedule hist)) hs K)
       (fun tr=>(countArrivals (stoppedArrivals G w good) K hs tr |>.choose 3:ℝ))
       ≤expCoeff ((K:ℝ)*a) 3 := by
  have hh := adaptive_factorial_arrivals (fun hs=>arrivalLaw G (schedule hs))
    (stoppedArrivals G w good) (fun _=>a) (fun _=>ha) 3
    (fun hist t j _=>stopped_true_factorial G w schedule good B a hB ha h hist j)
    K 0 hs 3 le_rfl
  have he : ∀ n t,totalRate (fun _=>a) n t=(n:ℝ)*a := by
    intro n t
    induction n generalizing t with
    | zero => simp [totalRate]
    | succ n ih => rw [totalRate,ih,Nat.cast_succ]; ring
  simpa only [he] using hh

#print axioms TrueChronology.cubic_tally_with_guard
#print axioms true_arrival_third_moment
end
end JSP960.CriticalQuery.FixedSample
