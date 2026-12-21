module

public import CriticalQueryTruePhysicalLedger
@[expose] public section

/-!
# Exceptional processed hidden centers: a maximum sampled degree bill
Every center already processed in the exploration is paid once by its
whole sample degree cubed. There are at most K such centers, rather
than the full host population available to genuinely hidden centers.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem root_pending (i : ℕ) (hi : i≤K) : FixedSample.pendingRoot (C.state i) := by
  induction i with
  | zero => simp [C.initial,initialState,FixedSample.pendingRoot]
  | succ i ih => exact (C.transitions i (by omega)).pendingRoot G S (ih (by omega))

theorem forced_common_center_processed (w : V) (i : ℕ) (hi : i∈C.neighborPops w)
    (hR : w∈(C.state i).roots) : w∈(C.state i).processed := by
  have hK := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
  rcases (C.root_pending i hK.le) w hR with hd|hq
  · exact hd
  · have ha := (mem_filter.mp hi).2
    have he : C.parent w i=w := by simp [parent,hq]
    exact (G.ne_of_adj ha he.symm).elim

theorem processed_card (i : ℕ) (hi : i≤K) : (C.state i).processed.card ≤ i := by
  have hh {T F : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o F) :
      F.processed.card≤T.processed.card+1 := by
    cases h with
    | pop => exact card_insert_le _ _
    | restart => exact Nat.le_succ _
  induction i with
  | zero => simp [C.initial,initialState]
  | succ i ih =>
    calc
      _ ≤ (C.state i).processed.card+1 := hh (C.transitions _ (by omega))
      _ ≤ i+1 := Nat.add_le_add_right (ih (by omega)) _

def centerCharge (w : V) (i : ℕ) : ℕ :=
  (if w∈(C.state i).roots then hitsNat G (C.liveTail i) w else 0) +
    hitsNat G (C.liveTail i) w * hitsNat G (C.state i).processed w +
    (hitsNat G (C.liveTail i) w).choose 2

theorem centerCharge_unprocessed (hS : S⊆P) (w : V) (hW : w∉(C.state K).processed) :
    (∑ i∈C.neighborPops w,C.centerCharge w i)≤(C.centerCertificates w).card := by
  have hNoRoot (i : ℕ) (hi : i∈C.neighborPops w) : w∉(C.state i).roots := by
    intro hR
    have ht := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact hW (C.processed_mono ht.le le_rfl (C.forced_common_center_processed w i hi hR))
  calc
    _ = ∑ i∈C.neighborPops w,(hitsNat G (C.liveTail i) w * hitsNat G (C.state i).processed w +
        (hitsNat G (C.liveTail i) w).choose 2) := by
      apply sum_congr rfl
      intro i hi
      simp [centerCharge,hNoRoot _ hi]
    _ ≤ _ := C.pop_charge_le hS w

theorem neighborPops_card_le (hS : S⊆P) (w : V) :
    (C.neighborPops w).card≤hitsNat G S w := by
  apply card_le_card_of_injOn (C.parent w)
  · intro i hi
    obtain ⟨hpop,ha⟩ := mem_filter.mp hi
    have hiK := mem_range.mp (mem_filter.mp hpop).1
    apply mem_filter.mpr
    exact ⟨C.retained_subset hS i hiK.le (mem_union_right _ (List.mem_toFinset.mpr (C.parent_live w i hpop))),ha⟩
  · exact (C.parent_inj hS w).mono (filter_subset _ _)

theorem centerCharge_any (hS : S⊆P) (w : V) (M : ℕ) (hM : hitsNat G S w≤M) :
    (∑ i∈C.neighborPops w,C.centerCharge w i)≤M*(M+2*M^2) := by
  have hCap (i : ℕ) (hi : i∈C.neighborPops w) : C.centerCharge w i≤M+2*M^2 := by
    have hiK := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have hSupp := C.retained_subset hS i hiK.le
    have hL : C.liveTail i⊆S := fun x hx=>hSupp
      (mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx))))
    have hD : (C.state i).processed⊆S := fun x hx=>hSupp (mem_union_left _ hx)
    have h1 : hitsNat G (C.liveTail i) w≤M := (card_le_card (filter_subset_filter _ hL)).trans hM
    have h2 : hitsNat G (C.state i).processed w≤M := (card_le_card (filter_subset_filter _ hD)).trans hM
    have hChoose (a : ℕ) : a.choose 2≤a*a := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hC := (hChoose (hitsNat G (C.liveTail i) w)).trans (Nat.mul_le_mul h1 h1)
    have hP := Nat.mul_le_mul h1 h2
    have hRoot : (if w∈(C.state i).roots then hitsNat G (C.liveTail i) w else 0)≤M := by
      split
      · exact h1
      · omega
    unfold centerCharge
    rw [pow_two,two_mul]
    omega
  calc
    _ ≤ ∑ i∈C.neighborPops w,(M+2*M^2) := sum_le_sum hCap
    _ = (C.neighborPops w).card*(M+2*M^2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((C.neighborPops_card_le hS w).trans hM)

theorem total_center_charge (hS : S⊆P) (M : ℕ) (hM : ∀ w∈P,hitsNat G S w≤M) :
    (∑ w∈P, ∑ i∈C.neighborPops w,C.centerCharge w i)≤K*(M*(M+2*M^2))+
      ∑ w∈P.filter (fun w=>w∉(C.state K).processed),(C.centerCertificates w).card := by
  let W := P.filter (fun w=>w∈(C.state K).processed)
  let U := P.filter (fun w=>w∉(C.state K).processed)
  have hP : P=W∪U := by ext x; simp [W,U]; tauto
  have hDU : Disjoint W U := disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hW : W.card≤K :=
    (card_le_card (fun x hx=>(mem_filter.mp hx).2)).trans (C.processed_card K le_rfl)
  have h1 : (∑ w∈W,∑ i∈C.neighborPops w,C.centerCharge w i)≤K*(M*(M+2*M^2)) := by
    calc
      _ ≤ ∑ w∈W,M*(M+2*M^2) := sum_le_sum fun w hw=>
        C.centerCharge_any hS w M (hM w (mem_filter.mp hw).1)
      _ = W.card*(M*(M+2*M^2)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hW
  have h2 : (∑ w∈U,∑ i∈C.neighborPops w,C.centerCharge w i)≤
      ∑ w∈U,(C.centerCertificates w).card :=
    sum_le_sum fun w hw=>C.centerCharge_unprocessed hS w (mem_filter.mp hw).2
  calc
    _ = ∑ w∈W∪U,∑ i∈C.neighborPops w,C.centerCharge w i :=
      congrArg (fun q : Finset V => ∑ w∈q,∑ i∈C.neighborPops w,C.centerCharge w i) hP
    _ = _ + _ := sum_union hDU
    _ ≤ _ := Nat.add_le_add h1 h2

#print axioms actual_center_certificate_bound
#print axioms total_center_charge
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
