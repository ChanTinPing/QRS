module

public import CriticalQueryFIFOCohorts
public import Mathlib.Tactic
@[expose] public section

/-!
# Finite signed generation-prefix propagation for the actual FIFO queue
The new signed test at a parent is a deterministic linear push-forward,
not a statement about uniform sampled labels. A bounded incomplete parent
batch and the centered interval score are charged at each descent.
-/
namespace JSP960.CriticalQuery.FIFO
variable {V : Type*}
noncomputable section

def weight (h : V → ℝ) (L : List V) : ℝ := (L.map h).sum

theorem weight_append (h : V → ℝ) (A B : List V) :
    weight h (A++B) = weight h A + weight h B := by
  simp [weight]

theorem weight_abs_le (h : V → ℝ) (A : List V) (b : ℝ)
    (hh : ∀ x ∈ A, |h x| ≤ b) : |weight h A| ≤ A.length*b := by
  induction A with
  | nil => simp [weight]
  | cons a as ih =>
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have ha := hh a (by simp)
    have ht := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    exact (abs_add_le _ _).trans ((add_le_add ha ht).trans_eq (by ring))

def childList (P : List (V × List V)) : List V := (P.map Prod.snd).flatten
def parentList (P : List (V × List V)) : List V := P.map Prod.fst

/-- Lift the cohort prefix splitting to actual ordered parent/batch pairs. -/
theorem child_prefix_pairs (P : List (V × List V)) (l L : ℕ)
    (hL : ∀ b ∈ P, b.2.length ≤ L) :
    ∃ (done rem : List (V × List V)) (partialBatch : List V),
      P = done++rem ∧ partialBatch.length ≤ L ∧
        (∀ x ∈ partialBatch, x ∈ childList P) ∧
        (childList P).take l = childList done ++ partialBatch := by
  induction P generalizing l with
  | nil => exact ⟨[],[],[],rfl,Nat.zero_le _,by simp,by simp [childList]⟩
  | cons g gs ih =>
    by_cases hl : l ≤ g.2.length
    · refine ⟨[],g::gs,g.2.take l,rfl,?_,?_,?_⟩
      · exact (List.length_take_le _ _).trans (hl.trans (hL g (by simp)))
      · intro x hx
        change x ∈ g.2 ++ childList gs
        exact List.mem_append_left _ (List.mem_of_mem_take hx)
      · change (g.2 ++ childList gs).take l = _
        rw [List.take_append_of_le_length hl]
        rfl
    · have hle : g.2.length ≤ l := by omega
      obtain ⟨done,rem,part,hP,hpart,hm,he⟩ := ih (l-g.2.length)
        (fun b hb => hL b (List.mem_cons_of_mem _ hb))
      refine ⟨g::done,rem,part,by simp only [List.cons_append,hP],hpart,?_,?_⟩
      · intro x hx
        change x ∈ g.2 ++ childList gs
        exact List.mem_append_right _ (hm x hx)
      · change (g.2 ++ childList gs).take l = (g.2++childList done)++part
        rw [List.take_append_eq_append_take,List.take_of_length_le hle,he,List.append_assoc]

/-- New cohort prefix = preceding processing interval score up to centered
batch error plus the known uniform cost of one incomplete child list. -/
theorem one_cohort_step (before : List V) (P : List (V × List V))
    (l L : ℕ) (f g : V → ℝ) (b ε : ℝ)
    (hPar : ∃ later, before = parentList P ++ later)
    (hSize : ∀ batch ∈ P, batch.2.length ≤ L)
    (hb : 0 ≤ b) (hB : ∀ x ∈ childList P, |f x| ≤ b)
    (hDrive : ∀ done rest, P=done++rest →
      |weight f (childList done)-weight g (parentList done)| ≤ ε) :
    ∃ k, |weight f ((childList P).take l)-weight g (before.take k)| ≤ ε+L*b := by
  obtain ⟨done,rest,part,hP,hL,hm,ht⟩ := child_prefix_pairs P l L hSize
  obtain ⟨later,hl⟩ := hPar
  refine ⟨(parentList done).length,?_⟩
  have hTake : before.take (parentList done).length = parentList done := by
    rw [hl,hP]
    simp only [parentList,List.map_append,List.append_assoc]
    rw [List.take_append_of_le_length le_rfl,List.take_length]
  rw [ht,hTake,weight_append]
  have he : weight f (childList done)+weight f part-weight g (parentList done) =
      (weight f (childList done)-weight g (parentList done))+weight f part := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add (hDrive done rest hP)
  apply (weight_abs_le f part b (fun x hx => hB x (hm x hx))).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hb

/-- Fixed-depth smoothing: every prefix of each adjacent cohort is compared
to some prefix of its predecessor. This is deliberately indexed backwards,
so source label alternatives are kept simultaneous. -/
theorem prefix_propagation (C : ℕ → List V) (test : ℕ → V → ℝ)
    (ε : ℝ) (s j l : ℕ)
    (h : ∀ i < j+s, ∀ a, ∃ a',
        |weight (test i) ((C i).take a)-weight (test (i+1)) ((C (i+1)).take a')| ≤ ε) :
    ∃ a, |weight (test j) ((C j).take l)-weight (test (j+s)) ((C (j+s)).take a)| ≤ s*ε := by
  induction s generalizing j l with
  | zero => exact ⟨l,by simp⟩
  | succ s ih =>
    obtain ⟨l0,h0⟩ := h j (by omega) l
    have hJ : j+1+s = j+(s+1) := by omega
    obtain ⟨l1,h1⟩ := ih (j+1) l0 (by rw [hJ]; exact h)
    rw [hJ] at h1
    refine ⟨l1,?_⟩
    apply (abs_sub_le _ (weight (test (j+1)) ((C (j+1)).take l0)) _).trans
    exact (add_le_add h0 h1).trans_eq (by push_cast; ring)

theorem segment_score_le_two_prefix (h : V → ℝ) (C : List V) (off len : ℕ) (b : ℝ)
    (hb : ∀ k, |weight h (C.take k)| ≤ b) :
    |weight h (segment C off len)| ≤ 2*b := by
  have hh : C.take (off+len) = C.take off ++ segment C off len := by
    exact List.take_add
  have he : weight h (segment C off len) =
      weight h (C.take (off+len))-weight h (C.take off) := by
    rw [hh,weight_append]
    ring
  rw [he]
  have h0 := abs_sub_le (weight h (C.take (off+len))) 0 (weight h (C.take off))
  simp only [sub_zero,zero_sub,abs_neg] at h0
  exact h0.trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))

theorem two_cohort_score_le (h : V → ℝ) (curr next : List V) (off len : ℕ) (b : ℝ)
    (hcurr : ∀ k, |weight h (curr.take k)| ≤ b)
    (hnext : ∀ k, |weight h (next.take k)| ≤ b) :
    |weight h (segment (curr++next) off len)| ≤ 4*b := by
  rw [segment_split,weight_append]
  apply (abs_add_le _ _).trans
  exact (add_le_add (segment_score_le_two_prefix h curr _ _ b hcurr)
    (segment_score_le_two_prefix h next _ _ b hnext)).trans_eq (by ring)

#print axioms one_cohort_step
#print axioms prefix_propagation
#print axioms two_cohort_score_le
end
end JSP960.CriticalQuery.FIFO

