module

public import Response.Regular.ColouredStep
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Coloured

variable {W A V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} {c : W → A} (D : Coloured c U t r) (src : W → V)

def branches (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | L+1 => d+d*branches d L

theorem branches_nn {d : ℝ} (hd : 0 ≤ d) (L : ℕ) : 0 ≤ branches d L := by
  induction L with
  | zero => exact le_rfl
  | succ L ih => exact add_nonneg hd (mul_nonneg hd ih)

include D in
set_option maxHeartbeats 600000 in
theorem reach_bound {d M : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ M) (L : ℕ)
    (deg : ∀ v, ((sockets src U v).card:ℝ) ≤ d) (f : floor c U (M+2*L))
    {i : W} (hi : i ∈ U) (v : V) :
    M * (reaches src U t r L i v).card ≤ branches d L * t.card := by
  induction L generalizing U t i with
  | zero =>
    have e : reaches src U t r 0 i v = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun ω hw => ?_
      obtain ⟨_,_,a,b,_⟩ := (mem_filter.mp hw).2
      exact (card_pos.mpr ⟨_,b⟩).not_ge a
    simp [e,branches]
  | succ L ih =>
    let S := U.erase i
    have m (j) (_hj : j ∈ S) :
        M * (∑ a ∈ sockets src (rest U i j) (src j),
          ((reaches src (rest U i j) (pinned t r i j) r L a v).card:ℝ)) ≤
        d * branches d L * (pinned t r i j).card := by
      have l : floor c (rest U i j) (M+2*L) := by
        have h := lower_filter (lower_filter f i) j
        rw [show M+2*((L+1:ℕ):ℝ)-1-1 = M+2*L by push_cast; ring] at h
        exact h
      have sub (x) : ((sockets src (rest U i j) x).card:ℝ) ≤ d := by
        exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
          ((erase_subset _ _).trans (erase_subset _ _))))) (deg x)
      rw [mul_sum]
      have a := sum_le_sum (s:=sockets src (rest U i j) (src j)) fun a ha =>
        ih (D.pin i j) sub l (mem_filter.mp ha).1
      rw [sum_const,nsmul_eq_mul] at a
      rw [mul_assoc]
      exact a.trans (mul_le_mul_of_nonneg_right (sub _) (mul_nonneg
        (branches_nn hd _) (Nat.cast_nonneg _)))
    have u := sum_le_sum (s:=S) fun j _ => D.pinned_step src (i:=i) (j:=j) (L:=L) v
    rw [D.pin_sum hi (reaches src U t r (L+1) i v) (filter_subset _ _),sum_add_distrib] at u
    refine (mul_le_mul_of_nonneg_left u hm).trans ?_
    rw [mul_add,branches,add_mul]
    refine add_le_add ?_ ?_
    · refine le_trans ?_ ((D.initial src hi v f).trans
        (mul_le_mul_of_nonneg_right (deg _) (Nat.cast_nonneg _)))
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (sum_nonneg fun _ _ => by split <;> positivity)
    · have a := sum_le_sum (s:=S) m
      rw [← mul_sum,← mul_sum,D.pin_sum hi _ Subset.rfl] at a
      exact a

end Response.Regular.Coloured
