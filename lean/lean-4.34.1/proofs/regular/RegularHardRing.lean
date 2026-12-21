module

public import RegularBanTrace
public import Response.Regular.PivotHard
@[expose] public section

/-! A strictly positive contribution outside the residual trace, for
every length at least three. Use a proper three-colouring of the ring
and force the two neighbouring hard messages at each star. -/
open Finset
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit

namespace Marked

variable {k n u L : ℕ} {p : ℝ} (g : FixedInput (Fin k) n p)

include g in
theorem star_nonneg (w : Star k (n+1)) : 0 ≤ starLaw p w := by
  apply div_nonneg _ g.star_pos.le
  split
  · exact prod_nonneg fun _ _ => (g.letter _).le
  exact le_rfl

include g in
theorem head_nonneg (a b : Option (Fin k)) : 0 ≤ headTable p n a b := by
  rw [← selected_site p (0 : Fin (n+1))]
  refine sum_nonneg fun w _ => ?_
  split
  · exact star_nonneg g w
  exact le_rfl

include g in
theorem kernel_nonneg (i j : Fin (n+1)) (v w : Star k (n+1)) :
    0 ≤ starKernel p k n i j v w := by
  unfold starKernel charge
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  split
  · exact inv_nonneg.mpr (head_nonneg g _ _)
  exact le_rfl

include g in
theorem kernel_pos (i j : Fin (n+1)) (v w : Star k (n+1))
    (hv : 0 < starLaw p v) (he : portPair w j = (portPair v i).swap) :
    0 < starKernel p k n i j v w := by
  unfold starKernel charge
  rw [ite_eq_left he]
  refine div_pos (inv_pos.mpr ?_) (by positivity)
  rw [← selected_site p i, Prod.mk.eta]
  have h := single_le_sum (s:=univ) (f := fun z : Star k (n+1) =>
    if portPair z i = portPair v i then starLaw p z else 0)
    (fun z _ => by split; exact star_nonneg g z; exact le_rfl) (mem_univ v)
  rw [ite_eq_left rfl] at h
  exact hv.trans_le h

private theorem proper (hk : 3 ≤ k) (hL : 2 < L+1) :
    ∃ c : Fin (L+1) → Fin k, ∀ i, c i ≠ c (i+1) := by
  let c (i : Fin (L+1)) : Fin k := ⟨if i.val = 0 then 2 else i.val%2,by split <;> omega⟩
  refine ⟨c,fun i he => ?_⟩
  have eq := congrArg Fin.val he
  change (if i.val = 0 then 2 else i.val%2) =
    (if (i+1).val = 0 then 2 else (i+1).val%2) at eq
  clear he
  by_cases hl : i = Fin.last L
  · subst i
    rw [Fin.last_add_one,Fin.val_zero,Fin.val_last] at eq
    split_ifs at eq <;> omega
  · have hs : (i+1).val = i.val+1 := by simp [Fin.val_add_one,hl]
    rw [hs] at eq
    split_ifs at eq <;> omega

private theorem hard_pair (a b c : Fin k) (hb : b ≠ a) (hc : c ≠ a)
    (hu : 2*k ≤ u) (g' : FixedInput (Fin k) (u+1) p) :
    ∃ w : Star k (u+2), 0 < starLaw p w ∧ Twin.menu w = {a} ∧
      portPair w 0 = (some a,some b) ∧ portPair w 1 = (some a,some c) := by
  obtain ⟨x,miss,twice⟩ := Pivot.hard_word (C:=Fin k) (n:=u) (by simpa) a
  let y : Star k (u+1) := Fin.cons (some c) x
  have my (i) : y i ≠ some a := by
    cases i using Fin.cases
    · exact fun h => hc (Option.some.inj h)
    · intro he
      exact miss _ he
  have ty (j) (hj : j ≠ a) : ∃ r s, r ≠ s ∧ y r = some j ∧ y s = some j := by
    obtain ⟨r,s,ne,hr,hs⟩ := twice j hj
    exact ⟨r.succ,s.succ,(Fin.succ_injective _).ne ne,by simpa [y],by simpa [y]⟩
  let w : Star k (u+2) := Fin.cons (some b) y
  have ok : Response.Regular.allowed (some a) (some b) := fun h => hb (Option.some.inj h)
  obtain ⟨live,hard⟩ := Pivot.hard_pivot a my ty _ ok
  change ∀ i, signal (without w i) = some a at hard
  refine ⟨w,?_,?_,?_,?_⟩
  · rw [starLaw,ite_eq_left live]
    exact div_pos (prod_pos fun _ _ => g'.letter _) g'.star_pos
  · ext t
    simp only [Twin.menu,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      by_contra ht
      obtain ⟨r,_,_,hr,_⟩ := ty t ht
      exact h r.succ (by simpa [w])
    · rintro rfl i
      cases i using Fin.cases
      · exact fun h => hb (Option.some.inj h)
      · rename_i i
        simpa [w] using my i
  · rw [portPair,hard]
    rfl
  · rw [portPair,hard]
    rfl

theorem hard_ring (hk : 3 ≤ k) (hL : 2 < L+1) (hu : 2*k ≤ u)
    (g' : FixedInput (Fin k) (u+1) p) :
    ∃ y : Fin (L+1) → Star k (u+2), ¬linked y ∧
      0 < (∏ i, starLaw p (y i)) *
        ringProduct p k (fun _ => 1) (fun _ => 0) y := by
  obtain ⟨c,hc⟩ := proper hk hL
  have hc' (i) : c (i-1) ≠ c i := by simpa using hc (i-1)
  choose y hy hm ho hi using fun i => hard_pair (c i) (c (i+1)) (c (i-1))
    (hc i).symm (hc' i) hu g'
  refine ⟨y,?_,mul_pos (prod_pos fun i _ => hy i) (prod_pos fun i _ => ?_)⟩
  · intro h
    obtain ⟨a,ha,hb⟩ := h 0
    rw [hm,mem_singleton] at ha hb
    exact hc 0 (ha.symm.trans hb)
  · apply kernel_pos g' _ _ _ _ (hy i)
    rw [hi,ho,add_sub_cancel_right]
    rfl

#print axioms hard_ring
end Marked
end Response.Regular.PairingLimit
