module

public import CriticalQueryTrueResidualRootSizeTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem exact_sample_condition_on_root (U : Finset V) (k : ℕ) (v : V)
    (hv : v∈U) (hk : k≤(U.erase v).card) (f : Finset V→ℝ) :
    sliceMean U (k+1) (fun S=>if v∈S then f (S.erase v) else 0) =
      (((k:ℝ)+1)/U.card)*sliceMean (U.erase v) k f := by
  have H := sliceMean_restart U v k hv hk (fun S=>((k:ℝ)+1)*f S)
  rw [sliceMean_smul] at H
  calc
    _ = sliceMean U (k+1)
        (fun S=>if v∈S then (1/(S.card:ℝ))*(((k:ℝ)+1)*f (S.erase v)) else 0) := by
      unfold sliceMean
      congr 1
      apply sum_congr rfl
      intro S hS
      by_cases hp : v∈S
      · simp only [hp,if_true,(mem_powersetCard.mp hS).2,Nat.cast_succ]
        field_simp
      · simp [hp]
    _ = _ := H.trans (by ring)

/-- The proper union bound costs at most the retained quota k+1,
not the size of the whole conditional host. Each root's tail is
charged under its actual uniform conditional slice. -/
theorem exact_sample_root_union (U : Finset V) (k : ℕ)
    (hU : U.Nonempty) (F : Finset V→V→Prop) [∀ S,DecidablePred (F S)] (t : ℝ)
    (hk : k+1≤U.card)
    (hTail : ∀ v∈U,sliceMean (U.erase v) k
      (fun S=>if F (insert v S) v then (1:ℝ) else 0)≤t) :
    sliceMean U (k+1) (fun S=>if ∃ v∈S,F S v then (1:ℝ) else 0)≤
      ((k:ℝ)+1)*t := by
  classical
  let A := fun v S=>if v∈S then (if F S v then (1:ℝ) else 0) else 0
  have hU0 : (0:ℝ)<U.card := by exact_mod_cast card_pos.mpr hU
  have hDom :
      sliceMean U (k+1) (fun S=>if ∃ v∈S,F S v then (1:ℝ) else 0)≤
        sliceMean U (k+1) (fun S=>∑ v∈U,A v S) := by
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro S hS
    have hSub := (mem_powersetCard.mp hS).1
    by_cases hp : ∃ v∈S,F S v
    · obtain ⟨v,hv,hF⟩ := hp
      have H := single_le_sum (f:=fun v=>A v S) (s:=U)
        (fun x _=>by dsimp only [A]; split <;> (try split) <;> positivity) (hSub hv)
      simpa [A,hv,hF,show ∃ v∈S,F S v from ⟨v,hv,hF⟩] using H
    · rw [if_neg hp]
      exact sum_nonneg (fun x _=>by dsimp only [A]; split <;> (try split) <;> positivity)
  rw [sliceMean_sum] at hDom
  apply hDom.trans
  have hRoot (v : V) (hv : v∈U) : sliceMean U (k+1) (A v)≤(((k:ℝ)+1)/U.card)*t := by
    have hCard := card_erase_add_one hv
    have hkr : k≤(U.erase v).card := by omega
    have hE : A v=(fun S=>if v∈S then (if F (insert v (S.erase v)) v then (1:ℝ) else 0) else 0) := by
      funext S
      by_cases h : v∈S <;> simp [A,h,insert_erase]
    rw [hE,exact_sample_condition_on_root U k v hv hkr (fun T=>if F (insert v T) v then (1:ℝ) else 0)]
    exact mul_le_mul_of_nonneg_left (hTail v hv) (by positivity)
  exact (sum_le_sum hRoot).trans_eq (by rw [sum_const,nsmul_eq_mul]; field_simp)

end
end JSP960.CriticalQuery.FixedSample
