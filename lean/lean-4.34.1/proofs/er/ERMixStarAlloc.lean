module

public import ERMixStar
public import ERMixMoments
@[expose] public section

/-! The uniform allocation is a partition of the validity event.
Removing ties gives a deterministic pair-absence error. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

theorem allocation_sum (w : State k) : ∑ a, allocation a w = ER.live w := by
  unfold allocation ER.live
  rw [← sum_filter,show univ.filter (fun a => a ∈ w) = w by ext; simp,
    sum_const,nsmul_eq_mul]
  by_cases h : w.card = 0
  · simp [h]
  rw [ite_eq_right h,mul_div_cancel₀ _ (by exact_mod_cast h : (w.card:ℝ) ≠ 0)]

theorem alloc_total (ps : List (Channel.Letter k)) :
    ∑ a, Channel.E ps (allocation a) = Channel.Z ps := by
  rw [← E_general_sum]
  simp_rw [allocation_sum]
  rfl

theorem X_sum (s : Sample G) : ∑ a, X G a s = Z G s := alloc_total _

theorem Ta_sum (s : Sample G) : ∑ a, Ta hk G a s = T hk G s := by
  unfold Ta T
  rw [← sum_div,X_sum]

theorem A_eq (a : Fin k) (s : Sample G) : A G a s = Channel.A (letters G s) a := by
  rw [A_prod,letters,word,List.map_ofFn,List.prod_ofFn]
  rfl

theorem AA_eq (a b : Fin k) (hab : a ≠ b) (s : Sample G) :
    AA G a b s = Both (letters G s) a b := by
  rw [both_prod _ hab,letters,word,List.map_ofFn,List.prod_ofFn]
  rfl

theorem A₀_eq (a : Fin k) (s : Sample G) : Channel.A (priors hk G s) a = A₀ G s := by
  rw [A_prod,priors,word,List.map_ofFn,List.prod_ofFn]
  rfl

theorem A_unit (a : Fin k) (s : Sample G) : A G a s ∈ Set.Icc (0:ℝ) 1 := by
  rw [A_eq]
  refine ⟨hit_nn _ _, (Channel.mono _ (g:=fun _ => 1) ?_).trans_eq (Channel.const _ _)⟩
  intro w
  split <;> norm_num

theorem AA_nonneg (a b : Fin k) (hab : a ≠ b) (s : Sample G) : 0 ≤ AA G a b s := by
  rw [AA_eq G a b hab]
  exact both_nn _ _ _

theorem AA_le (a b : Fin k) (hab : a ≠ b) (s : Sample G) :
    AA G a b s ≤ A G a s * A G b s := by
  rw [AA_eq G a b hab,A_eq,A_eq]
  exact two_product_bound _ hab

theorem X_nonneg (a : Fin k) (s : Sample G) : 0 ≤ X G a s := by
  apply Channel.nn
  intro w
  unfold allocation
  split <;> positivity

theorem X_le (a : Fin k) (s : Sample G) : X G a s ≤ A G a s := by
  rw [A_eq]
  apply Channel.mono
  intro w
  by_cases h : a ∈ w
  · have h1 : (1:ℝ) ≤ w.card := by exact_mod_cast (card_pos.mpr ⟨a,h⟩)
    simp only [allocation,h,ite_true]
    exact div_le_one_of_le₀ h1 (by positivity)
  simp [allocation,h]

theorem X_error (a : Fin k) (s : Sample G) :
    A G a s - X G a s ≤ ∑ b ∈ univ.erase a, AA G a b s := by
  have e : (∑ b ∈ univ.erase a, AA G a b s) =
      ∑ b, Channel.E (letters G s) (fun w => if b = a then 0 else doubleHit a b w) := by
    rw [← add_sum_erase _ _ (mem_univ a)]
    simp only [ite_true,Channel.const,zero_add]
    refine sum_congr rfl fun b hb => ?_
    have h := (mem_erase.mp hb).1
    simp only [ite_eq_right h]
    exact AA_eq G a b h.symm s
  rw [e,← E_general_sum,A_eq]
  have aux : Channel.A (letters G s) a - X G a s =
      Channel.E (letters G s) (fun w => (if a ∈ w then 1 else 0) - allocation a w) := by
    simpa only [Channel.A,X,one_mul,neg_one_mul,sub_eq_add_neg] using
      (Channel.linear (letters G s) 1 (-1) (fun w => if a ∈ w then 1 else 0) (allocation a)).symm
  rw [aux]
  apply Channel.mono
  intro w
  have nn (b) : 0 ≤ (if b = a then 0 else doubleHit a b w) := by
    unfold doubleHit
    split_ifs <;> norm_num
  by_cases ha : a ∈ w
  · by_cases h : ∃ b ∈ w, b ≠ a
    · obtain ⟨b,hb,hba⟩ := h
      refine le_trans ?_ (single_le_sum (fun b _ => nn b) (mem_univ b))
      simp only [ha,ite_true,ite_eq_right hba,doubleHit,hb,and_self,allocation]
      exact sub_le_self _ (by positivity)
    push Not at h
    have hw : w = {a} := Finset.ext fun b => by
      rw [mem_singleton]
      exact ⟨h b,fun e => e.symm ▸ ha⟩
    simpa [hw,allocation] using (sum_nonneg (s:=univ) fun b _ => nn b)
  simpa [ha,allocation] using (sum_nonneg (s:=univ) fun b _ => nn b)

#print axioms X_error
end Response.ERLower.Mixed
