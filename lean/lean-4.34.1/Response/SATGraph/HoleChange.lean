module

public import Response.SATGraph.Reinsert
@[expose] public section

/-!
# Stability of a physical vacancy sample

An insertion may touch at most one old position per attachment, and
the entire new row has only b slots on a given side. This estimate
does not require a valid attachment, or any alignment of the old
and new enumerations. Invalid displays may even have no openings.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Slate
open Sum Bipartite
variable {n b H : ℕ} [NeZero b] [NeZero n] {C : ℝ}

theorem lottery_total (G : Graph (Ports n b)) (s : Bool) (f : Slot n b → ℝ) :
    (Fintype.card (Open G s):ℝ) * avg (lottery G s) f =
      ∑ p, if Graph.hole G (nominate s p) then f p else 0 := by
  let P := fun p : Slot n b => Graph.hole G (nominate s p)
  have hs : ∑ y : Open G s, f (location y.val) =
      ∑ p, if P p then f p else 0 := by
    rw [← sum_filter,sum_subtype (p:=P) _ (by simp)]
    exact (Fintype.sum_equiv (holes G s) _ _ (fun p => congrArg f (locate_nominate s p.val).symm)).symm
  rw [← hs]
  by_cases h : Nonempty (Open G s)
  · rw [lottery,dite_eq_left h,avg_push]
    simp only [avg,uniform,← mul_sum]
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  · have : IsEmpty (Open G s) := not_nonempty_iff.mp h
    simp

omit [NeZero n] in
theorem old_hole (G : Graph (Ports n b)) (s : Bool) (i : Fin (n+1)) (a : At b)
    (u : Fin (b+b-1) → Ports n b) (p : Slot n b)
    (h : p ∉ univ.image (location ∘ u)) :
    Graph.hole (Graph.postmark (markedSites i a) G u)
      (nominate s (newSites i (inl p))) ↔ Graph.hole G (nominate s p) := by
  have hm : nominate s (newSites i (inl p)) =
      markedSites i a (inl (inl (nominate s p))) := by cases s <;> rfl
  rw [hm,Graph.postmark,Graph.place_hole]
  constructor
  · exact fun hv x => hv (inl (inl x))
  · intro hv
    rintro ((x|j)|z)
    · exact hv x
    · change ¬ u j = nominate s p
      intro he
      exact h (mem_image.mpr ⟨j,mem_univ _, (congrArg location he).trans (locate_nominate _ _)⟩)
    · exact id

theorem total_change (G : Graph (Ports n b)) (s : Bool) (i : Fin (n+1)) (a : At b)
    (u : Fin (b+b-1) → Ports n b) (f : Slot (n+1) b → ℝ) (hc : 0 ≤ C) (hf : ∀ p, |f p| ≤ C) :
    |(Fintype.card (Open (Graph.postmark (markedSites i a) G u) s):ℝ) *
        avg (lottery (Graph.postmark (markedSites i a) G u) s) f -
      (Fintype.card (Open G s):ℝ)*avg (lottery G s) (fun p => f (newSites i (inl p)))| ≤
      (3*b:ℝ)*C := by
  let J := Graph.postmark (markedSites i a) G u
  let v := fun p : Slot n b ⊕ Fin b =>
    if Graph.hole J (nominate s (newSites i p)) then f (newSites i p) else 0
  let w := fun p : Slot n b =>
    if Graph.hole G (nominate s p) then f (newSites i (inl p)) else 0
  let hits := univ.image (location ∘ u)
  have hb (q) (x : ℝ) (hx : |x| ≤ C) [Decidable q] : |if q then x else 0| ≤ C := by
    split <;> simp [hx,hc]
  have eh : ((hits.card):ℝ) ≤ 2*b := by
    have hh := card_image_le (s:=univ) (f:=location ∘ u)
    rw [card_univ,Fintype.card_fin] at hh
    exact_mod_cast (show hits.card ≤ 2*b from by dsimp [hits]; omega)
  have ho : |∑ p, (v (inl p) - w p)| ≤ (2*b:ℝ)*C := by
    rw [← sum_subset (subset_univ hits) (show ∀ p ∈ univ, p ∉ hits → v (inl p)-w p=0 by
      intro p _ hp
      simp only [v,w,J,old_hole G s i a u p hp,sub_self])]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => C) ?_).trans ?_)
    · intro p _
      dsimp only [v,w]
      split_ifs <;> simp [hf,hc]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right eh hc
  have hn : |∑ j, v (inr j)| ≤ (b:ℝ)*C := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => C)
      (fun j _ => hb _ _ (hf _))).trans ?_)
    simp
  rw [lottery_total,lottery_total,← Equiv.sum_comp (newSites i),Fintype.sum_sum_type]
  change |((∑ p, v (inl p)) + ∑ j, v (inr j)) - ∑ p, w p| ≤ _
  rw [add_sub_right_comm,← sum_sub_distrib]
  exact (abs_add_le _ _).trans ((add_le_add ho hn).trans_eq (by ring))

theorem vacancy_change [NeZero H] (G : Graph (Ports n b)) (s : Bool) (i : Fin (n+1))
    (a : At b) (u : Fin (b+b-1) → Ports n b) (e : Fin H ≃ Open G s)
    (f : Slot (n+1) b → ℝ) (hc : 0 ≤ C) (hf : ∀ p, |f p| ≤ C) :
    |avg (lottery (Graph.postmark (markedSites i a) G u) s) f -
      avg (uniform (Fin H)) (fun j => f (newSites i (inl (location (e j).val))))| ≤
      C * (6*b/H) := by
  let J := Graph.postmark (markedSites i a) G u
  have ha := total_change G s i a u f hc hf
  have hb := total_change G s i a u (fun _ => 1) zero_le_one (fun _ => by simp)
  have he : Fintype.card (Open G s) = H := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  rw [he,lottery_number G s e] at ha
  simp only [he,avg_const,mul_one] at hb
  have hb' := mul_le_mul hb (abs_avg_bound (lottery J s) hf) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hb'
  have h := (abs_sub _ _).trans (add_le_add ha hb')
  have hH : (0:ℝ) < H := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_div_assoc,le_div_iff₀ hH,mul_comm,← abs_of_pos hH,
    ← abs_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) (h.trans_eq (by ring))
  dsimp only [J]
  ring

end Slate

end Response.SATGraph
