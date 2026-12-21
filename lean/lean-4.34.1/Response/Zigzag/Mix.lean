module

public import Response.Zigzag.Remain
public import Response.Zigzag.Coef
public import Response.Zigzag.Offer
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b m : ℕ} {K : ℝ}

def allowed (m : ℕ) (T : Finset (Label n b)) (U : Finset (Label n (b+1))) : Prop :=
  apart T ∧ fits n b T.card ∧ apart U ∧ U.card ≤ m ∧ Disjoint (used T) (used U)

def fixed (K : ℝ) (m : ℕ) (U : Finset (Label n (b+1))) (T : Finset (Label n b)) :=
  if allowed m T U then termWeight (remnant n b U.card) b (K-U.card) T.card else 0

def mix (b : ℕ) (K : ℝ) (m : ℕ) : Weight n b :=
  fun G T => ∑ U ∈ (seen G (b+1)).powerset, fixed K m U T

theorem fixed_nn (U : Finset (Label n (b+1))) (T : Finset (Label n b)) : 0 ≤ fixed K m U T := by
  unfold fixed; split
  · exact (exp_pos _).le
  exact le_rfl

theorem fixed_ok {U : Finset (Label n (b+1))} {T : Finset (Label n b)}
    (hw : fixed K m U T ≠ 0) : allowed m T U := by
  by_contra hh
  exact hw (ite_eq_right hh)

theorem mix_pack (G : Graph n) : Packing (cand n b) (mix b K m G) := by
  apply packing
  · exact fun T => sum_nonneg fun U _ => fixed_nn U T
  · have hp : 0 < fixed K m (∅ : Finset (Label n (b+1))) (∅ : Finset (Label n b)) := by
      rw [fixed,ite_eq_left (by simp [allowed,apart,fits,used])]
      exact exp_pos _
    exact hp.trans_le (single_le_sum (f := fun U => fixed K m U (∅ : Finset (Label n b)))
      (fun U _ => fixed_nn U _) (by simp : ∅ ∈ (seen G (b+1)).powerset))
  intro T hw i hi j hj hn
  by_contra hh
  apply hw
  apply sum_eq_zero
  intro U _
  by_contra hx
  exact hh ((fixed_ok hx).1 i hi j hj hn.symm)

theorem mix_grows (G : Graph n) (i : Label n b) (T : Finset (Label n b)) :
    mix b K m G T ≤ mix b K m (plant G i) T := by
  unfold mix
  apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr ?_) (fun U _ _ => fixed_nn U T)
  intro V hV
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hV).2.mono_left sdiff_subset⟩

theorem fixed_insert (h : narrow n b K)
    {U : Finset (Label n (b+1))} {T : Finset (Label n b)}
    (hw : fixed K m U T ≠ 0) (ht : 20*U.card*(b+1) ≤ n)
    (hf : fits (remnant n b U.card) b (T.card+1)) {i : Label n b} (hi : i ∉ T)
    (he : Disjoint i.val (used T ∪ used U)) :
    price n b * fixed K m U T ≤ fixed K m U (insert i T) := by
  obtain ⟨ha,_,hu,hm,hx⟩ := fixed_ok hw
  have hr := residual h ht
  have hb := h.1.size
  have hn : remnant n b U.card ≤ n := Nat.sub_le _ _
  have hp : 0 < remnant n b U.card := by unfold fits at hf; nlinarith
  rw [fixed,ite_eq_left (fixed_ok hw),fixed,ite_eq_left,card_insert_of_notMem hi]
  · exact (mul_le_mul_of_nonneg_right (price_le (by omega : 1 ≤ b) hp hn)
      (exp_pos _).le).trans (term_ratio hr hf)
  obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp he
  refine ⟨add_ok ha h₁,?_,hu,hm,?_⟩
  · rw [card_insert_of_notMem hi]; exact le_trans hf hn
  apply disjoint_left.mpr
  intro x hx' hy
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hx'
  rcases mem_insert.mp hj with rfl|hh
  · exact disjoint_left.mp h₂ hj' hy
  exact disjoint_left.mp hx (mem_biUnion.mpr ⟨j,hh,hj'⟩) hy
end Response.Zigzag.Tilt
