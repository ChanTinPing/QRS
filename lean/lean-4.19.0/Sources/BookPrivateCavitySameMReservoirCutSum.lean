module

public import BookPrivateCavitySameMReservoirEntropy
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

private theorem pow_decay (a : ℝ) (ha : a≤8) (k : ℕ) :
    (1-a/8)^k≤Real.exp (-(a/8)*(k:ℝ)) := by
  rw [mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(a/8))) _

theorem reservoir_cut_entropy_bound (L : Finset E) (u v : E→V) (S₀ : Finset V)
    (a B : ℝ) (ha : 0≤a) (ha' : a≤8)
    (hMax : ∀ S,(crossingSet L u v S).card≤(crossingSet L u v S₀).card)
    (hCross : ∀ S : Finset V, B*((min S.card (Fintype.card V-S.card) : ℕ):ℝ)≤
      ((crossingSet L u v S).card:ℝ)) :
    let b₀ : ℝ := (L\crossingSet L u v S₀).card
    (∑ S∈(nontrivialCuts : Finset (Finset V)),
       (1-a/8)^(min (crossingSet L u v S).card (L\crossingSet L u v S).card)) ≤
      2*((1+Real.exp (-(a/8)*B))^Fintype.card V-1)+
      2*Real.exp (-(a/24)*b₀)*(1+Real.exp (-(a/24)*B))^Fintype.card V := by
  let b₀ : ℝ := (L\crossingSet L u v S₀).card
  let cross (S : Finset V) : ℕ := (crossingSet L u v S).card
  let noncross (S : Finset V) : ℕ := (L\crossingSet L u v S).card
  let T := (nontrivialCuts : Finset (Finset V))
  let r := Real.exp (-(a/8)*B)
  let r' := Real.exp (-(a/24)*B)
  let base := Real.exp (-(a/24)*b₀)
  change (∑ S∈T,(1-a/8)^(min (cross S) (noncross S))) ≤
    2*((1+r)^Fintype.card V-1)+2*base*(1+r')^Fintype.card V
  have h₁ (S : Finset V) : (1-a/8)^(cross S)≤r^(min S.card (Fintype.card V-S.card)) := by
    apply (pow_decay a ha' (cross S)).trans
    unfold r
    rw [←Real.exp_natCast_mul,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (hCross S) (show 0≤a/8 by linarith)
    nlinarith only [h]
  have h₂ (S : Finset V) : (1-a/8)^(noncross S)≤base*(r')^(hammingSide S S₀) := by
    apply (pow_decay a ha' (noncross S)).trans
    unfold base r'
    rw [←Real.exp_natCast_mul,←Real.exp_add,Real.exp_le_exp]
    have h1 : B*(hammingSide S S₀:ℝ)≤((crossingSet L u v (symmDiff S S₀)).card:ℝ) :=
      hCross (symmDiff S S₀)
    have h := noncrossing_maxcut_distance L u v S S₀ B (hMax S) h1
    change (b₀+B*(hammingSide S S₀:ℝ))/3≤(noncross S:ℝ) at h
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤a/8 by linarith)]
  have h₃ (S : Finset V) :
      (1-a/8)^(min (cross S) (noncross S)) ≤
        r^(min S.card (Fintype.card V-S.card))+base*(r')^(hammingSide S S₀) := by
    rcases le_total (cross S) (noncross S) with h|h
    · rw [min_eq_left h]
      exact (h₁ S).trans (le_add_of_nonneg_right (by unfold base r'; positivity))
    · rw [min_eq_right h]
      exact (h₂ S).trans (le_add_of_nonneg_left (by unfold r; positivity))
  calc
    _ ≤ ∑ S∈T,(r^(min S.card (Fintype.card V-S.card))+base*(r')^(hammingSide S S₀)) :=
      Finset.sum_le_sum fun S _ => h₃ S
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      have hpos : (0:ℝ)≤r' := by unfold r'; positivity
      have hu := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun S : Finset V => (r')^(hammingSide S S₀))
        (Finset.subset_univ T) (fun _ _ _ => pow_nonneg hpos _)
      have hR := hu.trans (hamming_center_bound S₀ r' hpos)
      have hL := edge_cut_side_bound (V:=V) r (by unfold r; positivity)
      have hRs := mul_le_mul_of_nonneg_left hR (show 0≤base by unfold base; positivity)
      change (∑ S∈T,r^(min S.card (Fintype.card V-S.card)))≤2*((1+r)^Fintype.card V-1) at hL
      have hR' : base*(∑ S∈T,(r')^(hammingSide S S₀))≤2*base*(1+r')^Fintype.card V := by
        change base*(∑ S∈T,(r')^(hammingSide S S₀))≤base*(2*(1+r')^Fintype.card V) at hRs
        nlinarith only [hRs]
      exact add_le_add hL hR'

end JSP960.BookPrivateCavity.SameM.Reservoir
