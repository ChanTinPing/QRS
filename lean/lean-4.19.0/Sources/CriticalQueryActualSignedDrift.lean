module

public import CriticalQuerySignedBatchMGF
public import CriticalQueryActualRates
@[expose] public section

/-!
# Drift of signed child scores on the actual fixed-size host
This makes the direct-to-true FIFO concentration usable: the MGF centres at
the exact batch mean, and the deterministic correction to p A h charges only
the old neighborhoods and forced labels, not the whole tested graph.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

theorem actual_signed_score_mean (U : Finset V) (k : ℕ) (xs : List V)
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ U) (hk : k ≤ U.card) (h : V → ℝ) :
    sliceMean U k (rawScore h xs) = ((k : ℝ)/U.card)*(xs.map h).sum := by
  rw [← List.sum_toFinset h hn]
  have he (S : Finset V) : rawScore h xs S =
      ∑ x ∈ xs.toFinset, h x * indicator S x :=
    (List.sum_toFinset _ hn).symm
  rw [show rawScore h xs = _ from funext he, sliceMean_sum]
  simp only [sliceMean_smul]
  rw [sum_congr rfl (fun x hx => congrArg (fun t : ℝ => h x*t)
    (one_label U k x (hs x (List.mem_toFinset.mp hx)) hk))]
  rw [← sum_mul]
  ring

/-- Forty-thousand eligible offers are irrelevant to the local signed
birth drift. Only intersections with the current neighborhood count. -/
theorem actual_neighbor_loss_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) (B : ℕ)
    (hB : ∀ y ∈ D, (hostHits G y (hostHits G x P)).card ≤ B) :
    ((hostHits G x P) \ hostHits G x (actualUnseen G P D R)).card ≤ D.card*B+R.card := by
  classical
  let C := hostHits G x P
  let A := neighborUnion G P D
  have hseen : C \ hostHits G x (actualUnseen G P D R) = (C ∩ A) ∪ (C ∩ R) := by
    ext z
    simp only [C,A,actualUnseen,hostHits,mem_filter,mem_sdiff,mem_inter,mem_union]
    tauto
  have hC : C ⊆ P := filter_subset _ _
  have hp := (pair_overcount_le_triples G P D C hC).1
  change (C∩A).card ≤ ∑ z ∈ C, (hostHits G z D).card at hp
  rw [twoStep_incidence G C D] at hp
  have hs : (∑ y ∈ D, (hostHits G y C).card) ≤ ∑ y ∈ D, B := sum_le_sum hB
  change (C \ hostHits G x (actualUnseen G P D R)).card ≤ _
  rw [hseen]
  exact (card_union_le _ _).trans
    (add_le_add (hp.trans (hs.trans_eq (by simp [nsmul_eq_mul]))) (card_le_card inter_subset_right))

omit [DecidableEq V] in
private theorem sum_abs_le_card_score (h : V → ℝ) (S : Finset V) (b : ℝ)
    (hs : ∀ v, |h v| ≤ b) :
    |∑ x ∈ S, h x| ≤ S.card*b := by
  have hh := sum_le_sum (s := S) (fun x _ => hs x)
  exact (abs_sum_le_sum_abs h S).trans (hh.trans_eq (by simp [nsmul_eq_mul]))

/-- Signed conditional mean differs from an unpruned p-scaled adjacency
row by a deterministic local loss. Useful after averaging over root choice
or at each history where the current host parent is already selected. -/
theorem actual_signed_mean_bias (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (x : V) (B k : ℕ) (xs : List V)
    (hn : xs.Nodup) (hxs : xs.toFinset = hostHits G x (actualUnseen G P D R))
    (hk : k ≤ (actualUnseen G P D R).card)
    (h : V → ℝ) (b p : ℝ) (hb : 0 ≤ b) (hh : ∀ z, |h z| ≤ b)
    (hB : ∀ y ∈ D, (hostHits G y (hostHits G x P)).card ≤ B) :
    let U := actualUnseen G P D R
    let C := hostHits G x P
    let q := (k : ℝ)/U.card
    |sliceMean U k (rawScore h xs) - p*(∑ z∈C, h z)| ≤
      |q-p| * (C.card*b) + q*(b*((D.card*B+R.card : ℕ) : ℝ)) := by
  let U := actualUnseen G P D R
  let C := hostHits G x P
  let F := hostHits G x U
  let q := (k : ℝ)/U.card
  have hFU : F ⊆ U := filter_subset _ _
  have hUP : U ⊆ P := sdiff_subset
  have hFC : F ⊆ C := filter_subset_filter _ hUP
  have hxs' : xs.toFinset = F := hxs
  have hs (y : V) (hy : y ∈ xs) : y ∈ U := hFU (by rw [← hxs']; exact List.mem_toFinset.mpr hy)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hm := actual_signed_score_mean U k xs hn hs hk h
  rw [← List.sum_toFinset h hn,hxs'] at hm
  have hsum := sum_sdiff hFC (f := h)
  have hse : q*(∑ z ∈ F, h z)-p*(∑ z∈C, h z) =
      (q-p)*(∑ z∈C, h z) - q*(∑ z ∈ C\F, h z) := by
    rw [← hsum]
    ring
  change |sliceMean U k (rawScore h xs) - p*(∑ z∈C, h z)| ≤ _
  rw [hm,hse,sub_eq_add_neg]
  have hlast : ((C\F).card : ℝ) ≤ ((D.card*B+R.card : ℕ) : ℝ) :=
    by exact_mod_cast actual_neighbor_loss_le G P D R x B hB
  have ht1 := mul_le_mul_of_nonneg_left (sum_abs_le_card_score h C b hh) (abs_nonneg (q-p))
  have ht2 := mul_le_mul_of_nonneg_left
    ((sum_abs_le_card_score h (C\F) b hh).trans
      (mul_le_mul_of_nonneg_right hlast hb)) hq0
  calc
    _ ≤ |(q-p)*(∑ z∈C,h z)| + |-(q*(∑ z∈C\F,h z))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg hq0]
      change _ ≤ |q-p| * (C.card*b)+q*(b*((D.card*B+R.card : ℕ) : ℝ))
      nlinarith

#print axioms actual_signed_score_mean
#print axioms actual_neighbor_loss_le
#print axioms actual_signed_mean_bias
end
end JSP960.CriticalQuery.FixedSample

