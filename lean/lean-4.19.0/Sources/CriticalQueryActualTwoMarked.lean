module

public import CriticalQueryTrueFactorialMoments
public import CriticalQueryClippedQueueRates
public import CriticalQueryRareActiveTail
@[expose] public section

/-!
# Two distinct retained marked children in one actual pop
This is independent of the separate question of one child with two
active neighbors. On a true good queue the markable sites number at
most B W, so the two-child error is quadratic per processing step.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def allMarked (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (U L : Finset V) :
    Finset V := (hostHits G x U).filter (fun z=>1≤hitsNat G L z)

theorem allMarked_card_le_codegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U L : Finset V) (hx : x∉L) (B : ℝ)
    (hB : ∀ y∈L,codegreeOff G y x≤B) :
    ((allMarked G x U L).card:ℝ)≤(L.card:ℝ)*B := by
  have hu : hostHits G x U⊆neighbors G x := fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have hA : (allMarked G x U L).card≤∑ z∈neighbors G x,hitsNat G L z := by
    calc
      _ = ∑ _z∈allMarked G x U L,1 := by simp
      _ ≤ ∑ z∈allMarked G x U L,hitsNat G L z :=
        sum_le_sum fun z hz=>(mem_filter.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hu) (fun _ _ _=>Nat.zero_le _)
  apply ((Nat.cast_le (α:=ℝ)).2 hA).trans
  change ((∑ z∈neighbors G x,(hostHits G z L).card:ℕ):ℝ)≤_
  rw [twoStep_incidence,Nat.cast_sum]
  have he (y : V) (hy : y∈L) :
      ((hostHits G y (neighbors G x)).card:ℝ)=codegreeOff G y x := by
    have hne : y≠x := fun h=>hx (h ▸ hy)
    simp [codegreeOff,hne]
  calc
    _ = ∑ y∈L,codegreeOff G y x := sum_congr rfl he
    _ ≤ ∑ _y∈L,B := sum_le_sum hB
    _ = _ := by simp [nsmul_eq_mul]

theorem actual_batch_two_marked_rate (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U L : Finset V) (hx : x∉L) (k : ℕ) (hk : k≤U.card)
    (B W q : ℝ) (hB0 : 0≤B) (hW0 : 0≤W)
    (hB : ∀ y∈L,codegreeOff G y x≤B)
    (hW : (L.card:ℝ)≤W) (hQ : (k:ℝ)/U.card≤q) :
    probability (trueReadSubset U k hk (hostHits G x U)) (fun H=>2≤(H∩allMarked G x U L).card)≤
      (B*W*q)^2/2 := by
  classical
  let F := allMarked G x U L
  have hFU : F⊆U := (filter_subset _ _).trans (filter_subset _ _)
  have he (T : Finset V) : (T∩hostHits G x U)∩F=T∩F := by
    ext z
    simp only [mem_inter]
    have hS : z∈F→z∈hostHits G x U := fun hz=>(mem_filter.mp hz).1
    tauto
  have hP : probability (trueReadSubset U k hk (hostHits G x U)) (fun H=>2≤(H∩F).card) =
      sliceMean U k (fun S=>if 2≤(S∩F).card then (1:ℝ) else 0) := by
    have hf (p : FiniteLaw (Finset V)) (ok : Finset V→Prop) :
        probability p ok=pathMean p (fun x=>if ok x then (1:ℝ) else 0) := by
      unfold probability pathMean
      apply sum_congr rfl
      intro y _
      by_cases h : ok y <;> simp [h]
    rw [hf,trueReadSubset,pathMean_mapLaw,pathMean_sliceLaw]
    simp only [Function.comp_def,he]
  rw [hP]
  have hFac := true_hypergeom_factorial_cap U F k 2 hFU hk
  apply le_trans _ (hFac.trans _)
  · apply sliceMean_mono
    intro S
    split
    · exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos ‹2≤(S∩F).card›))
    · positivity
  · norm_num
    have hC := allMarked_card_le_codegree G x U L hx B hB
    have hD : (F.card:ℝ)≤B*W := hC.trans ((mul_le_mul_of_nonneg_right hW hB0).trans_eq (mul_comm _ _))
    have hQ0 : 0≤(k:ℝ)/U.card := by positivity
    gcongr

#print axioms actual_batch_two_marked_rate
end
end JSP960.CriticalQuery.FixedSample
