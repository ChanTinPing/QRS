module

public import FVTailBand
@[expose] public section

/-!
# The finite-window event tends to the full tail event

A hit in a finite band stays a hit when the band is enlarged.
Conversely a strict threshold crossing has a finite witness.
-/
namespace FVTail
open Filter FVGibbs FVExterior SpinChain
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {L : ℕ}

theorem sum_clip (f : ℕ → ℝ) (M k : ℕ) :
    (∑ a : Fin M, if a.val < k then f a.val else 0) =
      ∑ a ∈ Finset.range (min k M), f a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < k then f a else 0), ← Finset.sum_filter]
  congr 1
  ext a
  simp [and_comm]

theorem partial_eq (β σ : ℝ) (ω : Ω) (z i : ℤ) (r M k : ℕ) (x : Spin L) :
    partialSum (fun e : Band M => e.1.val)
      (fun e => coefficient β σ r e * signs z i r e x) k (chosen (key i r) ω) =
    spin (extend z x) i * (trunc β σ ω i (r + min k M) (extend z x) -
      trunc β σ ω i r (extend z x)) := by
  let s := extend z x
  let f (a : ℕ) := coeff β σ ω i (i-(r+a+1:ℕ)) * spin s (i-(r+a+1:ℕ)) +
    coeff β σ ω i (i+(r+a+1:ℕ)) * spin s (i+(r+a+1:ℕ))
  have hs : trunc β σ ω i (r + min k M) s - trunc β σ ω i r s =
      ∑ a ∈ Finset.range (min k M), f a := by
    rw [trunc,trunc,Finset.sum_range_add,add_sub_cancel_left]
  rw [partialSum,Fintype.sum_prod_type,hs,← sum_clip f M k,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  by_cases ha : a.val < k
  · have hl : i - (r+a.val+1:ℕ) ≤ i := by omega
    have hr : i ≤ i + (r+a.val+1:ℕ) := by omega
    have h₁ : (i - (i-(r+a.val+1:ℕ))).natAbs = r+a.val+1 := by omega
    have h₂ : (i - (i+(r+a.val+1:ℕ))).natAbs = r+a.val+1 := by omega
    simp only [coefficient,decay,chosen,signs,key,f,s,coeff,ha,↓reduceIte,Bool.false_eq_true,
      min_eq_right hl, max_eq_left hl, min_eq_left hr, max_eq_right hr, h₁,h₂]
    ring
  · simp [ha]

theorem flag_limit (β σ : ℝ) (ω : Ω) (z i : ℤ) (r : ℕ) (ε : ℝ) (he : 0 < ε) (x : Spin L) :
    Tendsto (fun M => flag (fun e : Band M => e.1.val) (coefficient β σ r)
      (signs z i r) ε (chosen (key i r) ω) x) atTop
      (𝓝 ((bad β σ ω i r ε).indicator (fun _ => (1:ℝ)) (extend z x))) := by
  let s := extend z x
  have hab : |spin s i| = 1 := by unfold spin; split <;> norm_num
  let E (M : ℕ) := hit (fun e : Band M => e.1.val)
    (fun e => coefficient β σ r e * signs z i r e x) ε
  have heq (M : ℕ) : chosen (key (M := M) i r) ω ∈ E M ↔
      ∃ k, ε < |trunc β σ ω i (r + min k M) s - trunc β σ ω i r s| := by
    unfold E hit
    simp only [Set.mem_ofPred_eq, partial_eq,abs_mul,show |spin (extend z x) i| = 1 from hab,one_mul,s]
  apply tendsto_const_nhds.congr'
  by_cases hh : extend z x ∈ bad β σ ω i r ε
  · rw [Set.indicator_of_mem hh]
    obtain ⟨m,hm,ht⟩ := hh
    filter_upwards [eventually_ge_atTop (m-r)] with M hM
    refine (Set.indicator_of_mem ((heq M).mpr ⟨m-r,?_⟩) (fun _ => (1:ℝ))).symm
    rw [min_eq_left hM,Nat.add_sub_of_le hm.le]
    exact ht
  · rw [Set.indicator_of_notMem hh]
    refine Eventually.of_forall fun M =>
      (Set.indicator_of_notMem (fun h => ?_) (fun _ => (1:ℝ))).symm
    obtain ⟨k,hk⟩ := (heq M).mp h
    apply hh
    refine ⟨r+min k M,?_,hk⟩
    by_contra! h
    rw [show r+min k M = r by omega,sub_self,abs_zero] at hk
    exact he.not_gt hk

end
end FVTail
