module

public import ZigzagMenuRead
public import ZigzagMenuSingle
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

theorem clean_robust (ha : 2 ≤ a) (G : Graph n) :
    clean G a ⊆ Large.robust G a := by
  intro s hs
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h₁,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro t ht
  obtain ⟨ht',hu⟩ := mem_inter.mp ht
  have hc := (mem_filter.mp hu).2
  apply h₂ t _ ht'
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rintro rfl
    rw [inter_self,(mem_powersetCard.mp t.property).2] at hc
    omega
  intro h
  rw [disjoint_iff_inter_eq_empty.mp h.symm,card_empty] at hc
  omega

theorem clean_batch (ha : 2 ≤ a) (hs : fits n a (count a G)) :
    (clean G a, ∅) ∈ batch G a 0 ((clean G a).card,0) := by
  have hl : (clean G a).card ≤ count a G := card_le_card (filter_subset _ _)
  have hf : fits n a (clean G a).card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans hs
  apply mem_batch.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (clean_robust ha G),
    mem_powerset.mpr (empty_subset _)⟩,apart_clean G a,hf,?_⟩,rfl⟩
  simp [apart,used]

theorem change_core {m : ℕ} {r : ℝ} (hp : Parameters n a x r true) :
    Parameters m a x r true := by
  have he : localCore m a x = localCore n a x := by unfold localCore core; ring
  exact ⟨hp.low,hp.high,hp.extra,by rw [he];exact hp.price,by rw [he];exact hp.track⟩

#print axioms clean_batch
#print axioms change_core
end Response.Zigzag.Replica.MenuAnchor

namespace Response.Zigzag.Replica.MenuAnchor
variable {w : ℝ}

def fee (z κ : ℝ) := 4 + z^2 + |z| + 2*κ

theorem leading_bound {L T S z κ r : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hr : T ≤ r) (hw : 1 ≤ w) (he : |S-T^2| ≤ w) (hk : 0 < κ)
    (hl : fee z κ * w + 2*κ*r ≤ L - T^2/2 + T*z + 3*w) :
    0 ≤ L ∧ S/2 + (-z+2*κ)*√S ≤ L := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hx := Real.sq_sqrt hs
  have h₃ : |√S-T| ≤ w := by
    have hu := Real.sqrt_nonneg S
    rw [abs_le]
    constructor
    · by_contra! h
      nlinarith only [h₁,hx,h,hw,mul_nonneg hu (sub_nonneg.mpr (show √S ≤ T by linarith)),
        mul_self_lt_mul_self (show 0 ≤ w by linarith) (show w < T-√S by linarith)]
    by_contra! h
    nlinarith only [h₂,hx,h,hw,mul_nonneg ht (sub_nonneg.mpr (show T ≤ √S by linarith)),
      mul_self_lt_mul_self (show 0 ≤ w by linarith) (show w < √S-T by linarith)]
  have hz := mul_le_mul_of_nonneg_left h₃ (abs_nonneg z)
  rw [← abs_mul] at hz
  unfold fee at hl
  have hw' : 0 ≤ w := by linarith only [hw]
  constructor
  · linarith only [hl,hw',sq_nonneg (T-z),sq_nonneg z,
      mul_le_mul_of_nonneg_left hw (sq_nonneg z),mul_nonneg (abs_nonneg z) hw',
      mul_nonneg hk.le hw',mul_nonneg hk.le (ht.trans hr)]
  linarith only [hl,h₂,hw',mul_nonneg (sq_nonneg z) hw',(abs_le.mp hz).1,
    mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 hk.le,mul_le_mul_of_nonneg_left hr hk.le]

#print axioms leading_bound
end Response.Zigzag.Replica.MenuAnchor
