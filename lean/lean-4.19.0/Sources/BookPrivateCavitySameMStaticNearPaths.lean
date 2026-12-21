module

public import BookPrivateCavitySameMStaticForcedPaths
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem finite_path_replacement_error {P Q : Type*} [DecidableEq Q]
    (Paths : Finset P) (tip : P→Q) (w : Q→ℝ) :
    |(∑ z∈Paths.image tip,w z) - ∑ s∈Paths,w (tip s)| ≤
      ∑ z∈Paths.image tip,
         ((((Paths.filter (fun s=>tip s=z)).card:ℝ)-1)*|w z|) := by
  let R := Paths.image tip
  let m (z : Q) := ((Paths.filter (fun s=>tip s=z)).card:ℝ)
  have h (z : Q) (hz : z∈R) : 1≤m z := by
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hz
    have hh : s∈Paths.filter (fun s=>tip s=z) := Finset.mem_filter.mpr ⟨hs,he⟩
    have hc := Finset.card_pos.mpr ⟨s,hh⟩
    change (1:ℝ)≤((Paths.filter (fun s=>tip s=z)).card:ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hc)
  rw [←Finset.sum_fiberwise_of_maps_to (g:=tip) (fun s hs => Finset.mem_image_of_mem tip hs)]
  change |(∑ z∈R,w z) - ∑ z∈R,∑ s∈Paths.filter (fun s=>tip s=z),w (tip s)|≤_
  have hi (z : Q) : (∑ s∈Paths.filter (fun s=>tip s=z),w (tip s))=m z*w z := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_congr rfl fun s hs => congrArg w (Finset.mem_filter.mp hs).2
  simp_rw [hi,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [show w z-m z*w z=-(m z-1)*w z by ring,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (h z hz))]

theorem finite_path_replacement_pairs_bound {P Q : Type*} [DecidableEq Q]
    (Paths : Finset P) (tip : P→Q) (w : Q→ℝ) :
    |(∑ z∈Paths.image tip,w z) - ∑ s∈Paths,w (tip s)| ≤
      ∑ z∈Paths.image tip,
         (((Paths.filter (fun s=>tip s=z)).card:ℝ)*
           (((Paths.filter (fun s=>tip s=z)).card:ℝ)-1)*|w z|) := by
  refine (finite_path_replacement_error Paths tip w).trans (Finset.sum_le_sum fun z hz => ?_)
  obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hz
  have hh : s∈Paths.filter (fun s=>tip s=z) := Finset.mem_filter.mpr ⟨hs,he⟩
  have hc := Finset.card_pos.mpr ⟨s,hh⟩
  have h : (1:ℝ)≤(Paths.filter (fun s=>tip s=z)).card := by exact_mod_cast hc
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (((Paths.filter (fun s=>tip s=z)).card:ℝ)-1)]) (abs_nonneg _)

noncomputable def xorPathsUpTo (A : V→V→Bool) (u v : V) (r : ℕ) : Finset (Σ _ : ℕ,List V) :=
  (Finset.Icc 1 r).sigma (allSimpleXorPaths A u v)

noncomputable def xorEndpoints (u v : V) (w : Σ _ : ℕ,List V) : V×V :=
  (w.2.headD u,w.2.getLastD v)

noncomputable def globalTipWeight (A : V→V→Bool) (u v : V) (m : ℝ) (xy : V×V) : ℝ :=
  tipSign A u v xy.1*tipSign A u v xy.2*tipPairWeight A m u v xy.1 xy.2

noncomputable def xorNearPairs (A : V→V→Bool) (u v : V) (r : ℕ) : Finset (V×V) :=
  (xorPathsUpTo A u v r).image (xorEndpoints u v)

noncomputable def nearPairDuplicateMass (A : V→V→Bool) (u v : V) (m : ℝ) (r : ℕ) : ℝ :=
  ∑ z∈xorNearPairs A u v r,
    let j := (((xorPathsUpTo A u v r).filter (fun w=>xorEndpoints u v w=z)).card:ℝ)
    j*(j-1)*|globalTipWeight A u v m z|

theorem physical_near_pair_replacement (A : V→V→Bool) (u v : V) (m : ℝ) (r : ℕ) :
    |(∑ z∈xorNearPairs A u v r,globalTipWeight A u v m z)-
      ∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w|≤
      nearPairDuplicateMass A u v m r := by
  have h := finite_path_replacement_pairs_bound (xorPathsUpTo A u v r) (xorEndpoints u v)
    (globalTipWeight A u v m)
  unfold xorPathsUpTo at h
  rw [Finset.sum_sigma] at h
  exact h

end JSP960.BookPrivateCavity.SameM

