module

public import CriticalQuerySignedMeanIdentity
public import CriticalQueryPopulationExposureCap
public import CriticalQueryTrueBatchKernel
@[expose] public section

/-!
# Predictable signed drift: old-read labels only count through their mass
For a bounded host potential, the mean of the actually revealed positive
child score uses the exact residual quota. Replacing it by host diffusion
costs the true loss of query sites and one scalar rate difference.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem restricted_field_drift (F C : Finset V) (hF : F⊆C) (g : V→ℝ) (B q p : ℝ)
    (hB : ∀ z∈C,|g z|≤B) (hq : 0≤q) :
    |q*(∑ z∈F,g z)-p*(∑ z∈C,g z)| ≤
      (|q-p| * (C.card:ℝ)+q*((C\F).card:ℝ))*B := by
  have he : (∑ z∈C,g z)=(∑ z∈C\F,g z)+∑ z∈F,g z :=
    (sum_sdiff hF).symm
  have hF' : (∑ z∈F,g z)-(∑ z∈C,g z)= -(∑ z∈C\F,g z) := by linarith
  have hc : |∑ z∈C,g z|≤(C.card:ℝ)*B := by
    exact (abs_sum_le_sum_abs _ _).trans (by
      have h := sum_le_sum hB
      rwa [sum_const,nsmul_eq_mul] at h)
  have hd : |∑ z∈C\F,g z|≤((C\F).card:ℝ)*B := by
    exact (abs_sum_le_sum_abs _ _).trans (by
      have h := sum_le_sum (s:=C\F) (fun x hx=>hB x (mem_sdiff.mp hx).1)
      rwa [sum_const,nsmul_eq_mul] at h)
  have hh : q*(∑ z∈F,g z)-p*(∑ z∈C,g z) =
      (q-p)*(∑ z∈C,g z)-q*(∑ z∈C\F,g z) := by
    rw [he]
    ring
  rw [hh]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hq]
  nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (q-p)),mul_le_mul_of_nonneg_left hd hq]

theorem retained_batch_signed_mean (U B : Finset V) (hB : B⊆U)
    (k : ℕ) (hk : k≤U.card) (g : V→ℝ) :
    pathMean (trueReadSubset U k hk B) (fun H=>∑ z∈H,g z) =
      ((k:ℝ)/U.card)*(∑ z∈B,g z) := by
  rw [trueReadSubset,pathMean_mapLaw,pathMean_sliceLaw]
  have he (S : Finset V) : (∑ z∈S∩B,g z)=∑ z∈B,indicator S z*g z := by
    have hb : B.filter (fun z=>z∈S)=S∩B := by ext z; simp [and_comm]
    simp only [indicator,ite_mul,one_mul,zero_mul,←sum_filter,hb]
  simp only [Function.comp_def,he,sliceMean_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  simp_rw [mul_comm (indicator _ z)]
  rw [sliceMean_smul,one_label U k z (hB hz) hk,mul_comm]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem true_missing_candidate_cap (hS : S⊆P) (x0 : V) (i : ℕ) (hi : i∈C.popIndices)
    (B M : ℝ) (hB : ∀ x y,x≠y→codegreeOff G y x≤B) (hB0 : 0≤B)
    (hM : ((hostHits G (C.parent x0 i) S).card:ℝ)≤M) :
    (((hostHits G (C.parent x0 i) P)\hostHits G (C.parent x0 i) (C.state i).unseen).card:ℝ)
      ≤(K:ℝ)*B+M := by
  let x := C.parent x0 i
  let F := hostHits G x (C.state i).unseen
  let Z := hostHits G x P
  let D := (C.state i).processed
  have hiK := mem_range.mp (mem_filter.mp hi).1
  have hFx : F⊆Z := by
    rw [show F=hostHits G x (actualUnseen G P D (C.state i).roots) from
      congrArg (hostHits G x) (C.population i hiK.le)]
    exact filter_subset_filter _ sdiff_subset
  have hL : ((Z\F).card:ℝ)= (Z.card:ℝ)-(F.card:ℝ) := by
    rw [card_sdiff_of_subset hFx,Nat.cast_sub (card_le_card hFx)]
  rw [hL,ordinary_new_neighbors_exact C x0 i hi]
  have hRaw : (ordinaryRawCode C x0 i:ℝ)≤(K:ℝ)*B := by
    unfold ordinaryRawCode
    rw [Nat.cast_sum]
    have hx : x∉D :=
      fun hx=>disjoint_left.mp (C.invariant hS i hiK.le).2.2.2.1
        (List.mem_toFinset.mpr (C.parent_live x0 i hi)) hx
    have hf (y : V) (hy : y∈D) :
        ((hostHits G y Z).card:ℝ)≤B := by
      have hz : Z⊆neighbors G x := fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
      have hne : x≠y := fun h=>hx (h.symm ▸ hy)
      exact ((Nat.cast_le (α:=ℝ)).2 (card_le_card (filter_subset_filter _ hz))).trans
        (by simpa [codegreeOff,hne.symm,hostHits] using hB x y hne)
    apply (sum_le_sum hf).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (C.processed_card i hiK.le).trans hiK.le) hB0
  have hR : (newlyForcedLoss C x0 i:ℝ)≤M :=
    ((Nat.cast_le (α:=ℝ)).2 (ordinary_forced_loss_cap C hS x0 i hi)).trans hM
  have hn : 0≤(C.oldCount x0 i:ℝ) := by positivity
  change _≤((K:ℝ)*B)+M
  have hZE : (Z.card:ℝ)=((hostHits G (C.parent x0 i) P).card:ℝ) := rfl
  linarith

#print axioms retained_batch_signed_mean
#print axioms true_missing_candidate_cap
end
end JSP960.CriticalQuery.FixedSample
