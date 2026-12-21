module

public import BookPrivateCavitySameMStaticObservedNativeTV
public import SameMFiberReweighting
@[expose] public section

/-! The overlap reweighting lemma on the existing static graph space. Each
index is the edge count of an actual triangle-free graph on the carrier
with the inherited degree parity. Weights restricted by the extra mod-3
congruence can be extended by zero on the other nonempty fibers. -/

namespace JSP960.BookPrivateCavity.SameM
open Filter Finset JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology Classical
noncomputable section

abbrev NativeStaticCarrier (V : Type*) [Fintype V] [DecidableEq V] :=
  StaticParityGraphType V ((Fintype.card V + 1) % 2)

def nativeStaticFeasibleSizes (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Fin (Fintype.card (Sym2 (V ⊕ Bool)) + 1)) :=
  (univ : Finset (NativeStaticCarrier V)).image staticGraphEdgeCount

def nativeStaticSize (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) : ↥(nativeStaticFeasibleSizes V) :=
  ⟨staticGraphEdgeCount G, mem_image_of_mem _ (mem_univ G)⟩

private theorem nativeStaticSize_surjective (V : Type*) [Fintype V] [DecidableEq V] :
    Function.Surjective (nativeStaticSize V) := by
  intro m
  obtain ⟨G, _, hG⟩ := mem_image.mp m.property
  exact ⟨G, Subtype.ext hG⟩

def nativeStaticFiberUniform (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) : ℝ :=
  (((univ : Finset (NativeStaticCarrier V)).filter
    (fun H => nativeStaticSize V H = nativeStaticSize V G)).card : ℝ)⁻¹

private theorem nativeStaticFiberUniform_nonneg (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) : 0 ≤ nativeStaticFiberUniform V G :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem nativeStatic_matchedWeight (V : Type*) [Fintype V] [DecidableEq V]
    (P : NativeStaticCarrier V → ℝ) (G : NativeStaticCarrier V) :
    JSP960.FiberMixture.fiberMass (nativeStaticSize V) P (nativeStaticSize V G) *
      nativeStaticFiberUniform V G =
    uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G) := by
  simp only [JSP960.FiberMixture.fiberMass, nativeStaticFiberUniform,
    uniformMatchingSection, div_eq_mul_inv]
  refine congrArg₂ (· * ·) (Finset.sum_congr ?_ (fun _ _=>rfl))
    (congrArg (fun T : Finset (NativeStaticCarrier V)=>(T.card:ℝ)⁻¹) ?_)
  all_goals
    ext H
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem nativeStaticFiberUniform_total (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(nativeStaticFeasibleSizes V)) :
    (∑ G ∈ (univ : Finset (NativeStaticCarrier V)).filter
      (fun H => nativeStaticSize V H = m), nativeStaticFiberUniform V G) = 1 := by
  let U := (univ : Finset (NativeStaticCarrier V)).filter (fun H => nativeStaticSize V H = m)
  obtain ⟨G, hG⟩ := nativeStaticSize_surjective V m
  have hU : U.Nonempty := ⟨G, mem_filter.mpr ⟨mem_univ G, hG⟩⟩
  have hcard : (U.card : ℝ) ≠ 0 := by
    exact_mod_cast card_ne_zero.mpr hU
  change (∑ G ∈ U, nativeStaticFiberUniform V G) = 1
  calc
    _ = ∑ _G ∈ U, (U.card : ℝ)⁻¹ := by
      refine sum_congr rfl fun H hH => ?_
      have hs : nativeStaticSize V H = m := (mem_filter.mp hH).2
      simp only [nativeStaticFiberUniform, hs, U]
    _ = 1 := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard

def nativeStaticMixtureLaw (V : Type*) [Fintype V] [DecidableEq V]
    (w : ↥(nativeStaticFeasibleSizes V) → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hW : ∑ m, w m = 1) :
    OutcomeLaw (NativeStaticCarrier V) := by
  refine ⟨univ, (fun G => w (nativeStaticSize V G) * nativeStaticFiberUniform V G),
    (fun G _ => mul_nonneg (hw _) (nativeStaticFiberUniform_nonneg V G)), ?_⟩
  rw [← sum_fiberwise (g := nativeStaticSize V)
    (f := fun G => w (nativeStaticSize V G) * nativeStaticFiberUniform V G)]
  refine (sum_congr rfl fun m _ => ?_).trans hW
  calc
    _ = ∑ G ∈ univ.filter (fun H => nativeStaticSize V H = m),
        w m * nativeStaticFiberUniform V G := by
      refine sum_congr rfl fun G hG => ?_
      rw [(mem_filter.mp hG).2]
    _ = w m := by
      rw [← mul_sum, nativeStaticFiberUniform_total, mul_one]

private theorem nativeStaticMixtureLaw_fullWeight (V : Type*) [Fintype V] [DecidableEq V]
    (w : ↥(nativeStaticFeasibleSizes V) → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hW : ∑ m, w m = 1) (G : NativeStaticCarrier V) :
    fullWeight (nativeStaticMixtureLaw V w hw hW) G =
      w (nativeStaticSize V G) * nativeStaticFiberUniform V G := by
  simp [fullWeight, nativeStaticMixtureLaw]

theorem nativeStatic_matchedOverlap_eq (V : Type*) [Fintype V] [DecidableEq V] :
    JSP960.FiberMixture.overlap (actualPhysicalStaticMass V)
      (fun G => JSP960.FiberMixture.fiberMass (nativeStaticSize V)
        (actualPhysicalStaticMass V) (nativeStaticSize V G) * nativeStaticFiberUniform V G) =
      1 - nativeSameMTV V := by
  rw [nativeSameMTV_eq_common, sub_sub_cancel]
  simp only [JSP960.FiberMixture.overlap, weightedTest, nativeStatic_matchedWeight,
    staticCommonMass, bit, ite_true, mul_one]

/-- The existing matched-edge-count limit implies the limit for arbitrary
probability weights on the nonempty static fibers. The matched limit is the
only asymptotic hypothesis. -/
theorem nativeStaticMixture_tv_one_of_nativeSameMTV
    (W : ℕ → Type*) [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (w : ∀ n, ↥(nativeStaticFeasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1)
    (hMatched : Tendsto (fun n => nativeSameMTV (W n)) atTop (𝓝 1)) :
    Tendsto (fun n => finiteTV (actualPhysicalStaticLaw (W n))
      (nativeStaticMixtureLaw (W n) (w n) (hw n) (hW n))) atTop (𝓝 1) := by
  let p := fun n => actualPhysicalStaticMass (W n)
  let c := fun n => nativeStaticFiberUniform (W n)
  let size := fun n => nativeStaticSize (W n)
  have hOverlap : Tendsto (fun n => JSP960.FiberMixture.overlap (p n)
      (fun G => JSP960.FiberMixture.fiberMass (size n) (p n) (size n G) * c n G))
      atTop (𝓝 0) := by
    simpa only [p, c, size, nativeStatic_matchedOverlap_eq, sub_self] using
      (hMatched.const_sub 1)
  have hLimit := JSP960.FiberMixture.tendsto_overlap_reweighted size p c w
    (fun n => actualPhysicalStaticMass_nonneg (W n))
    (fun n => nativeStaticFiberUniform_nonneg (W n)) hw hW hOverlap
  have hTV (n : ℕ) : finiteTV (actualPhysicalStaticLaw (W n))
      (nativeStaticMixtureLaw (W n) (w n) (hw n) (hW n)) =
      1 - JSP960.FiberMixture.overlap (p n) (fun G => w n (size n G) * c n G) := by
    rw [finiteTV_eq_one_sub_overlap]
    simp only [overlapProb, JSP960.FiberMixture.overlap, actualPhysicalStaticLaw_fullWeight,
      nativeStaticMixtureLaw_fullWeight, p, c, size, bit, ite_true, mul_one]
    simp [fullWeight, actualPhysicalStaticLaw]
  simpa only [hTV, sub_zero] using (hLimit.const_sub 1)

#print axioms nativeStaticMixture_tv_one_of_nativeSameMTV

end
end JSP960.BookPrivateCavity.SameM
