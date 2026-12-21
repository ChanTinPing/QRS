module

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualCoarseProduction

public import TrueFourCycleEffectiveSignedResourceProxyTetraActualWheelTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

private theorem tetra_global_cell_zero_of_invalid
    (n : ℕ) (T : Offer) (z : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (hRoots : Function.Injective roots) (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hv : ¬(OwnedMarkedCore.tetra z).valid T (host (physicalCompleteGraph n) h) (roots 0).val) :
    nativeTetraCanonicalEffectiveCell n T z roots hRoots t h=0 := by
  unfold nativeTetraCanonicalEffectiveCell
  dsimp only
  split
  · split
    · rename_i hY
      exact False.elim (hv hY.2)
    · rfl
  · rfl

/-- The same (seed,tip) tuple covers all three literal root roles.
The tetra validity predicate does not depend on the distinguished
triangle edge, so a factor 3 suffices and no cone is counted. -/
theorem effective_proxy_tetra_slot_count_fold
    {g : Graph} (N : ℕ) (T : Finset Offer) (hBound : ∀ j∈T,j.c<N)
    (F : T→Fin 3→Fin N→ℝ) {B : ℝ} (_hB : 0≤B)
    (hF : ∀ j i z,|F j i z|≤
      if (OwnedMarkedCore.tetra z.val).valid j.val g (j.val.a,j.val.b) then B else 0) :
    (∑ j : T,∑ i : Fin 3,|∑ z : Fin N,F j i z|)≤
        3*((effectiveProxyTetraOccupiedTuples N T g).card:ℝ)*B := by
  classical
  let P (j : Offer) (z : Fin N) :=
    (OwnedMarkedCore.tetra z.val).valid j g (j.a,j.b)
  have hSum : (∑ j : T,∑ z : Fin N,if P j.val z then B else 0) =
      ((effectiveProxyTetraOccupiedTuples N T g).card:ℝ)*B := by
    calc
      _ = ∑ j∈T,∑ z : Fin N,if P j z then B else 0 := by
        let U : Offer→ℝ := fun j=>∑ z : Fin N,if P j z then B else 0
        change (∑ j : T,U j.val)=∑ j∈T,U j
        rw [←Finset.attach_eq_univ]
        exact Finset.sum_attach T U
      _ = ∑ x∈T ×ˢ (univ : Finset (Fin N)),if P x.1 x.2 then B else 0 := by
        rw [Finset.sum_product]
      _ = ∑ _∈effectiveProxyTetraOccupiedTuples N T g,B := by
        rw [effectiveProxyTetraOccupiedTuples,sum_filter]
        apply sum_congr rfl
        intro x hx
        have h := hBound _ (mem_product.mp hx).1
        simp only [h,true_and,P]
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ ∑ j : T,∑ i : Fin 3,∑ z : Fin N,if P j.val z then B else 0 :=
      sum_le_sum fun j _=>sum_le_sum fun i _=>(abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun z _=>hF j i z)
    _ = 3*(∑ j : T,∑ z : Fin N,if P j.val z then B else 0) := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_sum]
    _ = _ := by rw [hSum]; ring

/-- All literal active and neutral seeded tetra cells at the same
actual accepted prefix. The sole roster gate is the fixed stopped
K4-count gate; the physical per-cell upper band is synthesized. -/
theorem effective_proxy_tetra_actual_all_slots :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      let D := lowerCommonD n
      let T := liveProposals (physicalCompleteOffers n) g
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      (∀ j∈T,j.c<n) → 0<D →
      ∀ (X : ℝ),0≤X →
      ((effectiveProxyTetraOccupiedTuples n T g).card:ℝ)≤X*n*D^3 →
      ∀ (r₁ r₂ : (j : T)→Fin 3→Fin 3→{e // e∈faceEdges j.val}),
        ∀ (hr₁ : ∀ j i,Function.Injective (r₁ j i)) (hr₂ : ∀ j i,Function.Injective (r₂ j i)),
      ∀ {u v : ℝ},0≤u→0≤v→v≤u →
      ∀ {t s : ℝ},t=effectiveLinkPhysicalTime D u→s=effectiveLinkPhysicalTime D v→
        t∈Icc (0:ℝ) 1→s∈Icc (0:ℝ) 1→
      (∑ j : T,∑ i : Fin 3,|∑ z : Fin n,nativeTetraCanonicalEffectiveCell n j.val z.val
        (r₁ j i) (hr₁ j i) ![t,s,s] h|)≤(5376*X*n*D)*(Real.exp (-v))^2 ∧
      (∑ j : T,∑ i : Fin 3,|∑ z : Fin n,nativeTetraCanonicalEffectiveCell n j.val z.val
        (r₂ j i) (hr₂ j i) ![s,s,0] h|)≤(1536*X*n*D)*Real.exp (-v) := by
  filter_upwards [effective_proxy_tetra_actual_cell_coarse_production] with n hCell
  intro h g D T hg hBound hD X hX hCard r₁ r₂ hr₁ hr₂ u v hu hv hvu t s ht hs hTU hSU
  subst t
  subst s
  let B₁ := (1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u
  let B₂ := (512/D^2)*Real.exp (-v)
  have hB₁ : 0≤B₁ := by unfold B₁; positivity
  have hB₂ : 0≤B₂ := by unfold B₂; positivity
  have hFace (j : T) (i : Fin 3) (z : Fin n)
      (hV : (OwnedMarkedCore.tetra z.val).valid j.val g (j.val.a,j.val.b)) :=
    hCell j.val z.val h ⟨hg,hV⟩
  have hE : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  constructor
  · refine (effective_proxy_tetra_slot_count_fold (g:=g) n T hBound _ hB₁ ?_).trans ?_
    · intro j i z
      split
      · rename_i hV
        exact (effective_proxy_tetra_actual_cell_phase n j.val z.val
          (r₁ j i) (hr₁ j i) h hD hu hv hvu hTU hSU (hFace j i z hV)).1
      · rename_i hV
        rw [tetra_global_cell_zero_of_invalid n j.val z.val
          (r₁ j i) (hr₁ j i) _ h hV,abs_zero]
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (by norm_num)) hB₁).trans_eq ?_
      unfold B₁
      calc
        _ = ((5376*X*n*D)*(Real.exp (-v))^2)*(Real.exp (-u)*Real.exp u) := by
          field_simp [hD.ne']; ring
        _ = _ := by rw [hE,mul_one]
  · refine (effective_proxy_tetra_slot_count_fold (g:=g) n T hBound _ hB₂ ?_).trans ?_
    · intro j i z
      split
      · rename_i hV
        exact (effective_proxy_tetra_actual_cell_phase n j.val z.val
          (r₂ j i) (hr₂ j i) h hD hu hv hvu hTU hSU (hFace j i z hV)).2
      · rename_i hV
        rw [tetra_global_cell_zero_of_invalid n j.val z.val
          (r₂ j i) (hr₂ j i) _ h hV,abs_zero]
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (by norm_num)) hB₂).trans_eq ?_
      unfold B₂
      field_simp [hD.ne']; ring

#print axioms effective_proxy_tetra_slot_count_fold
#print axioms effective_proxy_tetra_actual_all_slots
end
end JSP960.TrueFourCycle
