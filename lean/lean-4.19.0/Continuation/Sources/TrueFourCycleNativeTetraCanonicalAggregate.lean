module

public import TrueFourCycleNativeTetraCanonicalCell
public import TrueFourCycleDepthStrength
@[expose] public section

/-! Sum the actual tetra transfer over all outside labels. The
ordinary and named exterior budgets are already aggregated: the
proof does not spend a fresh n^(-9/4) at each of the n labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem eventually_native_tetra_canonical_raw_total (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)*nativeTetraCanonicalRawCost (nativeTerminalDepth n) (sharedUpperRows n)≤
      24*(n:ℝ)^(-W) := by
  let γ : ℝ := 1/20000
  have hScale := eventual_const_rpow_absorption (c:=324) (a:=2*sharedCutEta+γ) (b:=nativeTerminalTheta)
    (by norm_num [γ,sharedCutEta,nativeTerminalTheta])
  have hQ := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop
      (max 8 (60000*(|W|+1))))
  filter_upwards [hScale,hQ,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)]
    with n hScale hQ hI hn
  let N := (n:ℝ)
  let q := nativeTerminalDepth n
  let d := q/2
  let row := sharedUpperRows n
  have hnR : 1≤N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hq : (max 8 (60000*(|W|+1)) : ℝ)≤(q:ℝ) := hQ.trans (Nat.le_ceil _)
  have hq8 : 8≤q := by exact_mod_cast le_trans (le_max_left _ _) hq
  have hd : 0<d := by dsimp [d]; omega
  have hD : (q:ℝ)≤3*(d:ℝ) := by exact_mod_cast (show q≤3*d from by dsimp [d]; omega)
  have hB : 3*(row:ℝ)≤36*N^(2*sharedCutEta) := by linarith only [hI.2.1,hI.2.2.2.2.1]
  have hB' := mul_le_mul_of_nonneg_right hB (show 0≤N^γ by positivity)
  have hMul : (36 * N^(2*sharedCutEta))*N^γ = 36*N^(2*sharedCutEta+γ) := by
    rw [mul_assoc,←Real.rpow_add hN0]
  rw [hMul] at hB'
  have hR : 3*(3*(row:ℝ))*N^γ≤(d:ℝ) := by
    have hh : 324*N^(2*sharedCutEta+γ)≤(q:ℝ) := hScale.trans (Nat.le_ceil _)
    linarith only [hB',hD,hh]
  have hGain : W+1≤(γ-(0:ℕ)*0)*(d:ℝ) := by
    have hh := (le_max_right (8:ℝ) (60000*(|W|+1))).trans hq
    norm_num [γ]
    linarith only [hh,hD,le_abs_self W]
  have h := raw_tail_pays_effective_multiplicity (B:=3*(row:ℝ)) (β:=0) (γ:=γ)
    (A:=W) (P:=1) (K:=0) hnR (by positivity) hd hR hGain
  have h' : N*((3*(row:ℝ))^d/(d.factorial:ℝ))≤N^(-W) := by simpa using h
  unfold nativeTetraCanonicalRawCost
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

def nativeTetraGlobalExteriorFrame (n : ℕ) (hn : 4≤n) (T : Offer)
    (hT : ∀ a∈faceVerts T,a<n) (z : Fin n) (roots : Fin 3→{e // e∈faceEdges T}) :
    Σ V : TetraNativeV n,Fin 3→↑(tetraNamedSeed V.val) :=
  if hz : z.val∉faceVerts T then
    ⟨nativeTetraCanonicalVertices T z hz hT,nativeTetraCanonicalEdgeRoots T z hz hT roots⟩
  else
    let V : TetraNativeV n := ⟨Finset.range 4,by simp,fun i hi=>(Finset.mem_range.mp hi).trans_le hn⟩
    let e : ↑(tetraNamedSeed V.val) := ⟨(0,1),mem_tetraNamedSeed.mpr (by norm_num [V])⟩
    ⟨V,fun _=>e⟩

private theorem native_tetra_on_base_both_zero
    (n : ℕ) (T : Offer) (z : ℕ) (hz : z∈faceVerts T)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    nativeTetraCanonicalOwnCell n T z roots t h=0∧
      nativeTetraCanonicalEffectiveCell n T z roots hRoots t h=0 := by
  constructor
  · simp [nativeTetraCanonicalOwnCell,nativeOwnedCellRawScore,OwnedMarkedCore.valid,hz]
  · simp [nativeTetraCanonicalEffectiveCell,OwnedMarkedCore.valid,hz]

set_option maxHeartbeats 25000000 in
theorem eventually_native_owned_tetra_roster_annealed (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
      (hRoots : Function.Injective roots) (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∀ a∈faceVerts T,a<n) → (∀ i,t i≤1) →
      (∑ z : Fin n,∑ h∈Q.outcomes,Q.weight h*
        |nativeTetraCanonicalOwnCell n T z.val roots t h-
          nativeTetraCanonicalEffectiveCell n T z.val roots hRoots t h|)≤
        (5/2:ℝ)*(n:ℝ)^(-9/4:ℝ)+7*(n:ℝ)^(-19:ℝ)+24*(n:ℝ)^(-W) := by
  classical
  filter_upwards [eventually_native_tetra_disabled_full_exterior,eventually_actual_native_canonical_tetra_cell,
    eventually_native_tetra_canonical_raw_total W,eventually_ge_atTop (4:ℕ)] with n hE hC hRaw hn
  intro T roots hRoots t Q hT ht
  let F (z : Fin n) := nativeTetraGlobalExteriorFrame n hn T hT z roots
  let A (z : Fin n) (h : PrefixTrace (lowerCommonSteps n)) :=
    nativeTetraDisabledFullExteriorAtPrefix n T (F z).1 (F z).2 t h
  let C := nativeTetraCanonicalRawCost (nativeTerminalDepth n) (sharedUpperRows n)
  have hPoint (z : Fin n) (h : PrefixTrace (lowerCommonSteps n)) :
      |nativeTetraCanonicalOwnCell n T z.val roots t h-
         nativeTetraCanonicalEffectiveCell n T z.val roots hRoots t h|≤
           (1/2:ℝ)*A z h+C := by
    by_cases hz : z.val∈faceVerts T
    · obtain ⟨h₁,h₂⟩ := native_tetra_on_base_both_zero n T z.val hz roots hRoots t h
      rw [h₁,h₂,sub_zero,abs_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (native_tetra_full_exterior_nonneg n T _ _ t h))
        (native_tetra_canonical_raw_nonneg _ _)
    · have hFrame : F z =
          ⟨nativeTetraCanonicalVertices T z hz hT,nativeTetraCanonicalEdgeRoots T z hz hT roots⟩ := by
        unfold F nativeTetraGlobalExteriorFrame
        exact dite_eq_left hz
      unfold A
      rw [hFrame]
      exact hC T z hz hT roots hRoots t h ht
  have hSum := hE T (fun z=>(F z).1) (fun z=>(F z).2) (fun _=>t)
  have hSum' : (∑ z : Fin n,∑ h∈Q.outcomes,Q.weight h*A z h)≤
      5*(n:ℝ)^(-9/4:ℝ)+14*(n:ℝ)^(-19:ℝ) := hSum
  have hTotal (z : Fin n) : (∑ h∈Q.outcomes,Q.weight h*((1/2:ℝ)*A z h+C))=
      (1/2:ℝ)*(∑ h∈Q.outcomes,Q.weight h*A z h)+C := by
    simp only [mul_add,Finset.sum_add_distrib,mul_left_comm]
    rw [←Finset.mul_sum,←Finset.sum_mul,Q.total,one_mul]
  calc
    _≤∑ z : Fin n,∑ h∈Q.outcomes,Q.weight h*((1/2:ℝ)*A z h+C) :=
      Finset.sum_le_sum (fun z _=>Finset.sum_le_sum
        (fun h hh=>mul_le_mul_of_nonneg_left (hPoint z h) (Q.weight_nonneg h hh)))
    _=(1/2:ℝ)*(∑ z : Fin n,∑ h∈Q.outcomes,Q.weight h*A z h)+(n:ℝ)*C := by
      simp only [hTotal,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _≤(1/2:ℝ)*(5*(n:ℝ)^(-9/4:ℝ)+14*(n:ℝ)^(-19:ℝ))+24*(n:ℝ)^(-W) :=
      add_le_add (mul_le_mul_of_nonneg_left hSum' (by norm_num)) hRaw
    _=_ := by ring

end
end JSP960.TrueFourCycle
