module

public import TrueFourCycleNativeTerminalRate
public import BookPrivateCavityWheelMartingale
@[expose] public section

/-! The suffix sum ranges over live triangles, not over an n³ pool.
At the actual handoff total live edge incidence supplies the required
1.51 exponent without a probability estimate on triangle counts. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem eventually_native_terminal_cut_counts :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph),
      (g.toFinset.card:ℝ)=lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) →
      (∀ e,(incidence (suffixCatalog T g).toFinset e).card≤sharedUpperRows n) →
      (g.toFinset.card:ℝ)≤(n:ℝ)^2 ∧
      (((suffixCatalog T g).toFinset.card:ℕ):ℝ)≤(n:ℝ)^(151/100:ℝ) ∧
      ((1+2*sharedUpperRows n:ℕ):ℝ)^2≤(n:ℝ)^(1/100:ℝ) := by
  have hA := eventual_const_rpow_absorption (c:=4)
    (a:=3/2+3*sharedCutEta) (b:=(151/100:ℝ)) (by norm_num [sharedCutEta])
  have hRowA := eventual_const_rpow_absorption (c:=625)
    (a:=4*sharedCutEta) (b:=(1/100:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [native_terminal_integer_bounds,hA,hRowA,eventually_ge_atTop (12:ℕ)]
    with n hX hA hR hn
  intro T g hg hr
  let N := (n:ℝ)
  let D := lowerCommonD n
  let p := lowerCommonP n
  let r := sharedUpperRows n
  let X := (g.toFinset.card:ℝ)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hN1 : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  obtain ⟨hD,hDu,_,_,hRU,_,_,_,_,_⟩ := hX
  have hm : lowerCommonM₀ n= N*(N-1)/2 := lowerCommonM₀_matches_completeMass n
  have hM : lowerCommonM₀ n≤N^2/2 := by rw [hm]; nlinarith
  have hM0 : 0<lowerCommonM₀ n := by
    rw [hm]
    have hBig : (12:ℝ)≤N := by change (12:ℝ)≤(n:ℝ); exact_mod_cast hn
    exact div_pos (mul_pos hN (by linarith)) (by norm_num)
  have hp : X=lowerCommonM₀ n*p := by
    change _=(lowerCommonM₀ n)*((lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))/lowerCommonM₀ n)
    rw [show X=lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) from hg]
    field_simp
  obtain ⟨_,hP,_,_⟩ := integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hMpow : X≤N^(3/2+sharedCutEta) := by
    rw [hp]
    have hp0 : 0≤p := nonneg_of_mul_nonneg_right (show 0≤lowerCommonM₀ n*p by rw [←hp]; positivity) hM0
    have h : lowerCommonM₀ n*p≤(N^2/2)*(2*N^sharedCutEta/N^(1/2:ℝ)) :=
      mul_le_mul hM hP hp0 (by positivity)
    apply h.trans_eq
    have hN2 : N^2=N^(2:ℝ) := (Real.rpow_natCast N 2).symm
    rw [hN2]
    calc
      _ = N^(2:ℝ)*N^sharedCutEta/N^(1/2:ℝ) := by ring
      _ = _ := by rw [←Real.rpow_add hN,←Real.rpow_sub hN]; congr 1; ring
  have hX2 : X≤N^2 := by linarith only [hg,hM,Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n),sq_nonneg N]
  have hEqInc (e : Edge) :
      edgeHitChoices (liveProposals T g) e=incidence (suffixCatalog T g).toFinset e := by
    ext U
    simp [edgeHitChoices,incidence,suffixCatalog,mem_faceEdges]
  have hMInc := live_edgeHit_mass T g
  simp_rw [hEqInc] at hMInc
  have hUpper :
      3*((suffixCatalog T g).toFinset.card:ℝ)≤X*(r:ℝ) := by
    have hI : (suffixCatalog T g).toFinset=liveProposals T g := by simp [suffixCatalog]
    rw [hI,←hMInc]
    calc
      _ ≤ ∑ _ ∈ g.toFinset,(r:ℝ) := Finset.sum_le_sum (fun e _ => by exact_mod_cast hr e)
      _ = _ := by simp [X]
  have hRD : (r:ℝ)≤12*N^(2*sharedCutEta) := by linarith
  have hSum : ((suffixCatalog T g).toFinset.card:ℝ)≤4*N^(3/2+3*sharedCutEta) := by
    have h1 := mul_le_mul hMpow hRD (Nat.cast_nonneg _) (by positivity)
    have h2 : N^(3/2+sharedCutEta)*(12*N^(2*sharedCutEta))=12*N^(3/2+3*sharedCutEta) := by
      rw [←mul_assoc,mul_comm (N^(3/2+sharedCutEta)) 12,mul_assoc,←Real.rpow_add hN]
      congr 2
      ring
    rw [h2] at h1
    linarith
  have hNon : 1≤N^(2*sharedCutEta) := Real.one_le_rpow hN1
    (mul_nonneg (by norm_num) sharedCutEta_lower_admissible.1.le)
  have hB : (1+2*(r:ℝ))≤25*N^(2*sharedCutEta) := by linarith
  have hB' := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1+2*(r:ℝ)) hB 2
  rw [mul_pow,←Real.rpow_mul_natCast hN.le,
    show (2*sharedCutEta)*(2:ℕ)=4*sharedCutEta by push_cast; ring] at hB'
  have hLast : (1+2*(r:ℝ))^2≤N^(1/100:ℝ) := by
    norm_num only [OfNat.ofNat,pow_succ,pow_zero,mul_one] at hB'
    exact hB'.trans hR
  exact ⟨hX2,hSum.trans hA,by push_cast; exact hLast⟩

end
end JSP960.TrueFourCycle

