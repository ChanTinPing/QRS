module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongValidRoster
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongCellFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual physical link rows, not the weighted generator rows.
Proving the cap by an integer floor does not introduce an additive
1 at every move. -/
theorem effective_proxy_native_endpoint_link_rows
    {n : ℕ} {a : ℝ} {g : Graph} {all : Finset Offer}
    (hn : 1≤n) (ha : 0<a) (hg : NativeTerminalEndpoint n a all g)
    (hD : 0<lowerCommonD n) :
    ∀ u : GraphVertex g,∀ x,∑ y,effectivePhysicalLink g u (lowerCommonD n) x y≤2 := by
  classical
  let D := lowerCommonD n
  let T := liveProposals all g
  have hw : ∀ t∈T,Eligible g t := fun _ ht=>(mem_filter.mp ht).2
  have hPool : ∀ t,Eligible g t→t∈T := fun t ht=>mem_filter.mpr ⟨hg.covers t ht,ht⟩
  have hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hg.canonical e (List.mem_toFinset.mp he)
  let Δ := ⌊2*D⌋₊
  have hΔ : ∀ e∈g.toFinset,(edgeHitChoices T e).card≤Δ := by
    intro e he
    apply (Nat.le_floor_iff (by positivity)).mpr
    have hL := (abs_le.mp (hg.live e he)).2
    have hN : (1:ℝ)≤n := by exact_mod_cast hn
    have hA : (n:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    linarith only [hL,mul_le_mul_of_nonneg_right hA hD.le]
  intro u x
  have h := (effective_physical_link_rows g T hw hPool hSort hg.bounded hΔ D hD.le u).1 x
  exact h.trans (show (Δ:ℝ)*D⁻¹≤2 from
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0≤2*D)) (inv_nonneg.mpr hD.le)).trans_eq
      (by unfold D; field_simp [hD.ne']))

private theorem effective_proxy_long_count_poly_le_exp (L : ℕ) : ((L:ℝ)+1)^2≤4^L := by
  have h (j : ℕ) : j+1≤2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      omega
  have hR : (L:ℝ)+1≤2^L := by exact_mod_cast h L
  calc
    _ ≤ ((2:ℝ)^L)^2 := pow_le_pow_left₀ (by positivity) hR 2
    _ = _ := by rw [←pow_mul,show L*2=2*L by omega,pow_mul];norm_num

set_option maxHeartbeats 9500000 in
/-- Whole actual occupied long-cell score at one arbitrary length.
This uses the exact named support injection and cancels D^L path
extensions against the paid physical density D^-L. It is uniform
in all actual horizon vectors and any fixed distinguished-root
assignment in the selected seed roster. -/
theorem effective_proxy_native_whole_long_roster_at_length :
    ∀ᶠ n : ℕ in atTop,∀ (k : ℕ) (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      let D := lowerCommonD n
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      0<D → 4*(k+2)≤nativeTerminalDepth n →
      ∀ (F : Finset Offer), (∀ T∈F,Eligible g T) →
      ∀ (roots : (T : CutFace F)→Fin 3→{e // e∈faceEdges T.val})
        (t : CutFace F→Fin 3→ℝ), (∀ T j,t T j∈Icc (0:ℝ) 1) →
      let X := EffectiveProxyLongConeIndex n k g F
      let J := (univ : Finset X).filter (effectiveProxyLongConeValid (fun T=>(roots T 0).val))
      (∑ x∈J,|nativeConeCanonicalEffectiveCell n x.1.val x.2.1.val x.2.2.val
        (roots x.1) (t x.1) h|)≤
        (8*(n:ℝ)^2*(Real.sqrt (1+2*D)+1))*
          (128*D*paidWindowMass D 1)^(k+2:ℕ)/((((k+2)/2:ℕ).factorial):ℝ) := by
  filter_upwards [effective_proxy_actual_cone_long_cell_factorial,
    eventually_canonical_native_C4_handoff,eventually_ge_atTop (1:ℕ)] with n hCell hHost hn
  intro k h g D hGood hD hDepth F hF roots t ht X J
  have hEnd : nativeC4Strong n (lowerCommonSteps n) g := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g :=
    (hHost _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  have hS : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
  have hV : Fintype.card (GraphVertex g)≤n := by
    let f (u : GraphVertex g) : Fin n :=
      ⟨u.val,effective_physical_graph_vertex_bound n g u hS hG.bounded⟩
    have hi : Function.Injective f := fun _ _ h=>Subtype.ext (congrArg Fin.val h)
    exact (Fintype.card_le_of_injective f hi).trans_eq (Fintype.card_fin n)
  have hCount := effective_proxy_native_valid_roster_weighted_count n k g F
    (fun T=>(roots T 0).val) hD hS hG.bounded hV
    (effective_proxy_native_endpoint_link_rows hn native_c4_cut_a_pos hG hD)
  let L := k+2
  let R := Real.sqrt (1+2*D)+1
  let b := paidWindowMass D 1
  have hb : 0≤b := by
    unfold b paidWindowMass
    exact div_nonneg (Real.log_nonneg (by linarith only [hD])) (by positivity)
  let M := 8*(64:ℝ)^L*R*((D*b)^L/((L/2).factorial:ℝ))
  have hM : 0≤M := by unfold M R; positivity
  have hm : effectiveProxyNativeLongCellEnvelope D L≤M*(D⁻¹)^L := by
    unfold effectiveProxyNativeLongCellEnvelope M
    rw [mul_pow]
    have hDD : D^L*(D⁻¹)^L=1 := by rw [←mul_pow,mul_inv_cancel₀ hD.ne',one_pow]
    have hE : 8*(64:ℝ)^L*R*(D^L*b^L/((L/2).factorial:ℝ))*(D⁻¹)^L=
        8*(16:ℝ)^L*4^L*R*(b^L/((L/2).factorial:ℝ)) := by
      rw [show (64:ℝ)=16*4 by norm_num,mul_pow]
      calc
        _ = 8*(16:ℝ)^L*4^L*R*(b^L/((L/2).factorial:ℝ))*(D^L*(D⁻¹)^L) := by ring
        _ = _ := by rw [hDD,mul_one]
    rw [hE]
    change 8*(16:ℝ)^L*((L:ℝ)+1)^2*R*(b^L/((L/2).factorial:ℝ)) ≤ _
    have hR : 0 ≤ R := by unfold R; positivity
    gcongr
    exact effective_proxy_long_count_poly_le_exp L
  calc
    _ ≤ ∑ _x∈J,M*(D⁻¹)^L := by
      apply sum_le_sum
      intro x hx
      refine (hCell x.1.val L x.2.1.val x.2.2.val (roots x.1) (t x.1) h
        hGood (hF x.1.val x.1.property) (mem_filter.mp hx).2 hDepth ?_ hD).trans hm
      intro j
      exact ht _ _
    _ = M*((J.card:ℝ)*(D⁻¹)^L) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ M*((n:ℝ)^2*2^L) := mul_le_mul_of_nonneg_left hCount hM
    _ = _ := by
      change M*((n:ℝ)^2*2^L)=(8*(n:ℝ)^2*R)*(128*D*b)^L/((L/2).factorial:ℝ)
      unfold M
      rw [show 128*D*b=(64:ℝ)*(D*b)*2 by ring]
      simp only [mul_pow]
      ring

#print axioms effective_proxy_native_whole_long_roster_at_length
end
end JSP960.TrueFourCycle
