module

public import BookPrivateCavityBFLOuterNumeric
public import BookPrivateCavityBFLOuterPinNumeric
public import BookPrivateCavityBFLForwardSideCutoff
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

set_option maxHeartbeats 3000000 in
theorem eventually_bflOuter_physical_tail
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (hy2 : 2≤y) (hyl : y<l.last)
    {γ η : ℝ} (hη : 0<η) (hηγ : η<γ) (hηM : η<1/(12*(M:ℝ)))
    (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rho : ℕ→Fin N), Set.InjOn rho (bflOuterRoots l.last y) →
      ∀ (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (m₀ δ : ℝ),
      let x := (N:ℝ)
      let s := physicalCompleteTrackingState N
      let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
      let p (i : ℕ) := m i/m₀
      let k := (bflOuterEdges l y).card
      let h := (bflOuterFree l.last y).card
      let U := x^h
      let K := x/m₀^2
      let score (z : TrackingState) := (bflOuterRootedCopies l y N rho z.graph:ℝ)/(p z.index)^k
      x^2/4≤m₀ → n+1≤N^2 → 0≤δ → δ≤x^(-γ) → x^(-(1/2:ℝ)+1/(M:ℝ))≤p n →
      (∀ i G,good i G → G.Nodup ∧
        (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
           ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) →
      trackingHit T ∅ (fun z => ¬good z.index z.graph)
        (fun z => z.index≤n ∧ U*x^(-η)≤|score z-score s|) n s ≤ x^(-q) := by
  let k := (bflOuterEdges l y).card
  let h := (bflOuterFree l.last y).card
  obtain ⟨j,hPin⟩ := eventually_outer_pin_numeric M k hM q
  let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
  have hC : 0≤C := by dsimp [C]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNume := hCast.eventually (eventually_outer_signed_numeric M k h hM
    (bfl_outer_backward_exponent M hM w l ht hB hmax y hy) C hC hη hηγ hηM)
  have hTh := eventually_side_thin_numerics M k hM (show 0<γ by linarith)
  have hPoly := hCast.eventually (eventually_two_exp_rpow_le_rpow (sub_pos.mpr hηM) (q+1))
  have hGoodL := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [LadderGood,emptyLadder]) ht).1
  filter_upwards [hNume,hTh,hPoly,hCast.eventually hPin,eventually_ge_atTop (2:ℕ)] with
    N hNumeN hThN hPolyN hPinN hN
  intro rho hρ T good n m₀ δ
  dsimp only
  intro hm₀ hn hδ hδP hp hg
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
  let p (i : ℕ) := m i/m₀
  let U := x^h
  let A := x^(1/(6*(M:ℝ)))
  let ϑ := x^(1/(12*(M:ℝ)))
  let θ := ϑ/U
  let β := U*x^(-η)
  let S (i : ℕ) := (p i)^k
  let K := x/m₀^2
  let score (z : TrackingState) := (bflOuterRootedCopies l y N rho z.graph:ℝ)/S z.index
  let μ := score s
  let pins := bflOuterEdges l y ×ˢ bflHostEdgeRoster N
  let e := 2*δ*(Real.log m₀-Real.log (m n))+(j*k:ℕ)/(K*(m n)^2)+3/(m n)
  have hN2 : (2:ℝ)≤x := by
    change (2:ℝ)≤(N:ℝ)
    exact_mod_cast hN
  have hx : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hm_pos : 0<m₀ := (show 0<x^2/4 by positivity).trans_le hm₀
  change x^(-(1/2:ℝ)+1/(M:ℝ)) ≤ p n at hp
  have hTnum := hThN m₀ δ n hm₀ hδ hδP (by simpa only [p,m,min_self] using hp)
  dsimp only at hTnum
  obtain ⟨hm,hm6,hmN,hK,hD,hδ1,hδlog,hlog⟩ := hTnum
  change _≤K*(m₀-3*(n:ℝ))^2 at hD
  have hSstart : S s.index=1 := by simp [S,p,m,s,physicalCompleteTrackingState,hm_pos.ne']
  have hμ : μ≤U := by
    unfold μ score
    rw [hSstart,div_one]
    change (bflOuterRootedCopies l y N rho (physicalCompleteGraph N):ℝ)≤U
    rw [outerCopies_complete_count l hGoodL y N rho hy2 hyl hρ]
    change (((N-4).descFactorial h:ℕ):ℝ)≤(N:ℝ)^h
    exact_mod_cast (Nat.descFactorial_le_pow (N-4) h).trans
      (Nat.pow_le_pow_left (Nat.sub_le N 4) h)
  have hμ0 : 0≤μ := by
    unfold μ score
    rw [hSstart,div_one]
    positivity
  have hcut : 1≤x^(M-2)*((m₀-3*(n:ℝ))/m₀)^(2*M) := by
    have hpp : x^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ := by
      simpa only [p,m,min_self] using hp
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hpp (2*M)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity : 0≤x^(M-2)))
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul hx.le,←Real.rpow_add hx]
    rw [Nat.cast_sub (show 2≤M by omega)]
    push_cast
    rw [show (M:ℝ)-2+(-(1/2:ℝ)+1/(M:ℝ))*(2*M)=0 by field_simp; ring,Real.rpow_zero]
  have hnume := hNumeN m₀ δ K μ n
    (by simpa only [m,min_self] using hm) (by simpa only [m,min_self] using hm6)
    (by simpa only [m,min_self] using hmN) hK (by simpa only [m,min_self] using hD)
    hδ hδ1 hδP hμ0 hμ (by simpa only [m,min_self] using hlog) hp
  dsimp only at hnume
  obtain ⟨⟨hA1,hA',hθ,hβ⟩,hsmall,hSum⟩ := hnume
  have HF := bflOuter_two_sided_real_at_cutoff M hM w l ht hB hmax y hy hye N rho T good s
    m₀ δ K A θ β n j rfl (by omega) hm hδ (by linarith only [hδ1]) hK hA1 hA' hθ hβ
    hcut (fun i hi => by
      have hh := hsmall i hi
      simpa only [C,k,U,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),Nat.cast_succ] using hh)
    hg
  dsimp only at HF
  have hPins : (pins.card:ℝ)≤(k:ℝ)*x^2 := by
    have h : (bflHostEdgeRoster N).card≤N^2 := by
      unfold bflHostEdgeRoster
      exact (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product,pow_two])
    have hh : pins.card≤k*N^2 := by
      rw [show pins.card=k*(bflHostEdgeRoster N).card by simp [pins,k,Finset.card_product]]
      exact Nat.mul_le_mul_left _ h
    change (pins.card:ℝ)≤(k:ℝ)*(N:ℝ)^2
    exact_mod_cast hh
  have he : e≤5+(j*k:ℕ) := by
    have hd : 1≤K*(m n)^2 := by
      have hh : (1:ℝ)≤x^(2/(M:ℝ)) := by
        rw [←Real.rpow_zero x]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by positivity)
      exact hh.trans (by simpa only [m,min_self] using hD)
    have h2 : (j*k:ℕ)/(K*(m n)^2)≤(j*k:ℕ) :=
      div_le_self (Nat.cast_nonneg _) hd
    have hm1 : 1≤m n := by dsimp [m]; rw [min_self]; linarith only [hm]
    have h3 : 3/m n≤3 := div_le_self (by norm_num) hm1
    have hfirst : δ*(Real.log m₀-Real.log (m n))≤1 := by simpa only [m,min_self] using hδlog
    dsimp [e]
    nlinarith only [hfirst,h2,h3]
  have hPinN' := hPinN (n+1:ℝ) (pins.card:ℝ) e (by positivity)
    (by exact_mod_cast hn : (n+1:ℝ)≤(N:ℝ)^2) (by positivity) hPins he
  have hEq : θ*β=x^(1/(12*(M:ℝ))-η) := by
    dsimp [θ,β,ϑ]
    rw [show x^(1/(12*(M:ℝ)))/U*(U*x^(-η)) = x^(1/(12*(M:ℝ)))*x^(-η) by
      have hU : 0<U := by dsimp [U]; positivity
      field_simp [hU.ne']
]
    rw [←Real.rpow_add hx,sub_eq_add_neg]
  have hExpAbs : 2*Real.exp (-(3/4)*(θ*β))≤(1/2)*x^(-q) := by
    let u := 1/(12*(M:ℝ))-η
    have hd : -(3/4)*(θ*β)≤-(x^u/131072) := by
      rw [hEq]
      change -(3/4)*x^u≤-(x^u/131072)
      linarith only [Real.rpow_nonneg hx.le u]
    have H := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by norm_num : (0:ℝ)≤2)).trans hPolyN
    refine H.trans ?_
    rw [show -(q+1)= -q + -1 by ring,Real.rpow_add hx,Real.rpow_neg_one,mul_comm (x^(-q))]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (inv_anti₀ (show (0:ℝ)<2 by norm_num) hN2)) (by positivity)
  change trackingHit T ∅ (fun z => ¬good z.index z.graph)
    (fun z => z.index≤n ∧ β≤|score z-μ|) n s≤_
  refine HF.trans ?_
  refine le_trans (add_le_add ?_ hPinN') (by ring : (1/2)*x^(-q)+(1/2)*x^(-q)=x^(-q)).le
  refine le_trans ?_ hExpAbs
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤2 by norm_num)
  apply Real.exp_le_exp.mpr
  dsimp only [θ,β,ϑ,U,k,h,K,C,A,μ,score,S,p,m] at hSum ⊢
  linarith only [hSum]

end JSP960.BookPrivateCavity

