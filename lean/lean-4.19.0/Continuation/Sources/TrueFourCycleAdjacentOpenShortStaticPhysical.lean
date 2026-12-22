module

-- Source only. Static real open-word rows at the exact accepted host.
public import TrueFourCycleAdjacentOpenShortStaticBadWords
public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseLongMass
public import TrueFourCycleAdjacentOpenNativeBareLinkRows
public import TrueFourCycleAdjacentOpenNativeChord
public import TrueFourCycleEffectiveShortOccupiedPathChart
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

private theorem adjacent_open_native_bare_row_near_unit
    {n : ℕ} {a : ℝ} {g : Graph} {all : Finset Offer}
    (hg : NativeTerminalEndpoint n a all g) (hD : 0<lowerCommonD n) :
    ∀ u : GraphVertex g,∀ x,∑ y,effectivePhysicalLink g u (lowerCommonD n) x y≤1+(n:ℝ)^(-a) := by
  let D := lowerCommonD n
  let T := liveProposals all g
  let H := 1+(n:ℝ)^(-a)
  have hT : ∀ j∈T,Eligible g j := fun _ hj=>(mem_filter.mp hj).2
  have hPool : ∀ j,Eligible g j→j∈T := fun j hj=>mem_filter.mpr ⟨hg.covers j hj,hj⟩
  have hG : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hg.canonical e (List.mem_toFinset.mp he)
  have hH : 0≤H := by unfold H; positivity
  let Δ := ⌊H*D⌋₊
  have hHD : 0≤H*D := mul_nonneg hH hD.le
  have hΔ : ∀ e∈g.toFinset,(edgeHitChoices T e).card≤Δ := by
    intro e he
    apply (Nat.le_floor_iff hHD).mpr
    have h := (abs_le.mp (hg.live e he)).2
    change ((edgeHitChoices T e).card:ℝ)-D≤(n:ℝ)^(-a)*D at h
    unfold H
    linarith only [h]
  intro u x
  have h := (effective_physical_link_rows g T hT hPool hG hg.bounded hΔ D hD.le u).1 x
  exact h.trans ((mul_le_mul_of_nonneg_right (Nat.floor_le hHD) (inv_nonneg.mpr hD.le)).trans_eq
    (by rw [mul_assoc,mul_inv_cancel₀ hD.ne',mul_one]))

private theorem eventually_adjacent_open_static_row_power {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,∀ L : ℕ,(L:ℝ)≤(1+Real.log (n:ℝ))^2 →
      (1+(n:ℝ)^(-a))^L≤2 := by
  have ha2 : 0<a/2 := by positivity
  have hLog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hPow := ((tendsto_rpow_neg_atTop ha2).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_le_const hLog
  filter_upwards [effective_proxy_fixed_polylog_below_small_power 1 2 ha2 zero_le_one,
    hPow,eventually_ge_atTop (1:ℕ)] with n hN hSmall hn L hL
  let N := (n:ℝ)
  let δ := N^(-a)
  have hN₁ : 1≤N := by unfold N; exact_mod_cast hn
  have hN₀ : 0<N := zero_lt_one.trans_le hN₁
  have hLogN := Real.log_nonneg hN₁
  have hδ : 0≤δ := Real.rpow_nonneg hN₀.le _
  have hL' : (L:ℝ)≤N^(a/2) := by
    have hB : 1+Real.log N≤1+20*Real.log N := by linarith only [hLogN]
    refine (hL.trans (pow_le_pow_left₀ (by positivity) hB _)).trans ?_
    simpa only [one_mul] using hN
  have hCut : (L:ℝ)*δ≤Real.log 2 := by
    refine (mul_le_mul_of_nonneg_right hL' hδ).trans ?_
    unfold δ
    rw [←Real.rpow_add hN₀,show a/2 + -a=-(a/2) by ring]
    exact hSmall
  change (1+δ)^L≤_
  calc
    _ ≤ (Real.exp δ)^L := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using Real.add_one_le_exp δ) _
    _ = Real.exp ((L:ℝ)*δ) := by rw [Real.exp_natCast_mul]
    _ ≤ 2 := (Real.exp_le_exp.mpr hCut).trans_eq (Real.exp_log (by norm_num))

set_option maxHeartbeats 7500000 in
/-- True open path with no closing matrix. Each fixed start costs at
most two in the full static count, and at most 42(L+1)²/D for the
repeat plus proper-chord union, with the literal physical triple cap. -/
theorem eventually_adjacent_open_static_physical_debts {a : ℝ} (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,∀ g : Graph,∀ all : Finset Offer,
      NativeTerminalEndpoint n a all g → 0<lowerCommonD n →
      (∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤20) →
      ∀ (L : ℕ),(L:ℝ)≤(1+Real.log (n:ℝ))^2 →
      ∀ (u : GraphVertex g) (z : effectivePhysicalSpoke g u),
        let D := lowerCommonD n
        let I := effectivePhysicalSpoke g u
        let A := effectivePhysicalLink g u D
        let F := fun w : Fin L→I=>∏ j : Fin L,effectiveWalkStep (fun _=>A) z w j 0
        let target := fun x y : I=>edge (offEndpoint u.val x.val.val) (offEndpoint u.val y.val.val)∈g
        (∑ w,F w)≤2 ∧
        (∑ w,if ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) then F w else 0)+
        (∑ w,if Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) ∧ (∃ i j : Fin (L+1),
          i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧ target ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) i) ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j))
          then F w else 0)≤(42*((L+1:ℕ):ℝ)^2)/D := by
  filter_upwards [eventually_adjacent_open_static_row_power ha] with n hN
  intro g all hg hD hTriple L hL u z D I A F target
  let p := 1+(n:ℝ)^(-a)
  have hp : 1≤p := le_add_of_nonneg_right (by positivity)
  have hPow : p^L≤2 := hN L hL
  have hRow : ∀ x,∑ y,A x y≤p := adjacent_open_native_bare_row_near_unit hg hD u
  have hA : ∀ x y,0≤A x y := effective_physical_link_nonneg g u hD.le
  let W : AdjacentOpenPositiveStep I := ⟨A,p,zero_le_one.trans hp,hA,hRow⟩
  have hE (x y : I) : W.weight x y≤D⁻¹ := by
    dsimp only [W,A,effectivePhysicalLink]
    split
    · exact le_rfl
    · exact inv_nonneg.mpr hD.le
  have hs (e : Edge) (he : e∈g.toFinset) : e.1<e.2 := hg.canonical _ (List.mem_toFinset.mp he)
  let v : Fin n := ⟨u.val,effective_physical_graph_vertex_bound n g u hs hg.bounded⟩
  let l := effectivePhysicalRimOf n g u hs hg.bounded
  have hv (y : I) : edge v.val (l y).val∈g := by
    change edge u.val (offEndpoint u.val y.val.val)∈g
    rw [(star_edge_offEndpoint u.val y.val.val (hs _ y.val.property) y.property).1]
    exact List.mem_toFinset.mp y.val.property
  have hSupport (x y : I) (hh : edge (l x).val (l y).val∉g) : W.weight x y=0 := by
    dsimp only [W,A,effectivePhysicalLink]
    rw [ite_eq_right (fun h=>hh (List.mem_toFinset.mp h.2))]
  have hC (x y : I) (hxy : y≠x) :
      (∑ j : I,if target x j then W.weight y j else 0)≤20*D⁻¹ := by
    simpa only [Nat.cast_ofNat] using! adjacent_real_spoke_restricted_landing_row g hg.canonical v l hv W
      (inv_nonneg.mpr hD.le) hE hSupport 20 hTriple x y hxy
  refine ⟨(effective_proxy_coarse_open_word_mass A hA hRow L z).trans hPow,?_⟩
  have hBad := adjacent_open_static_bad_words (L:=L) W z target (inv_nonneg.mpr hD.le)
    (mul_nonneg (by norm_num : (0:ℝ)≤20) (inv_nonneg.mpr hD.le)) hE (by
      intro x y hxy
      refine le_of_eq_of_le ?_ (hC x y hxy)
      refine Finset.sum_congr rfl fun j _=>?_
      split_ifs <;> rfl)
  refine le_of_eq_of_le ?_ (hBad.trans ?_)
  · apply congrArg₂ (·+·) <;> refine Finset.sum_congr rfl fun w _=>?_
    · split_ifs <;> rfl
    · split_ifs <;> rfl
  have hPow' : p^(L-1)≤2 := (pow_le_pow_right₀ hp (Nat.sub_le _ _)).trans hPow
  have hInv : 0≤D⁻¹ := inv_nonneg.mpr hD.le
  change ((L+1:ℕ):ℝ)^2*(D⁻¹+20*D⁻¹)*p^(L-1)≤_
  refine (mul_le_mul_of_nonneg_left hPow' (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

#print axioms eventually_adjacent_open_static_physical_debts
end
end JSP960.TrueFourCycle
