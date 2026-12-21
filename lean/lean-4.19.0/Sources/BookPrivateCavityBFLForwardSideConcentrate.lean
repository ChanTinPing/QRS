module

public import BookPrivateCavityBFLForwardSidePhysicalPin
public import BookPrivateCavityBFLForwardSideInitRelative
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open Filter

set_option maxHeartbeats 2600000 in
/-- Full physical and quantitative side-forward estimate, up to the same
live codegree guard as in the backward ladder.  It assumes no pin or
spectral estimate: moment order is chosen inside the proof. -/
theorem eventually_side_forward_real {j : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    {gamma eta k : ℝ} (heta : 0<eta) (hEg : eta<gamma)
    (hEm : eta<1/(2*(M:ℝ))) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (root : ℕ→Fin N) (_hR : Set.InjOn root I)
      (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (s : TrackingState)
      (m₀ eps κ : ℝ),
    s.index=0 →
    (∀ e : Edge,e.1<e.2 → e.2<N → e∈s.graph) →
    3<m₀-3*(n:ℝ) → 6*(F.edges.card:ℝ)≤m₀-3*(n:ℝ) →
    (N:ℝ)≤m₀-3*(n:ℝ) → 0<κ →
    (N:ℝ)^(2/(M:ℝ))≤κ*(m₀-3*(n:ℝ))^2 →
    0≤eps → eps≤1/2 → eps≤(N:ℝ)^(-gamma) →
    eps*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1 →
    Real.log m₀-Real.log (m₀-3*(n:ℝ))≤Real.log N →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ →
    (∀ i G,good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
        (1-eps)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(i:ℝ))^2))) →
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ (N:ℝ)^(-eta)≤|rootedExtCount (sideFullRoster F I root)
        (sideImageTests F root) z.graph/sidePhysicalScale N j F.edges.card m₀ n z.index - 1|)
        n s ≤ (N:ℝ)^(-k-1)+(n+1:ℝ)*((j+1:ℕ):ℝ)*(N:ℝ)*(N:ℝ)^(-k-4) := by
  have hM' : (3:ℝ)≤M := by exact_mod_cast hM
  have hMp : (0:ℝ)<M := by linarith
  have hη1 : eta<1 := hEm.trans_le ((div_le_iff₀
    (show 0<(2:ℝ)*M by positivity)).mpr (by norm_num; linarith))
  obtain ⟨r,hr⟩ := exists_nat_gt ((k+4)*(M:ℝ))
  let K := 1+r*(j+4)
  have hr' : k+4<(r:ℝ)/(M:ℝ) := (lt_div_iff₀ hMp).mpr hr
  let C := Real.exp (((r*F.edges.card:ℕ):ℝ)*(5+((r*F.edges.card:ℕ):ℝ))) *
      (((2*(K:ℝ))^(j+1))^r)
  have hnum := tendsto_natCast_atTop_atTop.eventually
    (eventually_side_harmonic_numeric M F.edges.card (j+1) hM heta hEg hEm)
  have hdec := tendsto_natCast_atTop_atTop.eventually
    (eventually_side_exponential_small _ _ (k+1) hEm (by linarith))
  have hpin := tendsto_natCast_atTop_atTop.eventually
    (eventually_side_pin_moment_small M r C (k+4) hr')
  have hinit := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hη1)).eventually_ge_atTop
       (4*((j+1:ℕ):ℝ)*((I.card+(j+1):ℕ):ℝ)))
  filter_upwards [eventually_ge_atTop (max 1 (I.card+(j+1))),hnum,hdec,hpin,hinit]
    with N hN hn hd hhpin hinitN
  intro root hR T good n s m₀ eps κ h0 hComplete hm hmLarge hmN hκ hD hE hE1 hEB hEP hlog hp hg
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (le_max_left ..).trans hN
  have hNp : (0:ℝ)<N := by linarith
  have hNat : 0<N := by omega
  let m := m₀-3*(n:ℝ)
  let D := κ*m^2
  let θ := (N:ℝ)^(1/(2*(M:ℝ)))
  let a := (N:ℝ)^(-eta)
  let xi := (N:ℝ)^(-1/(M:ℝ))
  let scale := sidePhysicalScale N j F.edges.card m₀ n
  have hD1 : 1≤D := (Real.one_le_rpow hN1 (by positivity)).trans hD
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hlog0 : 0≤Real.log m₀-Real.log m :=
    sub_nonneg.mpr (Real.log_le_log (by dsimp [m]; linarith) (by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  obtain ⟨hθsmall,hBudget⟩ := hn eps D m (Real.log m₀-Real.log m) hE hEB hD hmN hlog0 hlog
  have hsi : scale s.index=(N:ℝ)^(j+1) := by
    rw [h0]; simp [scale, sidePhysicalScale, hm0.ne']
  have hInit := sideComplete_initial_relative F I hI root hR s.graph hComplete hNat ((le_max_right ..).trans hN)
  have ha0 : ((j+1:ℕ):ℝ)*((I.card+(j+1):ℕ):ℝ)/(N:ℝ)≤a/4 := by
    have hprod : (N:ℝ)*a=(N:ℝ)^(1-eta) := by
      dsimp [a]
      nth_rw 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hNp]
      congr 1
    apply (div_le_iff₀ hNp).mpr
    have hA : (a/4)*(N:ℝ)=(N:ℝ)^(1-eta)/4 := by rw [← hprod]; ring
    rw [hA]
    linarith only [hinitN]
  have hInitAbs : |rootedExtCount (sideFullRoster F I root) (sideImageTests F root)
      s.graph/scale s.index-1|≤a/4 := by rw [hsi]; exact hInit.trans ha0
  have hGuard (z : TrackingState) (hz : good z.index z.graph) :
    z.graph.Nodup ∧ (z.graph.toFinset.card:ℝ)=m₀-3*(z.index:ℝ) ∧
      (∀ e∈z.graph,(1-eps)*(κ*(m₀-3*(z.index:ℝ))^2)≤((trackingWedges T z.graph e).card:ℝ) ∧
        ((trackingWedges T z.graph e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(z.index:ℝ))^2)) := by
    obtain ⟨hnd,hM0,_,_,H⟩ := hg _ _ hz
    exact ⟨hnd,hM0,H⟩
  obtain ⟨hS,hScale⟩ := side_physical_scale_laws (j:=j) (q:=F.edges.card) (n:=n) (m₀:=m₀) hNat (by linarith only [hm])
  have hPin := side_real_pin_uniform_numeric F I hI root r K M le_rfl hM hSz T good n s.graph
    m₀ eps κ hN1 (hN1.trans hmN) hD1 hE hκ hEP hp hg
  have hε := side_actual_normalized_abs_with_pin_charge F root (sideFullRoster F I root)
    (by
      unfold sideFullRoster
      exact Finset.filter_subset _ _) T good n s m₀ κ eps xi D θ a (a/4) scale h0
    (Real.rpow_nonneg hNp.le _) (by dsimp [a]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
    hInitAbs hm hmLarge hκ (by linarith only [hD1]) le_rfl hE hE1
    (Real.rpow_nonneg hNp.le _) hS (fun i hi =>
      side_physical_scale_budget F hM hSz hN1 (by linarith only [hm]) hp i hi)
    hScale hθsmall (fun z hz _ _ => hGuard z hz) ((N:ℝ)^(-k-4))
    (fun i hi p t => (hPin i hi p t).trans (by simpa only [neg_add_rev,add_comm, sub_eq_add_neg] using hhpin))
  refine hε.trans (add_le_add_left ?_ _)
  have hΔ := Real.exp_le_exp.mpr (show -θ*(a-a/4)+
      (θ*(48*(F.edges.card:ℝ)*eps+24*(F.edges.card:ℝ)^2/D+36*(F.edges.card:ℝ)^2/m)+
        θ^2*(72*(F.edges.card:ℝ)*(3*((j+1:ℕ):ℝ)+1)*xi))*(Real.log m₀-Real.log m)/3≤
        -(θ*a)/2 by linarith only [hBudget])
  exact (mul_le_mul_of_nonneg_left hΔ (by norm_num)).trans (by
    simpa only [neg_add_rev,add_comm, sub_eq_add_neg] using hd)

end JSP960.BookPrivateCavity

