module

public import BookPrivateCavityBFLForwardSideComplete
public import BookPrivateCavityThinWheelInstantiation
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- At the physical BFL cutoff the numerical side assumptions follow
from the actual complete-host size and the single density inequality. -/
theorem eventually_side_thin_numerics (M q : ℕ) (hM : 3≤M) {gamma : ℝ} (hgamma : 0<gamma) :
    ∀ᶠ N : ℕ in atTop, ∀ (m₀ eps : ℝ) (n : ℕ),
      (N:ℝ)^2/4≤m₀ → 0≤eps → eps≤(N:ℝ)^(-gamma) →
      (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ →
      let m := m₀-3*(n:ℝ);
      let κ := (N:ℝ)/m₀^2;
      3<m ∧ 6*(q:ℝ)≤m ∧ (N:ℝ)≤m ∧ 0<κ ∧ (N:ℝ)^(2/(M:ℝ))≤κ*m^2 ∧
      eps≤1/2 ∧ eps*(Real.log m₀-Real.log m)≤1 ∧ Real.log m₀-Real.log m≤Real.log N := by
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hMu : 0≤(1:ℝ)/(M:ℝ) := by positivity
  have hLog := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hgamma).bound (show 0<(1:ℝ) by norm_num))
  have hSN := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually_ge_atTop (4:ℝ))
  have hε := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_neg_atTop hgamma).eventually (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num)))
  filter_upwards [eventually_ge_atTop (max 4 (6*q)),hLog,hSN,hε] with N hN hL hS hE
  intro m₀ eps n hm₀ hE0 hEU hp
  dsimp only
  let m := m₀-3*(n:ℝ)
  let κ := (N:ℝ)/m₀^2
  let p := m/m₀
  have h6 : (6:ℝ)*q≤N := by exact_mod_cast (le_max_right ..).trans hN
  have h4 : (4:ℝ)≤N := by exact_mod_cast (le_max_left ..).trans hN
  have hN0 : (0:ℝ)<N := by linarith
  have hN1 : (1:ℝ)≤N := by linarith
  have hm0 : 0<m₀ := lt_of_lt_of_le (by positivity) hm₀
  have hp0 : 0<p := (Real.rpow_pos_of_pos hN0 _).trans_le hp
  have hmP : 0<m := (div_pos_iff_of_pos_right hm0).mp hp0
  have hκ : 0<κ := div_pos hN0 (sq_pos_of_pos hm0)
  have hp' : (N:ℝ)^(-(1/2:ℝ))≤p :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hMu])).trans hp
  have hMN : (N:ℝ)≤m := by
    have H := mul_le_mul hm₀ hp' (Real.rpow_nonneg hN0.le _) hm0.le
    have hmP' : m₀*p=m := mul_div_cancel₀ _ hm0.ne'
    rw [hmP'] at H
    have hscale : (N:ℝ)^2/4*(N:ℝ)^(-(1/2:ℝ))=(N:ℝ)*(N:ℝ)^(1/2:ℝ)/4 := by
      rw [div_mul_eq_mul_div,← Real.rpow_natCast,← Real.rpow_add hN0]
      norm_num only [Nat.cast_ofNat]
      nth_rw 2 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hN0]
      congr 2
      norm_num
    rw [hscale] at H
    refine le_trans ?_ H
    have H0 := mul_le_mul_of_nonneg_left hS hN0.le
    linarith only [H0]
  have hD : (N:ℝ)^(2/(M:ℝ))≤κ*m^2 := by
    have hEq : κ*m^2=(N:ℝ)*p^2 := by dsimp [κ,p]; field_simp
    have hLeft : (N:ℝ)*((N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ)))^2 = (N:ℝ)^(2/(M:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hN0.le]
      nth_rw 1 [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hN0]
      norm_num only [Nat.cast_ofNat]
      congr 1
      ring
    rw [hEq,← hLeft]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hp 2) hN0.le
  have hLogBound : Real.log m₀-Real.log m≤Real.log N/2 := by
    have H := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hp'
    change Real.log ((N:ℝ)^(-(1/2:ℝ)))≤Real.log (m/m₀) at H
    rw [Real.log_rpow hN0,Real.log_div hmP.ne' hm0.ne'] at H
    linarith only [H]
  rw [Real.norm_of_nonneg (Real.log_nonneg hN1),Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
    one_mul] at hL
  have hEL : eps*(Real.log m₀-Real.log m)≤1 := by
    refine ((mul_le_mul_of_nonneg_left hLogBound hE0).trans ?_).trans (show (1:ℝ)/2≤1 by norm_num)
    have H : eps*(Real.log N/2) ≤ (N:ℝ)^(-gamma)*((N:ℝ)^gamma/2) :=
      mul_le_mul hEU (div_le_div_of_nonneg_right hL (by norm_num))
        (div_nonneg (Real.log_nonneg hN1) (by norm_num)) (Real.rpow_nonneg hN0.le _)
    refine H.trans_eq ?_
    rw [← mul_div_assoc, ← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]
  exact ⟨by change 3<m; linarith only [hMN,h4],h6.trans hMN,hMN,hκ,hD,hEU.trans hE,hEL,
    hLogBound.trans (by linarith [Real.log_nonneg hN1])⟩

set_option maxHeartbeats 2500000 in
theorem eventually_side_forward_at_cutoff {j : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s) (hw : ladderRun s w=some t)
    (hR0 : 0∈I) (hR1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    {gamma eta k : ℝ} (heta : 0<eta) (hEg : eta<gamma)
    (hEm : eta<1/(2*(M:ℝ))) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (root : ℕ→Fin N) (_hR : Set.InjOn root I)
      (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (x : TrackingState)
      (m₀ eps : ℝ),
    n≤N^2 → x.index=0 →
    (∀ e : Edge,e.1<e.2 → e.2<N → e∈x.graph) →
    (N:ℝ)^2/4≤m₀ → 0≤eps → eps≤(N:ℝ)^(-gamma) →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ →
    let κ := (N:ℝ)/m₀^2;
    (∀ i G,good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
        (1-eps)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(i:ℝ))^2))) →
    (∀ face,face∈T ↔ faceVerts face⊆Finset.range N) →
    (∀ i G,i≤n → good i G →
      let p := (m₀-3*(i:ℝ))/m₀;
      let a := (N:ℝ)^(-eta);
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      (∀ u : Fin N, (1-a/2)*((N:ℝ)*p)≤(degree G u.val:ℝ) ∧
        (degree G u.val:ℝ)≤(1+a/2)*((N:ℝ)*p)) ∧
      (∀ u v : Fin N, u≠v →
        (1-a/2)*((N:ℝ)*p^2)≤((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ) ∧
        ((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ)≤(1+a/2)*((N:ℝ)*p^2))) →
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let a := (N:ℝ)^(-eta);
    let count (z : TrackingState) := ((fullSideLadderRoster t ht I root z.graph).card:ℝ);
    let S (z : TrackingState) := (N:ℝ)^(j+1+w.length) *
      ((m₀-3*(z.index:ℝ))/m₀)^(F.edges.card+(w.map LadderLetter.edgeCount).sum);
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ good z.index z.graph ∧
        ¬((1-a)^(w.length+1)*S z≤count z ∧ count z≤(1+a)^(w.length+1)*S z)) n x ≤
    (N:ℝ)^(-k) := by
  have hg0 : 0<gamma := heta.trans hEg
  filter_upwards [eventually_ge_atTop (max 2 (4*(j+1))),
    eventually_side_forward_full F I hI s t w hs hw hR0 hR1 hCov hEdges M hM hSz heta hEg hEm hk,
    eventually_side_thin_numerics M F.edges.card hM hg0] with N hN hFull hNum
  intro root hR T good n x m₀ eps hn hx hComplete hM0 hE hEB hp
  dsimp only
  intro hg hT hBands
  let κ := (N:ℝ)/m₀^2
  obtain ⟨hm,hLarge,hmN,hκ,hD,hE1,hEP,hlog⟩ := hNum m₀ eps n hM0 hE hEB hp
  have H := hFull root hR T good n x m₀ eps κ hx hComplete hm hLarge hmN hκ hD hE hE1 hEB hEP hlog hp hg hT hBands
  refine H.trans ?_
  have hnN : ((n:ℕ):ℝ)≤(N:ℝ)^2 := by exact_mod_cast hn
  have hN2 : (2:ℝ)≤N := by exact_mod_cast (le_max_left ..).trans hN
  have hN0 : (0:ℝ)<N := by linarith
  have hB : (4:ℝ)*((j+1:ℕ):ℝ)≤N := by exact_mod_cast (le_max_right ..).trans hN
  have hP1 : (N:ℝ)^(-k-1)≤(N:ℝ)^(-k)/2 := by
    rw [Real.rpow_sub hN0,Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) (by norm_num) hN2
  have hP2 : (n+1:ℝ)*((j+1:ℕ):ℝ)*(N:ℝ)≤(N:ℝ)^4/2 := by
    have hZ : (n+1:ℝ)≤2*(N:ℝ)^2 := by nlinarith only [hnN,hN2]
    have hZ' := mul_le_mul_of_nonneg_right
      (mul_le_mul hZ (show ((j+1:ℕ):ℝ)≤(N:ℝ)/4 by linarith only [hB])
        (Nat.cast_nonneg _) (show (0:ℝ)≤2*(N:ℝ)^2 by positivity)) hN0.le
    refine hZ'.trans_eq ?_
    ring
  have hP3 := mul_le_mul_of_nonneg_right hP2 (Real.rpow_nonneg hN0.le (-k-4))
  have hRhs : (N:ℝ)^4/2*(N:ℝ)^(-k-4) = (N:ℝ)^(-k)/2 := by
    rw [div_mul_eq_mul_div,← Real.rpow_natCast,← Real.rpow_add hN0]
    congr 2
    norm_num
  rw [hRhs] at hP3
  linarith only [hP1,hP3]


end JSP960.BookPrivateCavity

