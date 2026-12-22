module

public import TrueFourCycleEffectiveSignedResourceProxyNativeWindow
public import TrueFourCycleEffectiveSignedResourceProxyRates
public import TrueFourCycleEffectiveSignedResourceProxyFlatten
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval Topology
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 10000000 in
/-- Construct the actual finite forward proxy (14) with no assumed
solution, on the full physical suffix. This uses the local source
envelopes only; global signed stability enters a separate theorem. -/
theorem effective_proxy_full_native_window (Γ : Catalog (E:=E) (T:=T)) (hit : E→T→ℝ→ℝ)
    (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ) {D p ρ : ℝ}
    (hD : 768≤D) (hp : 0≤p) (hρ : 0<ρ) (hρs : 6*ρ≤1/100)
    (hSmall : 144*p≤Real.sqrt D*ρ)
    (hPriv : EffectiveProxyPrivateData Γ hit D) (hSrc : EffectiveProxyLocalSource Γ D p Ψ C) :
    let P := effectiveProxyMixedSource Ψ
    let K := effectiveProxyNeutralSource C
    let V := fun t e q=> Ψ t t e q
    ∃ x : ℝ→EffectiveProxyState E T, x 0=(fun _=>1,fun _ _=>0) ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      (∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
        (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right P K V C t (x t))) t) ∧
      (∀ t∈Set.Icc 0 1,
        max ‖effectiveProxyNativeZ Γ hit (x t) t‖ ‖effectiveProxyNativeG Γ hit (x t) t‖≤ρ/2 ∧
        ∀ e q,0≤effectiveProxyOrdinaryOmitted P K t (x t) e q ∧
          effectiveProxyOrdinaryOmitted P K t (x t) e q≤2*effectiveLinkPhysicalProfile D t) ∧
      ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),let t := effectiveLinkPhysicalTime D u
        ‖effectiveProxyNativeZ Γ hit (x t) t‖≤(12*p/D^2)*Real.exp (3*u) ∧
        ∀ e q, |effectiveProxyOrdinaryOmitted P K t (x t) e q/Γ.omit hit e q t-1|
          ≤(13*p/D^2)*Real.exp (3*u) := by
  intro P K V
  have hD₀ : 0<D := by linarith
  let S := degreeGateNormHorizon D
  let ψ := effectiveLinkPhysicalTime D
  let uT := effectiveProxyNativeOnPhase D
  have hS : 0<S := degree_gate_normal_horizon_pos D hD₀
  have hu (u : ℝ) : uT u∈Set.Icc (0:ℝ) 1 :=
    effective_proxy_phase_in_closed_unit hD₀ (effective_core_window_clamp_mem hS.le u)
  have hT (u : ℝ) (hu : u∈Set.Icc 0 S) : effectiveProxyNativeOnPhase D u=ψ u := by
    unfold effectiveProxyNativeOnPhase
    rw [effective_core_window_clamp_eq hu]
  have htC : Continuous uT := by
    apply effective_core_clamp_continuous hS.le
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hP := effective_proxy_private_physical_bounds Γ hit hD₀ hPriv
  have hρ' : ρ≤1/16 := by linarith
  have hsqrt : Real.sqrt D≤D := by
    by_contra! H
    have H' := mul_self_lt_mul_self hD₀.le H
    nlinarith only [H',Real.sq_sqrt hD₀.le,mul_nonneg hD₀.le (show 0≤D-1 by linarith)]
  have hBd : p/D^2≤1/8 := by
    have H := mul_le_mul_of_nonneg_right hsqrt hρ.le
    have H' := mul_le_mul_of_nonneg_left hρ' hD₀.le
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [H,H',hSmall,mul_nonneg hD₀.le (show 0≤D-1 by linarith)]
  obtain ⟨x,hx0,hx,hClip,hIn⟩ := effective_proxy_native_clipped Γ hit Ψ C hρ.le hρ'
    (by norm_num : (0:ℝ)≤1/8) le_rfl hPriv.hitCont hSrc.ψCont hSrc.cCont hSrc.ψCap
    (fun t ht e q=>(hSrc.cCap t ht e q).trans hBd)
    (fun t ht e=>⟨(hP t ht e).1.le,(hP t ht e).2.1,fun q=>(hP t ht e).2.2 q |>.1⟩)
  let z := fun u=>effectiveProxyNativeZ Γ hit (x (uT u)) (uT u)
  let g := fun u=>effectiveProxyNativeG Γ hit (x (uT u)) (uT u)
  let m := fun u e=>Γ.survive hit e (uT u)
  let M := fun u e q=>Γ.omit hit e q (uT u)
  let L := effectiveProxyNativeClippedRead Γ hit x P K ρ D
  let Z := fun u e q=>L u e q/M u e q-1
  let Y := fun u=>‖fun e q=>Z u e q-z u e‖
  let w := fun u (e : E) (q : T)=>Real.exp (2*u)/D*(M u e q*M u (Γ.left e q) q*M u (Γ.right e q) q/m u e)
  let J₁ := fun u (e : E) (q : T)=>Real.exp (2*u)/D*((V (uT u) e q+L u e q*C (uT u) e q)/m u e)
  let dz := effectiveProxyRateRoot Γ z Z w J₁
  let dg := effectiveProxyRateHistory Γ Z M D
  have hmc (e : E) : Continuous (m · e) :=
    (effective_core_survive_continuous Γ hit hPriv.hitCont e).comp htC
  have hMc (e : E) (q : T) : Continuous (M · e q) :=
    (continuous_omit Γ hit hPriv.hitCont e q).comp htC
  have hm₀ (u : ℝ) (e : E) : m u e≠0 := (hP _ (hu u) e).1.ne'
  have hM₀ (u : ℝ) (e : E) (q : T) : M u e q≠0 := ((hP _ (hu u) e).2.2 q).2.ne'
  have hPc (e : E) (q : T) : Continuous (fun t=>P t e q) :=
    effective_proxy_mixed_source_continuous Ψ e q (hSrc.ψCont e q)
  have hKc (e : E) (q : T) : Continuous (fun t=>K t e q) :=
    effective_proxy_mixed_source_continuous (fun _ s=>C s) e q ((hSrc.cCont e q).comp continuous_snd)
  have hKb (t : ℝ) (ht : t∈Set.Icc 0 1) (e : E) (q : T) : |K t e q|≤t*(p/D^2) :=
    effective_proxy_neutral_source_bound C e q ht (hSrc.cCont e q).continuousOn (fun s hs=>hSrc.cCap s hs e q)
  have hDen (t : ℝ) (ht : t∈Set.Icc 0 1) (e : E) (q : T) :
      effectiveProxyPrivateHistory Γ hit t e q+ρ+K t e q≤1/2 := by
    have H := (hKb t ht e q).trans (mul_le_of_le_one_left (by positivity : 0≤p/D^2) ht.2)
    linarith only [(hP t ht e).2.2 q |>.1,hρ',hBd,(le_abs_self _).trans H]
  obtain ⟨hz,hg⟩ := effective_proxy_native_closed_coordinates Γ hit x hD₀ hx hPriv.hitCont
    (fun t ht e=>(hP t ht e).1)
  have hL := effective_proxy_native_clipped_read_cont Γ hit x P K hD₀ hρ.le hx hPriv.hitCont
    (fun e q=>(hPc e q).continuousOn) (fun e q=>(hKc e q).continuousOn) hDen
  have hZ (e : E) (q : T) : Continuous (Z · e q) :=
    (((hL e q).div (hMc e q) (fun u=>hM₀ u e q)).sub continuous_const)
  have hzC : Continuous z := hz
  have hgC : Continuous g := hg
  have hY : Continuous Y := by
    apply Continuous.norm
    exact continuous_pi fun e=>continuous_pi fun q=>(hZ e q).sub (continuous_pi_iff.mp hzC e)
  have hw (e : E) (q : T) : Continuous (w · e q) := by
    unfold w
    have hE : Continuous (fun u : ℝ=>Real.exp (2*u)/D) := by fun_prop
    exact hE.mul ((((hMc e q).mul (hMc (Γ.left e q) q)).mul (hMc (Γ.right e q) q)).div (hmc e) (fun u=>hm₀ u e))
  have hJc (e : E) (q : T) : Continuous (J₁ · e q) := by
    unfold J₁
    have hE : Continuous (fun u : ℝ=>Real.exp (2*u)/D) := by fun_prop
    have hV := ((hSrc.ψCont e q).comp (continuous_id.prodMk continuous_id)).comp htC
    exact hE.mul ((hV.add ((hL e q).mul ((hSrc.cCont e q).comp htC))).div (hmc e) (fun u=>hm₀ u e))
  have hzd := effective_proxy_rate_root_cont Γ z Z w J₁ (Set.Icc 0 S)
    (fun e=>(continuous_pi_iff.mp hzC e).continuousOn) (fun e q=>(hZ e q).continuousOn)
    (fun e q=>(hw e q).continuousOn) (fun e q=>(hJc e q).continuousOn)
  have hgd := effective_proxy_rate_history_cont Γ Z M D (Set.Icc 0 S)
    (fun e q=>(hZ e q).continuousOn) (fun e q=>(hMc e q).continuousOn)
  obtain ⟨hz0,hg0⟩ := effective_proxy_native_phase_init Γ hit x D hD₀ hPriv.paired hx0
  have hBox (u : ℝ) (H : max ‖z u‖ ‖g u‖≤ρ) :
      effectiveProxyInBox (fun t e=>Γ.survive hit e t) (effectiveProxyPrivateHistory Γ hit) ρ (uT u) (x (uT u)) :=
    (effective_proxy_dev_iff_box (fun t e=>Γ.survive hit e t) (effectiveProxyPrivateHistory Γ hit)
      (uT u) (x (uT u)) hρ.le (fun e=>(hP _ (hu u) e).1)).mp H
  have hB (u : ℝ) (hu' : u∈Set.Icc 0 S) (H : max ‖z u‖ ‖g u‖≤ρ) :
      (∀ e q,0≤L u e q ∧ L u e q≤2*Real.exp (-u)) ∧
      (∀ e,|dz u e|≤(2*p/D^2)*Real.exp (3*u)+4*Y u+(5/2)*‖z u‖) ∧
      (∀ e q,|dg u e q|≤(12/D)*(‖z u‖+Y u)) ∧
      Y u≤(6*p/D^3)*Real.exp (3*u)+4*‖g u‖ := by
    have HBox := hBox u H
    have hLe : L u=effectiveProxyOrdinaryOmitted P K (ψ u) (x (ψ u)) := by
      funext e q
      change effectiveProxyNativeClippedRead Γ hit x P K ρ D u e q=_
      rw [effective_proxy_native_clipped_read_in_box Γ hit x P K ρ D u HBox e q,hT u hu']
    have hTu := hT u hu'
    have hPrivU := hPriv.bounds u hu'
    have hRows := hPriv.rows u hu'
    have Hrow (e : E) : (∀ q∈Γ.offers e,0≤w u e q) ∧ (∑ q∈Γ.offers e,w u e q)≤21/20 := by
      simpa only [w,M,m,uT,hTu] using hRows e
    have ht := effective_proxy_phase_in_closed_unit hD₀ hu'
    have hhP (e : E) (q : T) :
        |P (ψ u) e q|/Real.exp (-u)≤(p/D^3)*Real.exp (3*u) :=
      effective_proxy_local_mixed_slot Ψ e q ht.1 (hSrc.mixed u hu' e q)
    have hPK (e : E) (q : T) := effective_proxy_mix_clip_budget hD hp hρ.le hu' ht.2
      (hPrivU e).1 hSmall (hhP e q) (hKb _ ht e q)
    have H' : max ‖effectiveProxyNativeZ Γ hit (x (ψ u)) (ψ u)‖
      ‖effectiveProxyNativeG Γ hit (x (ψ u)) (ψ u)‖≤ρ := by simpa only [z,g,uT,hTu] using H
    have HB := effective_proxy_native_stopped_local Γ hit (x (ψ u)) P K V C (w u)
      hD₀ hu'.1 hρ.le hρs (fun e=>(Hrow e).1) (fun e=>(Hrow e).2) hPrivU H'
      (fun e q=>⟨hhP e q,(hPK e q).1⟩) (fun e q=>⟨hKb _ ht e q,(hPK e q).2⟩) hp (hSrc.row u hu')
    simpa only [hLe,uT,hTu,effectiveProxyRateRoot,effectiveProxyRateHistory,dz,dg,z,g,Z,M,m,Y,J₁] using HB
  have hDphase (u : ℝ) (hu' : u∈Set.Ioo 0 S) (H : max ‖z u‖ ‖g u‖≤ρ) :
      (∀ e,HasDerivAt (z · e) (dz u e) u) ∧ ∀ e q,HasDerivAt (g · e q) (dg u e q) u := by
    have hu₀ : u∈Set.Icc 0 S := ⟨hu'.1.le,hu'.2.le⟩
    have HBox := hBox u H
    have hTu := hT u hu₀
    have hLe : L u=effectiveProxyOrdinaryOmitted P K (ψ u) (x (ψ u)) := by
      funext e q
      change effectiveProxyNativeClippedRead Γ hit x P K ρ D u e q=_
      rw [effective_proxy_native_clipped_read_in_box Γ hit x P K ρ D u HBox e q,hTu]
    have ht := degree_gate_normal_time_interval D u hD₀ hu'
    have hin := hIn (ψ u) ht (by simpa only [uT,hTu] using HBox)
    have hD' := effective_proxy_native_phase_rows Γ hit P K V C x hPriv.hitCont hPriv.paired hD₀ ht
      (fun e=>by simpa only [m,uT,hTu] using hm₀ u e) (fun e q=>by simpa only [M,uT,hTu] using hM₀ u e q) hin
    have hEq : uT=ᶠ[𝓝 u] ψ := by
      filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with v hv
      exact hT v ⟨hv.1.le,hv.2.le⟩
    have hzEq (e : E) : (z · e)=ᶠ[𝓝 u] (fun v=>effectiveProxyNativeZ Γ hit (x (ψ v)) (ψ v) e) := by
      filter_upwards [hEq] with v hv
      change effectiveProxyNativeZ Γ hit (x (uT v)) (uT v) e=_
      rw [hv]
    have hgEq (e : E) (q : T) : (g · e q)=ᶠ[𝓝 u]
        (fun v=>effectiveProxyNativeG Γ hit (x (ψ v)) (ψ v) e q) := by
      filter_upwards [hEq] with v hv
      change effectiveProxyNativeG Γ hit (x (uT v)) (uT v) e q=_
      rw [hv]
    refine ⟨fun e=>(hzEq e).hasDerivAt_iff.mpr ?_,fun e q=>(hgEq e q).hasDerivAt_iff.mpr ?_⟩
    · simpa only [dz,effectiveProxyRateRoot,w,J₁,Z,z,M,m,hLe,uT,hTu,effectiveProxyNativeZ] using hD'.1 e
    · simpa only [dg,effectiveProxyRateHistory,Z,M,hLe,uT,hTu,effectiveProxyNativeG] using hD'.2 e q
  obtain ⟨he,hec,hef,hσ,hσ',hYScale,hXScale⟩ := effective_proxy_bootstrap_numbers hD hp hSmall
  let gF := fun u (q : E×T)=>g u q.1 q.2
  have gfN (u : ℝ) : ‖gF u‖=‖g u‖ := effective_proxy_uncurry_norm (g u)
  have gfC : Continuous gF := effective_proxy_uncurry_continuous g hgC
  have hgg : g 0=0 := hg0
  have gf0 : gF 0=0 := by funext q; simp [gF,hgg]
  have H (u : ℝ) (hu' : u∈Set.Icc 0 S) : max ‖z u‖ ‖g u‖≤ρ/2 ∧
      Y u≤(400*p/D^3)*Real.exp (3*u) ∧ ‖z u‖≤(12*p/D^2)*Real.exp (3*u) := by
    rw [←gfN]
    have HF := effective_proxy_phase_first_contact z gF dz (fun u (e,q)=>dg u e q) Y
      (by norm_num : (0:ℝ)≤4) (show 0≤48/D by positivity) (show 0≤12/D by positivity)
      (show 0≤6*p/D^3 by positivity) (show 0≤2*p/D^2 by positivity) he hec
      (show ρ/2<ρ by linarith) hρ hzC gfC hY hz0 gf0 hzd
      (fun (e,q)=>hgd e q) (fun _ _=>norm_nonneg _) ?hLocal hef (by norm_num [S] at hσ ⊢; exact hσ) (by norm_num [S] at hσ' ⊢; exact hσ') u hu'
    refine ⟨HF.1,HF.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num at hYScale ⊢; exact hYScale) (Real.exp_nonneg _)),
      HF.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num at hXScale ⊢; exact hXScale) (Real.exp_nonneg _))⟩
    case hLocal =>
      intro t ht hPast
      have js (v : ℝ) (hv : v∈Set.Icc 0 t) : v∈Set.Icc 0 S := ⟨hv.1,hv.2.trans ht.2⟩
      have qb (v : ℝ) (hv : v∈Set.Icc 0 t) : max ‖z v‖ ‖g v‖≤ρ := by rw [←gfN]; exact hPast v hv
      refine ⟨fun v hv=>?_,
        fun v hv=>⟨(hB v (js v hv) (qb v hv)).2.1,fun (e,q)=>(hB v (js v hv) (qb v hv)).2.2.1 e q⟩,
        fun v hv=>?_⟩
      · exact ⟨(hDphase v ⟨hv.1,hv.2.trans_le ht.2⟩ (qb v ⟨hv.1.le,hv.2.le⟩)).1,
          fun (e,q)=>(hDphase v ⟨hv.1,hv.2.trans_le ht.2⟩ (qb v ⟨hv.1.le,hv.2.le⟩)).2 e q⟩
      · rw [gfN]
        exact (hB v (js v hv) (qb v hv)).2.2.2
  refine ⟨x,hx0,hx,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu',rfl⟩ := effective_proxy_phase_surj hD₀ ⟨ht.1.le,ht.2.le⟩
    exact hIn _ ht (by simpa only [uT,hT u hu'] using hBox u ((H u hu').1.trans (by linarith)))
  · intro t ht
    obtain ⟨u,hu',rfl⟩ := effective_proxy_phase_surj hD₀ ht
    have hTu := hT u hu'
    have h := (H u hu').1
    have Hb := hBox u (h.trans (by linarith))
    have HL := (hB u hu' (h.trans (by linarith))).1
    refine ⟨by simpa only [z,g,uT,hTu] using h,fun e q=>?_⟩
    rw [effective_link_physical_profile_time D u hD₀]
    simpa only [L,effective_proxy_native_clipped_read_in_box Γ hit x P K ρ D u Hb e q,uT,hTu] using HL e q
  · intro u hu' t
    have HF := H u hu'
    have hTu := hT u hu'
    refine ⟨by simpa only [z,uT,hTu] using HF.2.2,?_⟩
    intro e q
    have Hb := hBox u (HF.1.trans (by linarith))
    have hLe (e : E) (q : T) : L u e q=effectiveProxyOrdinaryOmitted P K t (x t) e q := by
      change effectiveProxyNativeClippedRead Γ hit x P K ρ D u e q=_
      exact (effective_proxy_native_clipped_read_in_box Γ hit x P K ρ D u Hb e q).trans (by rw [hTu])
    have hzU : |z u e|≤‖z u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z u) e
    have hYU : |Z u e q-z u e|≤Y u := by
      simpa only [Real.norm_eq_abs,Y] using
        (norm_le_pi_norm (fun q=>Z u e q-z u e) q).trans (norm_le_pi_norm (fun e q=>Z u e q-z u e) e)
    have hA : |Z u e q|≤Y u+‖z u‖ := by
      have H := abs_add_le (Z u e q-z u e) (z u e)
      rw [sub_add_cancel] at H
      exact H.trans (add_le_add hYU hzU)
    have hD' : 400*p/D^3≤p/D^2 := by
      apply sub_nonneg.mp
      have hSub : p/D^2-400*p/D^3=p*(D-400)/D^3 := by field_simp [hD₀.ne']
      rw [hSub]
      exact div_nonneg (mul_nonneg hp (by linarith)) (by positivity)
    have HZ := ((hA.trans (add_le_add (HF.2.1.trans (mul_le_mul_of_nonneg_right hD' (Real.exp_nonneg _))) HF.2.2))).trans_eq
      (by ring : (p/D^2)*Real.exp (3*u)+(12*p/D^2)*Real.exp (3*u)=(13*p/D^2)*Real.exp (3*u))
    simpa only [Z,M,uT,hTu,hLe] using HZ

#print axioms effective_proxy_full_native_window
end
end JSP960.TrueFourCycle
