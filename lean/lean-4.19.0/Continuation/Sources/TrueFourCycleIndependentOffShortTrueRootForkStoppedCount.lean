module

public import TrueFourCycleIndependentOffShortTrueRootForkReadback
public import TrueFourCycleIndependentOffShortSoleAliasActualFixedWheelWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_short_root_fork_offer_eq {t u : Offer} (h : faceVerts t=faceVerts u) : t=u := by
  have h₀ : t.a∈faceVerts u := h ▸ (by simp [faceVerts] : t.a∈faceVerts t)
  have h₁ : t.b∈faceVerts u := h ▸ (by simp [faceVerts] : t.b∈faceVerts t)
  have h₂ : t.c∈faceVerts u := h ▸ (by simp [faceVerts] : t.c∈faceVerts t)
  simp only [faceVerts,mem_insert,mem_singleton] at h₀ h₁ h₂
  have hta := t.ab
  have htb := t.bc
  have hua := u.ab
  have hub := u.bc
  have ha : t.a=u.a := by omega
  have hb : t.b=u.b := by omega
  have hc : t.c=u.c := by omega
  cases t
  cases u
  simp_all

private theorem off_short_root_fork_rim_read_unique (x s : ℕ) (L : List ℕ)
    (W V : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W) (hV : OffShortAliasRimTrace x s L V) :
    W=V := by
  induction L generalizing s W V with
  | nil => cases W <;> cases V <;> simp_all [OffShortAliasRimTrace]
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hW
    | cons p W =>
      cases V with
      | nil => simp [OffShortAliasRimTrace] at hV
      | cons q V =>
        obtain ⟨hWp,hWg,_,hWt⟩ := hW
        obtain ⟨hVp,hVg,_,hVt⟩ := hV
        have hp : p=q := Prod.ext (off_short_root_fork_offer_eq (hWp.trans hVp.symm))
          (hWg.trans hVg.symm)
        rw [hp,ih y W V hWt hVt]

/-- Fixed lengths locate the initial neighbor inside the ordered
rim, even when one arm is empty. The wheel plus the order reconstruct
the entire original marked roster entry, including the actual offer. -/
theorem off_short_true_root_fork_live_bank_injection
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    ((offShortTrueRootForkRoster N d L a b G base).card:ℝ)≤
      ∑ q∈offShortAliasFixedLiveWheelBank N (1+a+b) false,
        hostSeedIndicator (offShortAliasFixedSeed N (1+a+b) false q) G := by
  let U := offShortTrueRootForkRoster N d L a b G base
  let K := (offShortAliasFixedLiveWheelBank N (1+a+b) false).filter
    (fun q=>offShortAliasFixedSeed N (1+a+b) false q⊆G.toFinset)
  let R (r : U) (q : Fin (1+a+b+1)→Fin N) : Prop :=
    q∈K ∧ ∃ (x s y z : ℕ) (A B : List ℕ),
      edge x s=r.val.1 ∧ OffShortAliasRimTrace x s A r.val.2.1.1 ∧
      OffShortAliasRimTrace x s B r.val.2.1.2 ∧
      A.length=a ∧ B.length=b ∧
      (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧ faceVerts r.val.2.2={x,y,z} ∧
      List.ofFn (fun i=>(q i).val)=x::offShortRootForkRim s A B
  have hRead (r : U) : ∃ q,R r q := by
    obtain ⟨x,s,y,z,A,B,q,he,hW,hV,ha,hb,hy,hz,hf,hq,hList,hSeed⟩ :=
      off_short_true_root_fork_actual_readback N d L a b G base hG r.val r.property
    exact ⟨q,mem_filter.mpr ⟨hq,hSeed⟩,x,s,y,z,A,B,he,hW,hV,ha,hb,hy,hz,hf,hList⟩
  let E (r : U) : K := ⟨(hRead r).choose,(hRead r).choose_spec.1⟩
  have hE : Function.Injective E := by
    intro r r' he
    have hQ : (hRead r).choose=(hRead r').choose := congrArg Subtype.val he
    obtain ⟨x,s,y,z,A,B,hRoot,hW,hV,ha,hb,hy,hz,hf,hList⟩ := (hRead r).choose_spec.2
    obtain ⟨x',s',y',z',A',B',hRoot',hW',hV',ha',hb',hy',hz',hf',hList'⟩ := (hRead r').choose_spec.2
    rw [hQ,hList'] at hList
    obtain ⟨hx,hRim⟩ := List.cons.inj hList
    obtain ⟨hs,hAA,hBB⟩ := off_short_true_root_fork_rim_injective s' s A' B' A B (ha'.trans ha.symm) hRim
    subst x' s' A' B'
    have hyEq : y'=y := Option.some.inj (hy'.symm.trans hy)
    have hzEq : z'=z := Option.some.inj (hz'.symm.trans hz)
    subst y' z'
    apply Subtype.ext
    exact Prod.ext (hRoot.symm.trans hRoot') (Prod.ext
      (Prod.ext (off_short_root_fork_rim_read_unique x s A _ _ hW hW')
        (off_short_root_fork_rim_read_unique x s B _ _ hV hV'))
      (off_short_root_fork_offer_eq (hf.trans hf'.symm)))
  have hCard : U.card≤K.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective E hE
  have hCount :
      (∑ q∈offShortAliasFixedLiveWheelBank N (1+a+b) false,
        hostSeedIndicator (offShortAliasFixedSeed N (1+a+b) false q) G)=(K.card:ℝ) := by
    unfold K
    simp only [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    unfold hostSeedIndicator
    have hSubset : (∀ e∈offShortAliasFixedSeed N (1+a+b) false q,e∈G) ↔
        offShortAliasFixedSeed N (1+a+b) false q⊆G.toFinset := by
      constructor
      · intro h e he
        exact List.mem_toFinset.mpr (h e he)
      · intro h e he
        exact List.mem_toFinset.mp (h he)
    rw [if_congr hSubset rfl rfl]
    split <;> simp
  rw [hCount]
  exact_mod_cast hCard

theorem off_short_true_root_fork_stopped_count (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d L : ℕ,∀ base : Offer,
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>((offShortTrueRootForkRoster N d L a b G base).card:ℝ))
      i 0 (physicalCompleteGraph N)≤2*((N:ℝ)*h^(1+a+b)) := by
  filter_upwards [off_short_alias_actual_fixed_wheel_width (1+a+b)] with N hWidth
  intro i hi d L base h
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ _ 0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans
    (hWidth i hi false)
  exact off_short_true_root_fork_live_bank_injection N d L a b G base (by
    have hG : offShortReleaseGood N i G := by simpa using hg
    exact hG.2.2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
