module

public import RemovalTerminalLawEarlyTrackingBFLOuterBound
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
public import RemovalTerminalLawEarlyTrackingBFLMomentUniform
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1400000 in
/-- Two-sided actual outer-copy concentration. The upper count cap is
paid by the positive excursion itself and is not an independent
assumption. A previously proved simultaneous physical pin tail supplies
the sole auxiliary guard cost. -/
theorem bflOuter_two_sided_given_pin_guard
    (l : LadderState) (hl : LadderGood l) (y N : ℕ) (rho : ℕ→Fin N)
    (T : Finset Offer) (stop : TrackingState→Prop)
    (m scale L r P : ℕ→ℝ) (θ β ε : ℝ) (n : ℕ) (s : TrackingState)
    (h0 : s.index=0) (hθ : 0≤θ) (hβ : 0≤β)
    (hm : ∀ i,3<m i) (hS : ∀ i,0<scale i)
    (hScale : ∀ i<n,scale (i+1)=scale i*(1-3/m i)^(bflOuterEdges l y).card)
    (hL : ∀ i,0<L i) (hr : ∀ i,0≤r i) (hP : ∀ i,0≤P i)
    (hsmall : ∀ i<n, θ*(3*(bflOuterEdges l y).card*P i+1)≤scale (i+1))
    (hg : ∀ z,¬stop z → z.index<n → (ordinaryChoices T z.graph ∅).Nonempty →
      z.graph.Nodup ∧ L z.index≤((ordinaryChoices T z.graph ∅).card:ℝ) ∧
      (∀ e∈z.graph.toFinset,
        |((trackingWedges T z.graph e).card:ℝ)-
          3*((ordinaryChoices T z.graph ∅).card:ℝ)/m z.index|≤r z.index) ∧
      (∀ u∈ordinaryChoices T z.graph ∅,∀ e∈offerEdges u,e∈bflHostEdgeRoster N))
    (hpin : trackingHit T ∅ stop
      (fun z => z.index≤n ∧ ¬stop z ∧ ∃ ed∈bflOuterEdges l y,∃ e∈bflHostEdgeRoster N,
        P z.index≤((bflOuterPinnedCopies l y N rho z.graph ed e).card:ℝ)) n s≤ε) :
    let k := (bflOuterEdges l y).card
    let score := fun z : TrackingState => (bflOuterRootedCopies l y N rho z.graph:ℝ)/scale z.index
    let μ := score s
    let K i := (μ+β)*scale i
    let J i := 3*k*P i+1
    let D i := 3*k*K i/m i+K i*k*r i/L i
    let B i := (K i*(k*r i+(k.choose 2:ℝ))/L i+K i*(k.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
    trackingHit T ∅ stop (fun z => z.index≤n ∧ β≤|score z-μ|) n s ≤
      2*Real.exp (-θ*β+∑ i∈Finset.range n,(θ*B i+θ^2*J i*D i/(scale (i+1))^2))+ε := by
  dsimp only
  let k := (bflOuterEdges l y).card
  let score := fun z : TrackingState => (bflOuterRootedCopies l y N rho z.graph:ℝ)/scale z.index
  let μ := score s
  let K i := (μ+β)*scale i
  let J i := 3*k*P i+1
  let D i := 3*k*K i/m i+K i*k*r i/L i
  let B i := (K i*(k*r i+(k.choose 2:ℝ))/L i+K i*(k.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
  let εs := Real.exp (-θ*β+∑ i∈Finset.range n,(θ*B i+θ^2*J i*D i/(scale (i+1))^2))
  let pin (z : TrackingState) := z.index≤n ∧ ¬stop z ∧ ∃ ed∈bflOuterEdges l y,
    ∃ e∈bflHostEdgeRoster N,P z.index≤((bflOuterPinnedCopies l y N rho z.graph ed e).card:ℝ)
  let pos (z : TrackingState) := z.index≤n ∧ μ+β≤score z
  let neg (z : TrackingState) := z.index≤n ∧ -μ+β≤-score z
  let G := fun z => stop z ∨ pin z
  have hμ : 0≤μ := by dsimp [μ,score]; exact div_nonneg (Nat.cast_nonneg _) (hS _).le
  have hK (i : ℕ) : 0≤K i := mul_nonneg (add_nonneg hμ hβ) (hS _).le
  have hpay (z : TrackingState) (hz : ¬G z) (hi : z.index<n)
      (hc : score z<μ+β) (ha : (ordinaryChoices T z.graph ∅).Nonempty) :
      z.graph.Nodup ∧ (bflOuterRootedCopies l y N rho z.graph:ℝ)≤K z.index ∧
      L z.index≤((ordinaryChoices T z.graph ∅).card:ℝ) ∧
      (∀ e∈z.graph.toFinset,
        |((trackingWedges T z.graph e).card:ℝ)-
          3*((ordinaryChoices T z.graph ∅).card:ℝ)/m z.index|≤r z.index) ∧
      (∀ ed∈bflOuterEdges l y,∀ u∈ordinaryChoices T z.graph ∅,∀ e∈offerEdges u,
        ((bflOuterPinnedCopies l y N rho z.graph ed e).card:ℝ)≤P z.index) := by
    have hstop : ¬stop z := fun h => hz (Or.inl h)
    obtain ⟨hnd,hL,hr,hhost⟩ := hg z hstop hi ha
    refine ⟨hnd,((div_lt_iff₀ (hS z.index)).mp hc).le,hL,hr,?_⟩
    intro ed hed u hu e he
    apply le_of_lt
    apply lt_of_not_ge
    intro H
    exact hz (Or.inr ⟨hi.le,hstop,ed,hed,e,hhost u hu e he,H⟩)
  have hPos : trackingHit T ∅ G pos n s≤εs := by
    have H := bflOuter_normalized_hit_of_physical_caps l hl y N rho T G
      m scale K L r P θ 1 (μ+β) n s h0 hθ (by norm_num) hm hS hScale hK hL hr hP hsmall
      (by intro z hz hi hsc ha; exact hpay z hz hi (by simpa only [one_mul] using hsc) ha)
    have HH := trackingHit_accepted_cutoff T ∅ G pos n (fun _ hz => hz.1) n n s le_rfl (by omega)
    rw [HH]
    simpa only [one_mul,add_sub_cancel_left,score,μ,εs] using H
  have hNeg : trackingHit T ∅ (fun z => G z∨pos z) neg n s≤εs := by
    have H := bflOuter_normalized_hit_of_physical_caps l hl y N rho T (fun z => G z∨pos z)
      m scale K L r P θ (-1) (-μ+β) n s h0 hθ (by norm_num) hm hS hScale hK hL hr hP hsmall
      (by
        intro z hz hi _ ha
        have hp : score z<μ+β := lt_of_not_ge (fun h => hz (Or.inr ⟨hi.le,h⟩))
        exact hpay z (fun h => hz (Or.inl h)) hi hp ha)
    have HH := trackingHit_accepted_cutoff T ∅ (fun z => G z∨pos z) neg n (fun _ hz => hz.1)
      n n s le_rfl (by omega)
    rw [HH]
    simpa only [neg_mul,one_mul,neg_div,add_sub_cancel_left,score,μ,εs] using H
  have Habs (z : TrackingState) :
      z.index≤n ∧ β≤|score z-μ| → neg z ∨ pos z := by
    intro ⟨hi,h⟩
    rcases le_total (score z) μ with he|he
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
      exact ⟨hi,by linarith⟩
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
      exact ⟨hi,by linarith⟩
  change trackingHit T ∅ stop (fun z => z.index≤n ∧ β≤|score z-μ|) n s≤2*εs+ε
  calc
    _ ≤ trackingHit T ∅ stop (fun z => neg z ∨ pos z) n s :=
      trackingHit_mono T ∅ stop _ _ Habs _ _
    _ ≤ trackingHit T ∅ G (fun z => neg z ∨ pos z) n s+trackingHit T ∅ stop pin n s :=
      trackingHit_split_new_guard T ∅ stop _ pin n s
    _ ≤ (trackingHit T ∅ (fun z => G z∨pos z) neg n s+trackingHit T ∅ G pos n s)+ε :=
      add_le_add (trackingHit_or_split_new_guard T ∅ G neg pos n s) hpin
    _ ≤ _ := by linarith only [hNeg,hPos]

end JSP960.RemovalTerminalLaw
