module

public import TerminalDegreeLateEnergyPortableDegreeGuard
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Finset Real Asymptotics
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival IntegerCut
open scoped Topology Classical
noncomputable section

def portableBFLBeforeStrips (η : ℝ) (N M : ℕ) (γ : ℝ) (i : ℕ) (G : JSP960.TerminalInvariants.Graph) : Prop :=
  i≤actualCut η N ∧ physicalCompleteStateOK N ⟨G,i,fun _ => 0,fun _ => 0⟩ ∧
    ∀ j∈bflStripCatalogue N M,
      bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j
        ⟨G,i,fun _ => 0,fun _ => 0⟩<1

theorem portableBFL_density_ceil {N M i : ℕ} {η : ℝ} (hN : 12≤N) (hi : i≤actualCut η N)
    (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η) :
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤sharedBFLp N i := by
  let ε : ℝ := η
  let m₀ : ℝ := (N.choose 2:ℝ)
  have hx : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hm : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hP := (integer_cut_polynomial_corridor hη hη1 hN).1
  have hh : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤actualFraction ε N :=
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hMcut])).trans hP
  have hi' : (i:ℝ)≤(actualCut η N:ℝ) := by exact_mod_cast hi
  change (i:ℝ)≤(actualCut ε N:ℝ) at hi'
  exact hh.trans (div_le_div_of_nonneg_right (by linarith only [hi']) hm.le)

theorem portableBFL_zeta_bound {N M i : ℕ} {η : ℝ} {γ : ℝ} (hN : 12≤N) (hi : i≤actualCut η N)
    (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η) :
    0<sharedBFLζ N M γ i ∧ sharedBFLζ N M γ i≤(N:ℝ)^(-γ) := by
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp := portableBFL_density_ceil hN hi hη hη1 hMcut
  have hp0 := (Real.rpow_pos_of_pos hx (-(1/2:ℝ)+1/(M:ℝ))).trans_le hp
  unfold sharedBFLζ bflNoiseZeta
  have hp' : 0<bflNoiseDensity (N.choose 2:ℝ) i := hp0
  exact ⟨by positivity,(div_le_iff₀ hp').mpr
    (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.le _))⟩

theorem portableBFL_state_live {N M i : ℕ} {η : ℝ} {γ : ℝ} {G : JSP960.TerminalInvariants.Graph}
    (hN : 12≤N) (hM : 3≤M) (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η)
    (hg : portableBFLBeforeStrips η N M γ i G) :
    G.Nodup ∧ (G.toFinset.card:ℝ)=(N.choose 2:ℝ)-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      ∀ e∈G, |((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)-sharedBFLD N i|≤
        bflSignedWeight M 1 0*sharedBFLζ N M γ i*sharedBFLD N i := by
  let z : TrackingState := ⟨G,i,fun _ => 0,fun _ => 0⟩
  have hOK : physicalCompleteStateOK N z := hg.2.1
  have hMass : (G.toFinset.card:ℝ)=(N.choose 2:ℝ)-3*(i:ℝ) :=
    (physicalCompleteStateOK_realMass hOK).symm
  have hDensity := portableBFL_density_ceil hN hg.1 hη hη1 hMcut
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hm₀ : (0:ℝ)<(N.choose 2:ℝ) := by exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hp : 0<sharedBFLp N i := (Real.rpow_pos_of_pos hx _).trans_le hDensity
  have hm : 0<(N.choose 2:ℝ)-3*(i:ℝ) :=
    (div_pos_iff_of_pos_right hm₀).mp hp
  have hG : G.toFinset.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (hMass ▸ hm))
  refine ⟨hOK.1,hMass,hG,hOK.2.2,?_⟩
  intro e he
  have he' := hOK.2.2 e he
  let a : Fin N := ⟨e.1,he'.1.trans he'.2⟩
  let b : Fin N := ⟨e.2,he'.2⟩
  have hab : a≠b := fun h => he'.1.ne (congrArg Fin.val h)
  have h := bflRole_actual_pairs_before_exit hM (sharedBFLp N) (sharedBFLζ N M γ) z
    a b hab (physicalCompleteOffers N) (fun _ => mem_physicalCompleteOffers)
    (fun u hu => (hOK.2.2 u hu).1) hp (portableBFL_zeta_bound hN hg.1 hη hη1 hMcut).1 hg.2.2
  have heq : canonicalEdge a.val b.val=e := by
    dsimp [a,b,canonicalEdge]
    rw [min_eq_left he'.1.le,max_eq_right he'.1.le]
  rw [heq,allPairWedges_eq_live _ _ _ he] at h
  exact h

theorem eventually_portable_live_row_from_strips (η a γ : ℝ) (M : ℕ) (hM : 3≤M)
    (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η) (hGap : a<γ) :
    ∀ᶠ N : ℕ in atTop, ∀ i G,portableBFLBeforeStrips η N M γ i G →
      portableLiveRowGuard η N ((N:ℝ)^(-a)) i G := by
  let C := bflSignedWeight M 1 0
  have hC : 0≤C := by dsimp [C,bflSignedWeight]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hGap)).eventually_ge_atTop C)
  filter_upwards [hGrow,eventually_ge_atTop (12:ℕ)] with N hGrowN hN i G hG
  obtain ⟨_,_,_,_,hRows⟩ := portableBFL_state_live hN hM hη hη1 hMcut hG
  refine ⟨hG.1,hG.2.1,?_⟩
  intro e he
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hCδ : C*(N:ℝ)^(-γ)≤(N:ℝ)^(-a) := by
    have HH := mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hx.le (-γ))
    change C*(N:ℝ)^(-γ)≤(N:ℝ)^(γ-a)*(N:ℝ)^(-γ) at HH
    rw [← Real.rpow_add hx,show γ-a+ -γ = -a by ring] at HH
    exact HH
  have hZ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hη hη1 hMcut).2
  have hδ := (mul_le_mul_of_nonneg_left hZ hC).trans hCδ
  have hD0 : 0≤sharedBFLD N i := by unfold sharedBFLD; positivity
  have h := (hRows e (List.mem_toFinset.mp he)).trans (mul_le_mul_of_nonneg_right hδ hD0)
  rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking]
  exact h

#print axioms eventually_portable_live_row_from_strips
end
end JSP960.BookPrivateCavity.SameM
