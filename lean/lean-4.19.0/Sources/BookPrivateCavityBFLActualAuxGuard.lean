module

public import BookPrivateCavityBFLOuterFamily
public import BookPrivateCavityBFLForwardNoiseProcess
public import RemovalTerminalLawEarlyTrackingBFLRoleCodegreeCorridor
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology

noncomputable def sharedBFLH (N : ℕ) : ℕ := actualCut (1/10000000000:ℝ) N
noncomputable def sharedBFLp (N : ℕ) (i : ℕ) : ℝ := bflNoiseDensity (N.choose 2:ℝ) i
noncomputable def sharedBFLζ (N M : ℕ) (γ : ℝ) (i : ℕ) : ℝ :=
  bflNoiseZeta N M γ (N.choose 2:ℝ) i
noncomputable def sharedBFLD (N : ℕ) (i : ℕ) : ℝ := (N:ℝ)*(sharedBFLp N i)^2

def sharedBFLBeforeStrips (N M : ℕ) (γ : ℝ) (i : ℕ) (G : JSP960.TerminalInvariants.Graph) : Prop :=
  i≤sharedBFLH N ∧ physicalCompleteStateOK N ⟨G,i,fun _ => 0,fun _ => 0⟩ ∧
    ∀ j∈bflStripCatalogue N M,
      bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j
        ⟨G,i,fun _ => 0,fun _ => 0⟩<1

theorem sharedBFL_density_ceil {N M i : ℕ} (hN : 12≤N) (hi : i≤sharedBFLH N)
    (hMcut : 1/(M:ℝ)≤1/10000000000) :
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤sharedBFLp N i := by
  let ε : ℝ := 1/10000000000
  let m₀ : ℝ := (N.choose 2:ℝ)
  have hx : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hm : 0<m₀ := by
    change (0:ℝ)<(N.choose 2:ℝ)
    exact_mod_cast (Nat.choose_pos (show 2≤N by omega))
  have hP := (integer_cut_polynomial_corridor (show 0≤ε by norm_num [ε])
    (show ε≤1/2 by norm_num [ε]) hN).1
  have hh : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤actualFraction ε N :=
    (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [ε]; linarith only [hMcut])).trans hP
  have hi' : (i:ℝ)≤(sharedBFLH N:ℝ) := by exact_mod_cast hi
  change (i:ℝ)≤(actualCut ε N:ℝ) at hi'
  exact hh.trans (div_le_div_of_nonneg_right (by linarith only [hi']) hm.le)

theorem sharedBFL_zeta_bound {N M i : ℕ} {γ : ℝ} (hN : 12≤N) (hi : i≤sharedBFLH N)
    (hMcut : 1/(M:ℝ)≤1/10000000000) :
    0<sharedBFLζ N M γ i ∧ sharedBFLζ N M γ i≤(N:ℝ)^(-γ) := by
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp := sharedBFL_density_ceil hN hi hMcut
  have hp0 := (Real.rpow_pos_of_pos hx (-(1/2:ℝ)+1/(M:ℝ))).trans_le hp
  unfold sharedBFLζ bflNoiseZeta
  have hp' : 0<bflNoiseDensity (N.choose 2:ℝ) i := hp0
  exact ⟨by positivity,(div_le_iff₀ hp').mpr
    (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.le _))⟩

theorem sharedBFL_state_live {N M i : ℕ} {γ : ℝ} {G : JSP960.TerminalInvariants.Graph}
    (hN : 12≤N) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    (hg : sharedBFLBeforeStrips N M γ i G) :
    G.Nodup ∧ (G.toFinset.card:ℝ)=(N.choose 2:ℝ)-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      ∀ e∈G, |((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)-sharedBFLD N i|≤
        bflSignedWeight M 1 0*sharedBFLζ N M γ i*sharedBFLD N i := by
  let z : TrackingState := ⟨G,i,fun _ => 0,fun _ => 0⟩
  have hOK : physicalCompleteStateOK N z := hg.2.1
  have hMass : (G.toFinset.card:ℝ)=(N.choose 2:ℝ)-3*(i:ℝ) :=
    (physicalCompleteStateOK_realMass hOK).symm
  have hDensity := sharedBFL_density_ceil hN hg.1 hMcut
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
    (fun u hu => (hOK.2.2 u hu).1) hp (sharedBFL_zeta_bound hN hg.1 hMcut).1 hg.2.2
  have heq : canonicalEdge a.val b.val=e := by
    dsimp [a,b,canonicalEdge]
    rw [min_eq_left he'.1.le,max_eq_right he'.1.le]
  rw [heq,allPairWedges_eq_live _ _ _ he] at h
  exact h

end JSP960.BookPrivateCavity

