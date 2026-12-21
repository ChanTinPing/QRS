module

public import BookPrivateCavityBFLSharedRows
public import TerminalDegreeLateEnergyPortableMovingRows
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology

theorem eventually_portableBFL_uniform_rows (M : ℕ) (hM : 3≤M) {ε : ℝ} (hε : 0≤ε) (he1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε)
    {γ γ' : ℝ} (hΓ : γ'<γ) :
    ∀ᶠ N : ℕ in atTop, ∀ i G, portableBFLBeforeStrips ε N M γ i G →
      let m := (N.choose 2:ℝ)-3*(i:ℝ)
      let K := (N:ℝ)/(N.choose 2:ℝ)^2
      let δ := (N:ℝ)^(-γ')
      G.Nodup ∧ (G.toFinset.card:ℝ)=m ∧ G.toFinset.Nonempty ∧
        (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
        ∀ e∈G,(1-δ)*(K*m^2)≤((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
           ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤(1+δ)*(K*m^2) := by
  let C := bflSignedWeight M 1 0
  have hC : 0≤C := by dsimp [C,bflSignedWeight]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hΓ)).eventually_ge_atTop C)
  filter_upwards [hGrow,eventually_ge_atTop (12:ℕ)] with N hGrowN hN i G hG
  dsimp only
  obtain ⟨hNo,hMass,hNon,hLabel,hRows⟩ := portableBFL_state_live hN hM hε he1 hMcut hG
  refine ⟨hNo,hMass,hNon,hLabel,?_⟩
  intro e he
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hCδ : C*(N:ℝ)^(-γ)≤(N:ℝ)^(-γ') := by
    have HH := mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hx.le (-γ))
    rw [← Real.rpow_add hx,show γ-γ'+ -γ = -γ' by ring] at HH
    exact HH
  have hZ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hε he1 hMcut).2
  have hδ := (mul_le_mul_of_nonneg_left hZ hC).trans hCδ
  have hD0 : 0≤sharedBFLD N i := by unfold sharedBFLD; positivity
  have H := abs_le.mp ((hRows e he).trans (mul_le_mul_of_nonneg_right hδ hD0))
  have hEq : (N:ℝ)/(N.choose 2:ℝ)^2*((N.choose 2:ℝ)-3*(i:ℝ))^2=sharedBFLD N i := by
    unfold sharedBFLD sharedBFLp bflNoiseDensity
    ring
  rw [hEq]
  constructor <;> linarith only [H.1,H.2]

theorem portableBFL_cutoff_numerics {N M : ℕ} (hN : 12≤N) {ε : ℝ} (hε : 0≤ε) (he1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε) :
    let H := actualCut ε N
    let x := (N:ℝ)
    let m₀ := (N.choose 2:ℝ)
    H+1≤N^2 ∧ x^2/4≤m₀ ∧ 3≤m₀-3*(H:ℝ) ∧
      x^(-(1/2:ℝ)+1/(M:ℝ))≤sharedBFLp N H ∧ 1≤sharedBFLD N H ∧
      Real.log m₀-Real.log (m₀-3*(H:ℝ))≤Real.log x := by
  dsimp only
  let H := actualCut ε N
  let m₀ := (N.choose 2:ℝ)
  have hx : (12:ℝ)≤N := by exact_mod_cast hN
  have hx1 : (1:ℝ)≤N := by linarith
  have hh := integer_cut_log_and_edges hε he1 hN
  have hm : 3≤m₀-3*(H:ℝ) := by
    refine le_trans ?_ hh.1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith only [hx] : (3:ℝ)^2≤N)
  have hHi : H+1≤N^2 := by
    have hh : ((H+1:ℕ):ℝ)≤(N:ℝ)^2 := by
      push_cast
      dsimp [m₀] at hm
      rw [Nat.cast_choose_two] at hm
      nlinarith only [hm,show (0:ℝ)≤N by positivity]
    exact_mod_cast hh
  have hLo : (N:ℝ)^2/4≤m₀ := by
    dsimp [m₀]
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (show (0:ℝ)≤N by positivity) (show 0≤(N:ℝ)-2 by linarith)]
  have hD : 1≤sharedBFLD N H := by
    change (1:ℝ)≤actualCodegreeTarget ε N
    exact (Real.one_le_rpow hx1 (by positivity : 0≤2*ε)).trans
      (integer_cut_polynomial_corridor hε he1 hN).2.2.1
  refine ⟨hHi,hLo,hm,portableBFL_density_ceil hN le_rfl hε he1 hMcut,hD,?_⟩
  have hL : Real.log m₀-Real.log (m₀-3*(H:ℝ))≤(1/2:ℝ)*Real.log (N:ℝ) := hh.2.2
  linarith only [hL,Real.log_nonneg hx1]

end JSP960.BookPrivateCavity

