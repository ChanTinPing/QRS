module

public import RemovalTerminalLawEarlyTrackingBFLRoleNormalizedDrift
public import BookPrivateCavityBFLForwardNoiseProcess
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

theorem bflRole_noiseScore_as_centered {N : ℕ} (s t : LadderState)
    (hs : LadderGood s) (ht : LadderGood t) (c : LadderLetter) (hc : ladderStep s c=some t)
    (a b : Fin N) (M : ℕ) (γ m₀ : ℝ) (z : TrackingState) (hp : 0<bflNoiseDensity m₀ z.index) :
    let q := (N:ℝ)*(bflNoiseDensity m₀ z.index)^c.edgeCount
    bflNoiseScore t s ht hs a b M γ m₀ z=
      (((bflRootedCopies t ht.1 N a b z.graph:ℝ))-q*(bflRootedCopies s hs.1 N a b z.graph:ℝ))/
      (bflNoiseZeta N M γ m₀ z.index*bflNoiseScale t N m₀ z.index) := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hζ : 0<bflNoiseZeta N M γ m₀ z.index := by unfold bflNoiseZeta; positivity
  have hS : 0<bflNoiseScale s N m₀ z.index := by unfold bflNoiseScale; positivity
  have hT : 0<bflNoiseScale t N m₀ z.index := by unfold bflNoiseScale; positivity
  have hEq : bflNoiseScale t N m₀ z.index =
      (N:ℝ)*(bflNoiseDensity m₀ z.index)^c.edgeCount*bflNoiseScale s N m₀ z.index :=
    bflTemplateScale_step _ _ _ _ c hs hc
  dsimp [bflNoiseScore]
  field_simp [hζ.ne',hS.ne',hT.ne']
  rw [hEq]
  ring

theorem bflRole_noise_barrier_ratio (N M : ℕ) (γ m₀ ω : ℝ) (i : ℕ) (t : LadderState)
    (h0 : 0<m₀) (hm : 3<m₀-3*(i:ℝ)) (he : 1≤t.edges.card) :
    ω*bflNoiseZeta N M γ m₀ (i+1)*bflNoiseScale t N m₀ (i+1)=
      (ω*bflNoiseZeta N M γ m₀ i*bflNoiseScale t N m₀ i)*
        (1-3/(m₀-3*(i:ℝ)))^(t.edges.card-1) := by
  rw [bflNoiseZeta_succ N M γ m₀ i h0 (by linarith),bflNoiseScale_succ t N m₀ i h0 (by linarith)]
  let r : ℝ := 1-3/(m₀-3*(i:ℝ))
  have hr : 0<r := by
    unfold r
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hm)
  have hP : r^t.edges.card=r^(t.edges.card-1)*r := by
    rw [←pow_succ, Nat.sub_add_cancel he]
  change ω*(bflNoiseZeta N M γ m₀ i/r)*(bflNoiseScale t N m₀ i*r^t.edges.card)=
    (ω*bflNoiseZeta N M γ m₀ i*bflNoiseScale t N m₀ i)*r^(t.edges.card-1)
  rw [hP]
  field_simp [hr.ne']


theorem bflRole_noise_ratio_succ (N : ℕ) (m₀ : ℝ) (i k : ℕ)
    (h0 : 0<m₀) (hm : 0<m₀-3*(i:ℝ)) :
    (N:ℝ)*(bflNoiseDensity m₀ (i+1))^k =
      ((N:ℝ)*(bflNoiseDensity m₀ i)^k)*(1-3/(m₀-3*(i:ℝ)))^k := by
  rw [bflNoiseDensity_succ m₀ i h0 hm,mul_pow,mul_assoc]

end JSP960.RemovalTerminalLaw
