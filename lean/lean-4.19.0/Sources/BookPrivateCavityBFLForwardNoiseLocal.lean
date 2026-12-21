module

public import BookPrivateCavityBFLForwardNoiseJump
public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators

noncomputable def bflNoiseDensity (m₀ : ℝ) (i : ℕ) : ℝ := (m₀-3*(i:ℝ))/m₀

noncomputable def bflNoiseScale (s : LadderState) (N : ℕ) (m₀ : ℝ) (i : ℕ) : ℝ :=
  (N:ℝ)^(s.last-1)*(bflNoiseDensity m₀ i)^s.edges.card

noncomputable def bflNoisePinCap (s : LadderState) (N : ℕ) (m₀ eps : ℝ) (i : ℕ) : ℝ :=
  bflNoiseScale s N m₀ i*(N:ℝ)^eps/((N:ℝ)*(bflNoiseDensity m₀ i)^2)

set_option maxHeartbeats 1600000 in
/-- Preserve the true local D_i=N p_i² in the cap.  Its small power loss
does not depend on the cutoff, so this also pays for the dense early
phase of the moving ζ proportional to 1/p. -/
theorem bflNoise_local_pin_probability (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (hRoot : ∀ e∈s.edges,1<e.2)
    {N : ℕ} (a b : Fin N) (pin : Fin (s.last+1)) (hpin : 1<pin.val) (tip : Fin N)
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (m₀ δ ε : ℝ) (n r : ℕ) (hm : 1≤m₀-3*(n:ℝ)) (hδ : 0≤δ)
    (hLog : δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1)
    (hCut : 1≤(N:ℝ)*(bflNoiseDensity m₀ n)^2)
    (hg : ∀ i G, good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+δ)*(((N:ℝ)/m₀^2)*(m₀-3*(i:ℝ))^2))) :
    let e := s.edges.card;
    let L := 1+r*(s.last+1);
    let C := Real.exp (((r*e:ℕ):ℝ)*(5+((r*e:ℕ):ℝ))) * ((((2*(L:ℝ))^(s.last-1)))^r);
    guardedHostMean T good (fun G => if bflNoisePinCap s N m₀ ε n ≤
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) G then 1 else 0) n 0 g ≤
      C*((N:ℝ)^(-ε))^r := by
  dsimp only
  let m := m₀-3*(n:ℝ)
  let p := bflNoiseDensity m₀ n
  let κ := (N:ℝ)/m₀^2
  let e := s.edges.card
  let L := 1+r*(s.last+1)
  let C := Real.exp (((r*e:ℕ):ℝ)*(5+((r*e:ℕ):ℝ))) * ((((2*(L:ℝ))^(s.last-1)))^r)
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by have H:=tip.isLt; omega)
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<p := div_pos (by linarith only [hm]) hm0
  have hκ : 0<κ := by positivity
  have hD : 0<(N:ℝ)*p^2 := by positivity
  have hS : 0<bflNoiseScale s N m₀ n := by unfold bflNoiseScale; positivity
  have hP : 0<(N:ℝ)^ε := Real.rpow_pos_of_pos hN _
  have hB : 0<bflNoisePinCap s N m₀ ε n := by unfold bflNoisePinCap; positivity
  have hK : κ*m^2=(N:ℝ)*p^2 := by
    unfold κ p bflNoiseDensity m
    field_simp
  have h := bflNoisePin_tail_at_time s hs hi hRoot a b pin hpin tip T g good m₀ δ κ _
    n r (by linarith only [hm]) hδ hκ hB hCut hg
  dsimp only at h
  rw [bflNoise_free_card s hs] at h
  have hratio : (2*(L:ℝ))^(s.last-1)*bflNoiseScale s N m₀ n / ((N:ℝ)*p^2) /
      bflNoisePinCap s N m₀ ε n = (2*(L:ℝ))^(s.last-1)*(N:ℝ)^(-ε) := by
    unfold bflNoisePinCap
    rw [Real.rpow_neg hN.le]
    field_simp [hS.ne',hD.ne',hP.ne']
    unfold p
    ring
  refine h.trans ?_
  change Real.exp (((r*e:ℕ):ℝ)*(2*δ*(Real.log m₀-Real.log m)+((r*e:ℕ):ℝ)/(κ*m^2)+3/m)) *
    ((2*(L:ℝ))^(s.last-1)*bflNoiseScale s N m₀ n / ((N:ℝ)*p^2) /
      bflNoisePinCap s N m₀ ε n)^r≤C*((N:ℝ)^(-ε))^r
  rw [hratio,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold C
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : ((r*e:ℕ):ℝ)/(κ*m^2)≤((r*e:ℕ):ℝ) :=
    (div_le_self (by positivity) (hK.symm ▸ hCut))
  have h2 : (3:ℝ)/m≤3 := div_le_self (by norm_num) hm
  change δ*(Real.log m₀-Real.log m)≤1 at hLog
  nlinarith only [h1,h2,hLog]

end JSP960.BookPrivateCavity

