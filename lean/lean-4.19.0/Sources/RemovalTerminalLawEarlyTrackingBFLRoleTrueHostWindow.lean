module

public import BookPrivateCavityBFLForwardActualGuard
public import RemovalTerminalLawEarlyTrackingBFLRoleChronologicalBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity BookJointSurvival

theorem bflRole_host_rounded_lower (d ε η : ℝ) (j : ℕ)
    (hpay : (j:ℝ)+1≤(η-ε)*d) :
    (1-η)*d≤((⌊(1-ε)*d⌋₊-j:ℕ):ℝ) := by
  have hFloor : (1-ε)*d < (⌊(1-ε)*d⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hSub : (⌊(1-ε)*d⌋₊:ℝ)-(j:ℝ)≤((⌊(1-ε)*d⌋₊-j:ℕ):ℝ) := by
    by_cases hHit : j≤⌊(1-ε)*d⌋₊
    · rw [Nat.cast_sub hHit]
    · have h : (⌊(1-ε)*d⌋₊:ℝ)<(j:ℝ) := by exact_mod_cast Nat.lt_of_not_ge hHit
      exact le_trans (sub_nonpos.mpr h.le) (Nat.cast_nonneg _)
  linarith only [hFloor,hSub,hpay]

theorem bflRole_true_host_rounding {N : ℕ} (g : Graph)
    (hNodup : g.Nodup) (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (T : Finset Offer) (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N)
    (d c ε η : ℝ) (j : ℕ)
    (hd : 0≤d) (hc : 0≤c) (hε : 0≤ε) (he1 : ε≤1)
    (hδη : ε≤η)
    (hpayd : (j:ℝ)+1≤(η-ε)*d) (hpayc : (j:ℝ)+1≤(η-ε)*c)
    (hD : ∀ u : Fin N, |(degree g u.val:ℝ)-d|≤ε*d)
    (hC : ∀ u v : Fin N,u≠v→
      |((allPairWedges T g (canonicalEdge u.val v.val)).card:ℝ)-c|≤ε*c) :
    ∃ dl du cl cu,
      BFLForwardHostBounds (N:=N) g dl du cl cu ∧
      (1-η)*d≤((dl-j:ℕ):ℝ) ∧ (1-η)*c≤((cl-j:ℕ):ℝ) ∧
      (du:ℝ)≤(1+η)*d ∧ (cu:ℝ)≤(1+η)*c := by
  have hdl := mul_nonneg (sub_nonneg.mpr he1) hd
  have hcl := mul_nonneg (sub_nonneg.mpr he1) hc
  have hdu : 0≤(1+ε)*d := by positivity
  have hcu : 0≤(1+ε)*c := by positivity
  refine ⟨⌊(1-ε)*d⌋₊,⌊(1+ε)*d⌋₊,⌊(1-ε)*c⌋₊,⌊(1+ε)*c⌋₊,?_,
    bflRole_host_rounded_lower d ε η j hpayd,bflRole_host_rounded_lower c ε η j hpayc,
    (Nat.floor_le hdu).trans (mul_le_mul_of_nonneg_right (add_le_add_right hδη 1) hd),
    (Nat.floor_le hcu).trans (mul_le_mul_of_nonneg_right (add_le_add_right hδη 1) hc)⟩
  apply bflHostBounds_of_actual_prefix g hNodup hg T hT
  · intro u
    have ⟨hl,hu⟩ := abs_le.mp (hD u)
    exact ⟨by exact_mod_cast ((Nat.floor_le hdl).trans (by linarith only [hl]) :
        (⌊(1-ε)*d⌋₊:ℝ)≤(degree g u.val:ℝ)),
      (Nat.le_floor_iff hdu).mpr (by linarith only [hu])⟩
  · intro u v huv
    have ⟨hl,hu⟩ := abs_le.mp (hC u v huv)
    exact ⟨by exact_mod_cast ((Nat.floor_le hcl).trans (by linarith only [hl]) :
        (⌊(1-ε)*c⌋₊:ℝ)≤((allPairWedges T g (canonicalEdge u.val v.val)).card:ℝ)),
      (Nat.le_floor_iff hcu).mpr (by linarith only [hu])⟩

end JSP960.RemovalTerminalLaw
