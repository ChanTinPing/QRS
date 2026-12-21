module

public import SATTaggedAux
@[expose] public section

namespace Response.SATSign.Tagged.Packing
open Real Set Response.SAT Finset
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior
local notation "S" => 1000000000000

theorem aux_half {A : ℕ} (h : 2*A ≤ S) : 2*ux A ≤ 1 := by
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  simp only [ux,Nat.cast_ofNat]
  linarith only [h']

theorem prod_ux {a b x y : ℕ} (h : a*b ≤ x*y) : ux a*ux b ≤ ux x*ux y := by
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  simp only [ux,Nat.cast_ofNat]
  linarith only [h']

theorem weights_ux {u s U L E : ℕ} (hs : u*s + U*S ≤ S^2)
    (hu : u+U ≤ S ∨ u*S + 2*U*S ≤ S^2 + u*L + U*E) :
    ux u*ux s ≤ 1-ux U ∧
    (ux u ≤ 1-ux U ∨ ux u*(1-ux L) ≤ 1-ux U*(2-ux E)) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at h
  simp only [ux,Nat.cast_ofNat]
  refine ⟨by linarith only [h],?_⟩
  rcases hu with hu|hu
  · left
    have h' := Nat.cast_le (α:=ℝ) |>.mpr hu
    push_cast at h'
    linarith only [h']
  · right
    have h' := Nat.cast_le (α:=ℝ) |>.mpr hu
    push_cast at h'
    linarith only [h']

set_option maxHeartbeats 900000 in
theorem Aux.transport {b : Aux} {o : Offer} (he : b.functions o = true) (hb : b.bounds o = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    (ha : R Γ 0 ∈ Icc (ux o.a) (ux o.A)) (ht : R Γ 1 ∈ Icc (ux o.t) (ux o.T))
    (h : mixOK o.c o.L o.W o.ξ o.η o.s o.b = true) (hw : o.W = shift S o.u o.L) :
    ∑ i ∈ range 170, (o.c.gp i:ℝ)*R Γ i ≤
      (o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1 + read o.L (fun i => rowP Γ (i+1)) := by
  simp only [functions,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,_⟩,_⟩,_⟩,hd⟩,hy⟩,hz⟩,hv⟩,hk⟩ := he
  rw [bounds,decide_eq_true_eq] at hb
  obtain ⟨hlt,hA,ht₀,_,hu,hu',hs,hψ,hL,hU,hs₁,hu₁⟩ := hb
  have hA' : ux o.A ≤ 1 := by linarith only [aux_half hA]
  have ha' := (ux_lt hlt).le.trans hA'
  have h₃ := (Tick.exp hd).1
  rw [ux_sub (ht₀.trans hlt.le),neg_sub] at h₃
  have hv' := (Tick.psi hv).2
  rw [ux_sub_min] at hv'
  have hk' := (Tick.psi hk).1
  rw [ux_sub (ht₀.trans hlt.le)] at hk'
  have hL' := ratio_lower hA' (Tick.exp h₁).1 hk' (Tick.psi hz).2
    (ux_nonneg _) (ux_nonneg _) (prod_ux hL)
  have hU' := ratio_upper ha' (Tick.exp h₀).2 hv' (Tick.psi hy).1
    (ux_nonneg _) (prod_ux hU)
  obtain ⟨hs',hu''⟩ := weights_ux hs₁ hu₁
  obtain ⟨he₁,he₂⟩ := gap_support (ux_nonneg _) ha ht
    (highBlueR_nonneg rate_pos.le Γ _ _) (Ranti Γ (by decide : 0 ≤ 1))
    hU' hL' h₃ (ux_nonneg _) hs' hu''
  have hψ' := (ux_le hψ).trans ((Tick.psi hz).1.trans (highBluePsi_antitone ha.2))
  have hv₀ : ux o.s ≤ 1 := (ux_le hs).trans (by norm_num [ux])
  exact mixed_price hc hm h rfl hw hu hu' ⟨ux_nonneg _,hv₀⟩ hψ' he₁ he₂
#print axioms Aux.transport
end Response.SATSign.Tagged.Packing