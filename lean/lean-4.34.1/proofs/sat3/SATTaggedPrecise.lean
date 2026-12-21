module

public import SATTaggedTransport
@[expose] public section

/-! Keep the upper endpoint of the ratio at double precision. The first
moment needs 12 digits; rounding the ratio before multiplying by the
exponential remainder can cost a unit in the second-moment bound. -/
namespace Response.SATSign.Tagged.Packing
open Real Set Response.SAT Finset
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior
local notation "S" => 1000000000000

def Aux.fine (b : Aux) (o : Offer) := decide (
    o.a < o.A ∧ 2*o.A ≤ S ∧ o.t ≤ o.a ∧ o.T ≤ o.A ∧
    0 < o.u ∧ o.u ≤ S ∧ o.s ≤ S ∧ o.b ≤ b.w.l ∧
    b.L*b.w.h ≤ b.f.l*b.k.l ∧ b.e.h*b.v.h*S ≤ b.U*b.y.l ∧
    o.u*o.s + b.U ≤ S^2 ∧
    (o.u*S+b.U ≤ S^2 ∨ o.u*S^2 + 2*b.U*S ≤ S^3 + o.u*b.L*S + b.U*b.j.l))

noncomputable def ux₂ (x : ℕ) := (x:ℝ)/10^24

theorem prod_precise {a b x y : ℕ} (h : a*b*S ≤ x*y) : ux a*ux b ≤ ux₂ x*ux y := by
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  simp only [ux,ux₂,Nat.cast_ofNat]
  linarith only [h']

theorem weights_precise {u s U L E : ℕ} (hs : u*s + U ≤ S^2)
    (hu : u*S+U ≤ S^2 ∨ u*S^2 + 2*U*S ≤ S^3 + u*L*S + U*E) :
    ux u*ux s ≤ 1-ux₂ U ∧
    (ux u ≤ 1-ux₂ U ∨ ux u*(1-ux L) ≤ 1-ux₂ U*(2-ux E)) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr hs
  push_cast at h
  simp only [ux,ux₂,Nat.cast_ofNat]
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
theorem Aux.precision {b : Aux} {o : Offer} (he : b.functions o = true) (hb : b.fine o = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    (ha : R Γ 0 ∈ Icc (ux o.a) (ux o.A)) (ht : R Γ 1 ∈ Icc (ux o.t) (ux o.T))
    (h : mixOK o.c o.L o.W o.ξ o.η o.s o.b = true) (hw : o.W = shift S o.u o.L) :
    ∑ i ∈ range 170, (o.c.gp i:ℝ)*R Γ i ≤
      (o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1 + read o.L (fun i => rowP Γ (i+1)) := by
  simp only [functions,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,_⟩,_⟩,_⟩,hd⟩,hy⟩,hz⟩,hv⟩,hk⟩ := he
  rw [fine,decide_eq_true_eq] at hb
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
    (show 0 ≤ ux₂ b.U by unfold ux₂;positivity) (prod_precise hU)
  obtain ⟨hs',hu''⟩ := weights_precise hs₁ hu₁
  obtain ⟨he₁,he₂⟩ := gap_support (ux_nonneg _) ha ht
    (highBlueR_nonneg rate_pos.le Γ _ _) (Ranti Γ (by decide : 0 ≤ 1))
    hU' hL' h₃ (ux_nonneg _) hs' hu''
  have hψ' := (ux_le hψ).trans ((Tick.psi hz).1.trans (highBluePsi_antitone ha.2))
  have hv₀ : ux o.s ≤ 1 := (ux_le hs).trans (by norm_num [ux])
  exact mixed_price hc hm h rfl hw hu hu' ⟨ux_nonneg _,hv₀⟩ hψ' he₁ he₂
#print axioms Aux.precision
end Response.SATSign.Tagged.Packing