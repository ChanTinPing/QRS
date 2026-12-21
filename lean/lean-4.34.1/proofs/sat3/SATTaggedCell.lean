module

public import SATTaggedDebit
public import SATTaggedPrecise
@[expose] public section

/-! Close one cell for a calibrated, stationary law. None of the
quantities checked by reflection depends on that unknown law. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset Real
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior
local notation "S" => 1000000000000

set_option maxHeartbeats 1700000 in
theorem Aux.settle {B : Aux} {o : Offer} (hF : B.functions o = true) (hb : B.fine o = true)
    (hp : B.meter o = true) {Γ : ChannelLaw}
    (hc : Calibrated refPrior Γ) (hf : Γ = transform rate Γ) (hm : 0.393 ≤ mixed Γ 2 0)
    (ha : R Γ 0 ∈ Icc (ux o.a) (ux o.A)) (ht : R Γ 1 ∈ Icc (ux o.t) (ux o.T)) :
    (o.c.z:ℝ) + ((o.ξ:ℝ)*R Γ 0 + (o.η:ℝ)*R Γ 1) +
        read o.L (fun i => rowP Γ (i+1)) +
        (∑ i ∈ range 170, (o.c.gq i:ℝ)*unitCost Γ (i+1)) ≤ 0 := by
  obtain ⟨ha₀,hb₀,hA₁,hB₁,hm₀,hm₁,hprice⟩ := as_price (cast hp)
  simp only [functions,Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨he,hf'⟩,hg⟩,hh⟩,hz⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hF
  rw [fine,decide_eq_true_eq] at hb
  obtain ⟨hlt,hA,h₁,h₂,_⟩ := hb
  have he₁ := (Tick.exp he).2
  have hf₀ := (Tick.exp hf').1
  have hf₁ := (Tick.exp hf').2
  have hg' := (Tick.exp hg).1
  have hh' := (Tick.exp hh).2
  rw [ux_two h₁] at hg'
  rw [ux_two h₂] at hh'
  have ho := warning_box (b:=1-2*ux B.e.h+ux B.g.l) (g:=1-2*ux B.f.l+ux B.h.h) (Γ:=Γ) ha ht (sub_le_sub_left he₁ 1)
    (by rw [two,min_eq_left (ux_le h₁)];linarith only [he₁,hg'])
    (sub_le_sub_left hf₀ 1) (by rw [two,min_eq_left (ux_le h₂)];linarith only [hf₀,hh'])
    ha₀ hb₀ hA₁ hB₁
  have hv : 0 ≤ 1-(2*r Γ 1-r Γ 2)+tangent o := by
    have hx : r Γ 1 ≤ ux o.A := ha.2
    have hy : 0 ≤ r Γ 2 := highBlueR_nonneg rate_pos.le _ _ _
    unfold tangent
    linarith only [hx,hy,aux_half hA,ux_le h₁,ux_le h₂,ux_nonneg o.A,ux_nonneg o.a]
  have hₙ := sub_ne_zero.mpr (ux_lt hlt).ne'
  have hs := start_paid (r₀:=ux o.t) hc hm ho (ux_lt hlt) ha he₁ hf₁
    (div_mul_cancel₀ _ hₙ) rfl (z_valid h₁ h₂ hz) hv hm₀ hm₁ (div_mul_cancel₀ _ hₙ)
  refine o.pay_start hc hf hm ho (hprice.pay hc hm ?_)
  unfold debit R
  linarith only [hs]

theorem Aux.cell {B : Aux} {o : Offer} (hF : B.functions o = true) (hb : B.fine o = true)
    (hp : B.meter o = true) {p : Profile} (h : Accepted p) {β : ℕ} {pr : ℤ}
    (hpr : priorCheck p pr = true) (hv : o.verify p β pr = true)
    {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hf : Γ = transform rate Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) : Cell Γ o.a o.A o.t o.T := by
  intro ha ht
  simp only [Offer.verify,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hv
  exact o.c.sound h β hpr h₁ hc hm ha ht
    (Cut.paid hc hm ha.2 ht.2 h₂ (precision hF hb hc hm ha ht h₃ h₄)
      (settle hF hb hp hc hf hm ha ht))

#print axioms Aux.cell
end Response.SATSign.Tagged.Packing