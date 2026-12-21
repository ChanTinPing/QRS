module

public import ZigzagPosMomSafe
public import ZigzagPosMomSmall
public import ZigzagPosMomSbar
@[expose] public section

/-! The joint failure bound on the observed fibre, uniform outside a
single exceptional event independent of the residual profiles. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow

set_option maxHeartbeats 1400000 in
theorem safe_window {u x b k g r : ℕ → ℕ} {δ v ε κ η ρ : ℝ}
    (a : Peak u (fun i => b i+1) δ) (h : Peak x b (1+δ))
    (hx : Tendsto (fun i => (x i:ℝ)/u i) atTop (𝓝 1))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hg : Tendsto (fun i => (g i:ℝ)/b i) atTop (𝓝 0))
    (hr : OrderAt u (fun i => (r i:ℝ)+1) v)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (hv : 0 < v) (z : ℝ)
    (kp : 0 < κ) (gap : 0 < η) (ep : 0 < ε) (low : ρ < 1) :
    ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ damageBad (u i) (b i+1) v ρ →
      Safe (seen G (b i+1)) (x i) (k i) (g i) (r i) z κ η ε := by
  have half : 0 < ε/2 := by positivity
  filter_upwards [exchange_window h hk hg lo hi z kp gap half,append_window h hk lo,
      Witness.geometry_window h (by linarith) hg,tail_residual a hx hr low hv half]
    with i move ab geom envelope G good T V size P upper K small eq budget p pr pts top enough
  let R (σ : Perm (x i)) := rename σ.symm P
  let f := (internal P).card
  let Y₀ := seen G (b i+1)
  let t := graphTest Y₀ (fun H => K+r i < chi H)
  have someG : (fibre Y₀).Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have unit := conditional_unit size (graphTest_unit Y₀ someG (fun H => K+r i < chi H))
  have act := move p pr pts top rfl enough (CountGate.conditional size t) unit
  have part := full_parts p pts (by have := geom.gap;have := geom.pos;omega)
  have shape (σ : Perm (x i)) : Shape (R σ) (b i) (k i) := by
    have pm := p.moved σ.symm
    exact ⟨pm.dis,pm.cap,by unfold R;rw [topBlocks_rename,rename_card,top]⟩
  have card (σ : Perm (x i)) : (internal (R σ)).card = f := internal_rename_card P σ.symm p.dis
  have cash := averaged_spend (r:=r i) size eq small part budget
    (fun σ => ab size (shape σ) (card σ))
  have cost := cash.trans (envelope G good (lift_parts size part) size)
  have compare := conditional_mean size t (fun X => step (z+η) (Y (b i) X))
  refine compare.ge.trans (act.trans ?_)
  exact (add_le_add le_rfl cost).trans_eq (add_halves ε)

#print axioms safe_window

end CountGate

end Response.Zigzag.Replica.FibreRepair
