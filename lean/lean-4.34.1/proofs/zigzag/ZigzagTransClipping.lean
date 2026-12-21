module

public import ZigzagTransRetain
public import ZigzagRepairNextPayWindow
@[expose] public section

open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {c : ℕ} {Z : Finset (Label n (c+1))}


open Filter

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem clipping_window {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    ∀ᶠ i in atTop, Clipping (u i) (a i) := by
  have x := OrderAt.base h.large
  have f := h.small.smaller (x.power 0.45) h.large (by norm_num)
  have s := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have o := (overhead_rate h).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num)
  have r := ((cost_rate h).mul (OrderAt.fixed h.large (exp_pos 1))).smaller
    ((x.power (-0.1)).mul (x.power (-0.01))) h.large (by norm_num)
  filter_upwards [wide h,Cover.starts h,Cover.falling h,s.pos,f,o,r,
    (cost_rate h).pos,normalizer_window h,charged_window h] with i w g he hs hf ho hr hp hn hc
  refine ⟨w,g,he,hs.le,?_,hn,fun V P k hP hv => ⟨hf.le,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ho.le) hp.le).trans hr.le
  · intro U hu
    obtain ⟨a,b⟩ := hc V U P k hP hv hu
    refine ⟨a,le_trans (le_of_eq ?_) b⟩
    congr 1
    ext σ
    rw [mem_filter,mem_filter]
    rfl

#print axioms clipping_window

end Response.Zigzag.Replica.FibreRepair.Transition
end
