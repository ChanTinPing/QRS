module

public import ERBandRoom
public import ERBandUniform
@[expose] public section

/-! Every late size has a genuine single-pool stage. The same exceptional
probability and relative tolerance work throughout the telescope. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem late_buffer (hv : Function.Involutive rev)
    (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (pos : ∀ a, 0 < supply hd π a) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → n < N d l i →
      Buffer hd π rev n (n*B l-hiddenPairs l i) (hiddenPairs l i) (radius i) ∧
        exposure A l n (n*B l-hiddenPairs l i) (radius i) ≤ lossTail A i := by
  filter_upwards [room_of_mass l (marginal hd π) pos,exposure_uniform hd A l,loss_small A]
    with i room rare small
  intro n lo hi
  have hn : 0 < n := lt_of_lt_of_le (by unfold start; positivity) lo
  have size := (start_bounds (h:=earlyPairs l i) (B_pos l)).1.trans (Nat.mul_le_mul_right _ lo)
  have he := (window_sizes l i).1
  have hb := B_pos l
  have hm : 0 < n*B l-hiddenPairs l i := by omega
  have bound := rare n _ hi.le (Nat.sub_le _ _) hn hm
  refine ⟨⟨hv,sym,hn,hm,by unfold radius; positivity,by omega,bound.trans_lt small,?_⟩,bound⟩
  intro s
  rw [Nat.cast_sub (by omega : hiddenPairs l i ≤ n*B l),Nat.cast_mul]
  convert room s using 1
  ring

theorem trial_near {i n : ℕ}
    (b : Buffer hd π rev n (n*B l-hiddenPairs l i) (hiddenPairs l i) (radius i)) :
    b.trial.NearStock (marginal hd π) (tolerance i) := by
  have h := hidden_pos l i
  let : NeZero (2*hiddenPairs l i) := ⟨by omega⟩
  apply b.near
  linarith only [tolerance_bound l i]

#print axioms late_buffer
#print axioms trial_near
end Response.ERLower.Macro
