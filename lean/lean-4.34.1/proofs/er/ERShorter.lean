module

public import ERBandWindow
@[expose] public section

/-! The repair comparison drops one block of requests before
reattaching the labelled suffix. Its guard is checked separately
from the inventory guard on the whole list. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

theorem exposure_mono (A : Type) [Fintype A] (l n : ℕ) {u m : ℕ}
    (hu : 0 < u) (le : u ≤ m) (r : ℝ) :
    exposure A l n u r ≤ exposure A l n m r := by
  unfold exposure SATGraph.risk
  have pos : 0 < (u:ℝ) := by exact_mod_cast hu
  have hm := hu.trans_le le
  have e : -(2*r^2) / ((u:ℝ)*2^2) ≤ -(2*r^2) / ((m:ℝ)*2^2) := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by norm_num))
  gcongr

variable {d : ℝ} {k l n h m : ℕ} {A : Type} [Fintype A]
    {hd : 0 < d} {π : Stars l A k} {rev : A → A} {r : ℝ}

theorem Buffer.shorter (b : Buffer hd π rev n m h r) (more : B l < m) :
    Buffer hd π rev n (m-B l) (h+B l) r := by
  have hm := Nat.sub_pos_of_lt more
  have hs := b.size
  refine ⟨b.invol,b.sym,b.blocks,hm,b.radius,by omega,
    (exposure_mono A l n hm (Nat.sub_le _ _) r).trans_lt b.safe,?_⟩
  intro s
  refine (b.room s).trans (mul_le_mul_of_nonneg_right ?_ ((marginal hd π).nonneg s))
  gcongr
  exact Nat.sub_le _ _

theorem suffix_size {i : ℕ} (lo : start (B l) (earlyPairs l i) ≤ n) :
    B l < n*B l-hiddenPairs l i := by
  have size := (start_bounds (h:=earlyPairs l i) (B_pos l)).1.trans (Nat.mul_le_mul_right _ lo)
  have he := (window_sizes l i).1
  have hb := B_pos l
  omega

end Response.ERLower.Macro
