module

public import ZigzagProfileRemoval
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair.Witness
variable {n b m k x j : ℕ} {G : Graph n} {q : ℕ × ℕ}

theorem batch_bound (G : Graph n) (b m : ℕ) (q : ℕ × ℕ) :
    (batch G b m q).card ≤ (count b G).choose q.1 * (count (b+1) G).choose q.2 := by
  have hs : batch G b m q ⊆ powersetCard q.1 (seen G b) ×ˢ
      powersetCard q.2 (seen G (b+1)) := by
    intro P hp
    obtain ⟨h,hq⟩ := mem_batch.mp hp
    obtain ⟨ht,hu,_⟩ := mem_menu h
    have he : Large.robust G b ⊆ seen G b := filter_subset _ _
    rw [← hq]
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨ht.trans he,rfl⟩,
      mem_powersetCard.mpr ⟨hu,rfl⟩⟩
  have h := card_le_card hs
  rw [card_product,card_powersetCard,card_powersetCard] at h
  exact h

theorem selection_cost (hh : (batch G b m q).Nonempty)
    (hr : Removal n b k q.1 q.2 x j)
    (hc : ((count b G:ℝ)+count (b+1) G) * exp (-0.14*b) ≤ 0.0002*n) :
    log ((batch G b m q).card:ℝ) ≤ 0.0077*x := by
  have hp : 0 < (batch G b m q).card := card_pos.mpr hh
  have h := batch_bound G b m q
  have h1 := Nat.pos_of_mul_pos_left (hp.trans_le h)
  have h2 := Nat.pos_of_mul_pos_right (hp.trans_le h)
  have hlog := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < _) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hlog
  have le_of_pos {i j : ℕ} (h : i.choose j ≠ 0) : j ≤ i :=
    le_of_not_gt fun he => h (Nat.choose_eq_zero_of_lt he)
  have ha := log_choose_at (le_of_pos h1.ne') (exp_pos (-0.14*b))
  have hb := log_choose_at (le_of_pos h2.ne') (exp_pos (-0.14*b))
  rw [log_exp] at ha hb
  have hv : 20*(q.1:ℝ)*b ≤ n := by exact_mod_cast hr.one
  have ht : 10000*(q.2:ℝ)*(b+1:ℝ) ≤ n := by exact_mod_cast hr.two
  linarith only [ha,hb,hlog,hv,ht,hc,hr.bounds.2.2.1,Nat.cast_nonneg (α:=ℝ) q.2,
    Nat.cast_nonneg (α:=ℝ) x]

#print axioms selection_cost
end Response.Zigzag.Replica.Profile
