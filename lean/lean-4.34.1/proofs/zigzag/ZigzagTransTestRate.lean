module

public import ZigzagTransTest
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

variable {c j x f L : ℕ} {Z : Finset (Label n (c+1))} {Q : Finset (Block n)}
  {W : Block n} {η : ℝ}


open Filter
variable {u a y t : ℕ → ℕ} {d : ℝ}

theorem limit_rate (h : Peak y a d) :
    OrderAt y (fun i => (crossLimit (y i):ℝ)) 0.445 := by
  have z := (OrderAt.base h.large).power 0.445
  rw [mul_one] at z
  exact z.round_down (by norm_num) h.large

theorem error_rate (h : Peak y a d) (hd : 2 < d) :
    Tendsto (fun i => (crossLimit (y i):ℝ)^2/(y i) + chargeError (y i) (a i)) atTop (𝓝 0) := by
  have X := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have qr := bulk_rate h
  have q := (((c.mul (h.small.nat 3)).div X).add qr h.large).mul
    ((c.mul (h.small.nat 2)).add qr h.large)
  have z := (((limit_rate h).nat 2).div X).add (qr.add q h.large) h.large
  apply z.zero h.large
  simp only [max_def]
  split_ifs <;> norm_num <;> linarith

theorem short_test {η : ℝ} (h : Peak y a d) (hd : 2 < d)
    (hk : OrderAt y (fun i => (t i:ℝ)) 1)
    (hy : ∀ᶠ i in atTop, y i ≤ u i)
    (hu : OrderAt y (fun i => (u i:ℝ)) 1) (ep : 0 < η) :
    ∀ᶠ i in atTop, ShortTest (u i) (y i) (a i) (t i) η := by
  have X := OrderAt.base h.large
  have c := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have lim := limit_rate h
  have eq := lim.smaller (hu.power 0.45) h.large (by norm_num)
  have room := (c.mul lim).smaller X h.large (by norm_num)
  have cost := (hu.power 0.35).add (hu.power 0.4) h.large
  have tail := crossResidue_lowPlacement_large_window h hk lim cost (by linarith) (by norm_num)
    (by linarith) (by norm_num [max_def])
  have ez : Tendsto (fun i => exp (-(crossLimit (y i):ℝ)/(2*(a i:ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_one_mul,neg_div] using tendsto_exp_atBot.comp
      ((tendsto_order_positive (lim.div (c.mul h.small)) h.large
        (by norm_num)).const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  filter_upwards [peak_geometry h,hy,eq,room,high_bulk h,(error_rate h hd).eventually
    (gt_mem_nhds ep),tail,ez.eventually (gt_mem_nhds ep)] with i geo hv he hr hb he' ht tiny
  refine ⟨by have := geo.2.1; omega,geo.2.2.1,hv,by exact_mod_cast hr.le,he.le,hb,he'.le,?_⟩
  intro V W P Q f L p q hl Ω large sparse
  have r := ht _ V P Q L q.size hl q.sub p.cap q.cap p.dis q.dis Ω large sparse
  rw [div_le_iff₀ (by positivity)] at r
  refine le_trans ?_ (r.trans (mul_le_mul_of_nonneg_right tiny.le (by positivity)))
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine sum_le_sum fun σ _ => le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr ?_)
  have := localTilt_nonneg (y i) (t i) (a i)
  positivity
#print axioms short_test

end Response.Zigzag.Replica.FibreRepair.Transition
end
