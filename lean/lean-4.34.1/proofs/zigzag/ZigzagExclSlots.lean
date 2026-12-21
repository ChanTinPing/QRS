module

public import ZigzagExclDebit
@[expose] public section

/-! Sparse menus use a single placement cost. The entire support of all
marked pairs belongs to the observed top classes, so the per-point
exponential overhead can be made arbitrarily small. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Slots
open Residue
variable {n b j k : ℕ} {S V : Block n} {Y : Finset (Label n b)} {r : ℝ}
  {P : Finset (Block n)}

theorem menu_support (h : S ∈ supports (Zigzag.holes Y) V) : S ⊆ used Y := by
  intro x hx
  have hh : x ∈ points (marked (Zigzag.holes Y) S) := (mem_filter.mp h).2.symm ▸ hx
  rcases mem_union.mp hh with h'|h'
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h'
    obtain ⟨t,ht,het⟩ := mem_biUnion.mp (mem_inter.mp he).2
    exact mem_biUnion.mpr ⟨t,ht,(mem_product.mp (mem_filter.mp het).1).1⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp h'
  obtain ⟨t,ht,het⟩ := mem_biUnion.mp (mem_inter.mp he).2
  exact mem_biUnion.mpr ⟨t,ht,(mem_product.mp (mem_filter.mp het).1).2⟩

theorem menu_size (Y : Finset (Label n b)) : (used Y).card ≤ Y.card*b := by
  rw [← smul_eq_mul,← sum_const]
  exact card_biUnion_le.trans (sum_le_sum fun t _ => (mem_powersetCard.mp t.property).2.le)

theorem menu_den (hp : P ∈ parts V b k) (hx : 0 < V.card) (hr : r ≤ 1/2)
    (hy : Y.card*(b:ℝ) ≤ V.card*r)
    (S : P → Block n) (hs : ∀ i, S i ∈ supports (Zigzag.holes Y) V)
    (σ : Equiv.Perm V) (hf : fits S Subtype.val σ) :
    ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
      V.card.factorial * ∏ i, (exp r/V.card)^(S i).card := by
  have he : univ.biUnion S ⊆ used Y := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact menu_support (hs i) h
  let z := (univ.biUnion S).card
  have hz : (z:ℝ) ≤ V.card*r :=
    le_trans (by exact_mod_cast (card_le_card he).trans (menu_size Y) : (z:ℝ) ≤ Y.card*(b:ℝ)) hy
  have hh : 2*z ≤ V.card := by exact_mod_cast (show 2*(z:ℝ) ≤ V.card by nlinarith)
  rw [prod_pow_eq_pow_sum, ← card_biUnion (admissible hp σ hf)]
  have hfac : ((V.card-z).factorial:ℝ) * V.card.descFactorial z = V.card.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show z ≤ V.card by omega)
  rw [← hfac,mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_factor hx hh hz) (by positivity))
  rw [← mul_pow,exp_neg]
  field_simp
  simp

theorem menu_long (hn : 0 < n) (hx : 0 < V.card) (hr : (n:ℝ) ≤ V.card*exp r)
    (Y : Finset (Label n b)) (hj : j < b) :
    ∑ S ∈ supports (Zigzag.holes Y) V with 3 ≤ S.card, fee Y V r false j S ≤
      Cover.tail Y (2*r) (2*r) (b-1) := by
  have hu (S : Block n) : debit V Y r false S ≤
      exp (Cover.rate Y (2*r) (2*r) S * S.card) / n^S.card := by
    rw [mul_comm _ (S.card:ℝ),exp_natCast_mul,← div_pow]
    simp only [Cover.rate,ite_self,debit,price,Bool.false_eq_true,ite_false]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity),two_mul,exp_add]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hr (exp_pos r).le
  let L := (supports (Zigzag.holes Y) V).filter fun S => 3 ≤ S.card
  have hh : L ⊆ (univ : Finset (Block n)).filter (fun S => 3 ≤ S.card) :=
    fun S hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh
    (fun S _ _ => mul_nonneg (by positivity) (by unfold Cover.costOf;split; positivity;exact le_rfl)))
  apply sum_le_sum
  intro S hs
  have hm := (mem_filter.mp (mem_filter.mp hs).1).2
  have he : S ≠ ∅ := by
    have := (mem_filter.mp hs).2
    intro h; rw [h,card_empty] at this;omega
  rw [Cover.costOf,ite_eq_left hm,fee]
  refine le_trans (mul_le_mul_of_nonneg_left (hu S)
    (mul_nonneg (activity_nn (by norm_num) _) (by positivity))) ?_
  rw [activity,ite_eq_right he]
  have hw : (j.descFactorial S.card:ℝ) ≤ (b-1).descFactorial S.card :=
    Nat.cast_le.mpr (by rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose];exact Nat.mul_le_mul_left _ (Nat.choose_mono _ (by omega)))
  have hc := mul_le_mul (sub_le_self (2^(marked (Zigzag.holes Y) S).card:ℝ) zero_le_one)
    hw (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
  exact le_of_eq (by ring)

theorem menu_weight (hn : 0 < n) (hx : 0 < V.card) (hr : (n:ℝ) ≤ V.card * exp r)
    (Y : Finset (Label n b)) (hj : j < b) :
    factor (supports (Zigzag.holes Y) V) j (activity (Zigzag.holes Y) 2)
      (fun S => (exp r/V.card)^S.card) ≤
      1 + pairFee Y V r false j + Cover.tail Y (2*r) (2*r) (b-1) := by
  let R := supports (Zigzag.holes Y) V
  let f := fee Y V r false j
  change ∑ S ∈ R, f S ≤ _
  rw [← sum_filter_add_sum_filter_not R (fun S => 3 ≤ S.card),add_comm]
  refine add_le_add ?_ (menu_long hn hx hr Y hj)
  rw [← sum_filter_add_sum_filter_not _ (fun S => S = ∅)]
  refine add_le_add ?_ (le_trans ?_ (fee_twins Y V r false j))
  · have hh : ((R.filter fun S => ¬3 ≤ S.card).filter fun S => S = ∅) ⊆ {∅} :=
      fun S hs => mem_singleton.mpr (mem_filter.mp hs).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg hh (fun S _ _ => fee_nn _ _ _ _ _ _)) ?_
    simp [f,fee,activity,debit,price]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => fee_nn _ _ _ _ _ _)
  intro S hs
  obtain ⟨hu,he⟩ := mem_filter.mp hs
  obtain ⟨hs,hc⟩ := mem_filter.mp hu
  have := short hs he
  exact mem_filter.mpr ⟨hs,by omega⟩


/-- A uniform placement bound. No partition expectation is assumed. -/
theorem menu_average (hp : P ∈ parts V b k) (hn : 0 < n) (hx : 949*n ≤ 1000*V.card)
    (hr : r ≤ 0.001) (hy : Y.card*(b:ℝ) ≤ V.card*r)
    (hv : (n:ℝ) ≤ V.card * exp r) {w z : ℝ}
    (hw : Y.card ≤ w) (hcost : rough n b w + Cover.tail Y (2*r) (2*r) (b-1) ≤ z) :
    ∑ σ : Equiv.Perm V, Residue.price Y (rename σ.symm P) ≤
      V.card.factorial * exp (k*z) := by
  have hx' : 0 < V.card := by omega
  let H := Zigzag.holes Y
  let U := supports H V
  let q (S : Block n) := (exp r/V.card)^S.card
  have hq (S : Block n) : 0 ≤ q S := by unfold q; positivity
  have ha := average U (fun i : P => i.val) (fun _ => activity H 2)
    (fun _ : Unit => (1:ℝ)) (fun _ => q) (V := V)
    (fun _ hS => mem_powerset.mp (mem_filter.mp hS).1)
    (fun _ => activity_nn (by norm_num)) (fun _ => zero_le_one) (fun _ => hq)
    (fun S hs σ hf => by
      simpa using menu_den hp hx' (by linarith : r ≤ 1/2) hy S hs σ hf)
  simp only [Fintype.sum_unique, one_mul] at ha
  refine le_trans (sum_le_sum fun σ _ => multi H σ hp (by norm_num : (1:ℝ) ≤ 2)) ?_
  simp only [bound,one_mul]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [exp_natCast_mul,← (mem_filter.mp hp).2.1,← Fintype.card_coe,← card_univ,← prod_const]
  apply Finset.prod_le_prod₀
  · intro i _
    exact sum_nonneg fun S _ => mul_nonneg (mul_nonneg (activity_nn (by norm_num) _) (by positivity)) (hq S)
  intro i _
  have hi := (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 i.property)).2).2
  refine le_trans (menu_weight hn hx' hv Y hi) ?_
  linarith only [rough_bound hn hx hr hw false hi, hcost, add_one_le_exp z]
#print axioms menu_average

end Response.Zigzag.Replica.Slots
end
