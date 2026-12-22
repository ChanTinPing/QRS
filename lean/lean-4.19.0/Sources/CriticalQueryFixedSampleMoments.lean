module

public import CriticalQueryFixedSampleMarkedLaw
@[expose] public section

/-!
# Actual one- and two-label moments of the residual fixed-size slice
These are without-replacement moments, useful before the reference bits
are replaced by iid Bernoullis. Both labels are genuine previously unseen
host labels under the same fine history.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

def indicator (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

omit [DecidableEq V] in
theorem sliceMean_smul (U : Finset V) (k : ℕ) (c : ℝ) (f : Finset V → ℝ) :
    sliceMean U k (fun S => c * f S) = c * sliceMean U k f := by
  simp only [sliceMean, ← mul_sum, mul_div_assoc]

theorem one_label_succ (U : Finset V) (k : ℕ) (x : V)
    (hx : x ∈ U) (hk : k ≤ (U.erase x).card) :
    sliceMean U (k+1) (fun S => indicator S x) = ((k : ℝ)+1) / U.card := by
  have hr := sliceMean_restart U x k hx hk (fun _ => (1 : ℝ))
  rw [sliceMean_one _ _ hk, mul_one] at hr
  have he : sliceMean U (k+1) (fun S => if x ∈ S then 1 / (S.card : ℝ) * 1 else 0) =
      sliceMean U (k+1) (fun S => (1/((k : ℝ)+1)) * indicator S x) := by
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro S hS
    by_cases h : x ∈ S <;> simp [indicator,h,(mem_powersetCard.mp hS).2]
  rw [he,sliceMean_smul] at hr
  calc
    _ = ((k : ℝ)+1) * ((1/((k : ℝ)+1)) *
          sliceMean U (k+1) (fun S => indicator S x)) := by
        field_simp
    _ = _ := by rw [hr, mul_one_div]

theorem one_label (U : Finset V) (k : ℕ) (x : V)
    (hx : x ∈ U) (hk : k ≤ U.card) :
    sliceMean U k (fun S => indicator S x) = (k : ℝ) / U.card := by
  cases k with
  | zero => simp only [sliceMean,powersetCard_zero,sum_singleton,indicator,notMem_empty,ite_false,zero_div,Nat.cast_zero]
  | succ k =>
    have h := card_erase_add_one hx
    have h' : k ≤ (U.erase x).card := by omega
    simpa only [Nat.cast_succ] using one_label_succ U k x hx h'

theorem two_labels (U : Finset V) (k : ℕ) (x y : V)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (hk : k+1 ≤ U.card) :
    sliceMean U (k+1) (fun S => indicator S x * indicator S y) =
      (((k : ℝ)+1) / U.card) * ((k : ℝ) / (U.erase x).card) := by
  have hBU : {x} ⊆ U := singleton_subset_iff.mpr hx
  have hU : U \ {x} = U.erase x := by ext z; simp [and_comm]
  have hquota : k ≤ (U.erase x).card := by
    have hh := card_erase_add_one hx
    omega
  have hbatch (f : Finset V → ℝ) :=
    sliceMean_batch U {x} {x} (k+1) hBU (Subset.rfl) (by simp)
      hk (by simpa only [card_singleton,Nat.add_sub_cancel,hU] using hquota) f
  have hInter (S : Finset V) : S ∩ {x} = {x} ↔ x ∈ S := by
    rw [inter_eq_right, singleton_subset_iff]
  have hfac := hbatch (fun _ => 1)
  simp only [hInter,card_singleton,Nat.add_sub_cancel,hU,
    sliceMean_one _ _ hquota,mul_one] at hfac
  change sliceMean U (k+1) (fun S => indicator S x) = _ at hfac
  have hfac' := one_label_succ U k x hx hquota
  rw [hfac'] at hfac
  have hoff := hbatch (fun S => indicator S y)
  simp only [hInter,card_singleton,Nat.add_sub_cancel,hU] at hoff
  have hf (S : Finset V) :
      (if x ∈ S then indicator (S \ {x}) y else 0) = indicator S x * indicator S y := by
    by_cases h : x ∈ S <;> simp [h,indicator,hxy.symm]
  simp only [hf] at hoff
  rw [hoff,← hfac,one_label (U.erase x) k y (mem_erase.mpr ⟨hxy.symm,hy⟩) hquota]

/-- For distinct labels the centered raw second moment of success bits is
nonpositive. This exact policy-dependent law has no independent-bit assumption. -/
theorem two_labels_le_product (U : Finset V) (k : ℕ) (x y : V)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (hk : k+1 ≤ U.card) :
    sliceMean U (k+1) (fun S => indicator S x * indicator S y) ≤
      (((k : ℝ)+1) / U.card)^2 := by
  rw [two_labels U k x y hx hy hxy hk,pow_two]
  have hE := card_erase_add_one hx
  have hn : 0 < (U.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hP : 0 < ((U.erase x).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨y,mem_erase.mpr ⟨hxy.symm,hy⟩⟩
  have hEr : ((U.erase x).card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hE
  have hk' : (k : ℝ) ≤ ((U.erase x).card : ℝ) := by
    exact_mod_cast (show k ≤ (U.erase x).card by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ hP hn]
  nlinarith


omit [DecidableEq V] in
theorem sliceMean_add (U : Finset V) (k : ℕ) (f g : Finset V → ℝ) :
    sliceMean U k (fun S => f S + g S) = sliceMean U k f + sliceMean U k g := by
  simp only [sliceMean, sum_add_distrib, add_div]

omit [DecidableEq V] in
theorem sliceMean_sub (U : Finset V) (k : ℕ) (f g : Finset V → ℝ) :
    sliceMean U k (fun S => f S - g S) = sliceMean U k f - sliceMean U k g := by
  simp only [sliceMean, sum_sub_distrib, sub_div]

omit [DecidableEq V] in
theorem sliceMean_sum {J : Type*} (U : Finset V) (k : ℕ) (t : Finset J)
    (f : J → Finset V → ℝ) :
    sliceMean U k (fun S => ∑ x ∈ t, f x S) = ∑ x ∈ t, sliceMean U k (f x) := by
  unfold sliceMean
  rw [sum_comm, sum_div]

omit [DecidableEq V] in
theorem sliceMean_const (U : Finset V) (k : ℕ) (hk : k ≤ U.card) (c : ℝ) :
    sliceMean U k (fun _ => c) = c := by
  simpa only [mul_one,sliceMean_one U k hk] using
    (sliceMean_smul U k c (fun _ => 1))

omit [DecidableEq V] in
theorem sliceMean_mono (U : Finset V) (k : ℕ) (f g : Finset V → ℝ)
    (h : ∀ S, f S ≤ g S) : sliceMean U k f ≤ sliceMean U k g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun S _ => h S)) (by positivity)

theorem card_inter_eq_sum_indicator (S B : Finset V) :
    ((S ∩ B).card : ℝ) = ∑ x ∈ B, indicator S x := by
  have he : S ∩ B = B.filter (fun x => x ∈ S) := by ext x; simp [and_comm]
  rw [he, card_filter]
  simp only [Nat.cast_sum, indicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem sliceMean_inter (U B : Finset V) (k : ℕ) (hBU : B ⊆ U) (hk : k ≤ U.card) :
    sliceMean U k (fun S => ((S ∩ B).card : ℝ)) =
      (B.card : ℝ) * ((k : ℝ) / U.card) := by
  simp only [card_inter_eq_sum_indicator,sliceMean_sum]
  rw [sum_congr rfl (fun x hx => one_label U k x (hBU hx) hk), sum_const,nsmul_eq_mul]

theorem conditional_mark_collision_bound (U B : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hk : k ≤ U.card) :
    sliceMean U k (fun S => if (S ∩ B).Nonempty then 1 else 0) ≤
      (B.card : ℝ) * ((k : ℝ) / U.card) := by
  rw [← sliceMean_inter U B k hBU hk]
  apply sliceMean_mono
  intro S
  by_cases h : (S ∩ B).Nonempty
  · simp only [ite_eq_left h]
    exact_mod_cast one_le_card.mpr h
  · simp [h]

private theorem centered_product (U : Finset V) (k : ℕ) (x y : V)
    (hx : x ∈ U) (hy : y ∈ U) (hk : k ≤ U.card) :
    let q := (k : ℝ) / U.card
    sliceMean U k (fun S => (indicator S x - q)*(indicator S y - q)) =
      sliceMean U k (fun S => indicator S x * indicator S y) - q^2 := by
  let q := (k : ℝ) / U.card
  change sliceMean U k (fun S => (indicator S x - q)*(indicator S y - q)) =
    sliceMean U k (fun S => indicator S x * indicator S y) - q^2
  have hf (S : Finset V) : (indicator S x - q)*(indicator S y - q) =
      indicator S x * indicator S y - q*indicator S x - q*indicator S y + q^2 := by ring
  simp only [hf,sliceMean_add,sliceMean_sub,sliceMean_smul,sliceMean_const U k hk,
    one_label U k x hx hk,one_label U k y hy hk]
  dsimp only [q]
  ring

/-- Actual count variance, bounded by the independent comparison variance.
This is a load-bearing input of the fixed-size-to-iid comparison. -/
theorem hypergeom_var_le (U B : Finset V) (k : ℕ) (hBU : B ⊆ U) (hk : k+1 ≤ U.card) :
    let q := ((k : ℝ)+1) / U.card
    sliceMean U (k+1) (fun S => (((S ∩ B).card : ℝ) - B.card*q)^2) ≤
      B.card*q*(1-q) := by
  classical
  let q := ((k : ℝ)+1) / U.card
  change sliceMean U (k+1) (fun S => (((S ∩ B).card : ℝ) - B.card*q)^2) ≤ B.card*q*(1-q)
  have hs (S : Finset V) : ((S ∩ B).card : ℝ) - B.card*q =
      ∑ x ∈ B, (indicator S x - q) := by
    rw [card_inter_eq_sum_indicator,sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [hs,pow_two,sum_mul,mul_sum,sliceMean_sum]
  have hoff (x y : V) (hx : x ∈ B) (hy : y ∈ B) :
      sliceMean U (k+1) (fun S => (indicator S x - q) * (indicator S y - q)) ≤
        (if x = y then q*(1-q) else 0) := by
    have hc := centered_product U (k+1) x y (hBU hx) (hBU hy) hk
    simp only [Nat.cast_add,Nat.cast_one] at hc
    rw [hc]
    change sliceMean U (k+1) (fun S => indicator S x * indicator S y) - q^2 ≤ _
    by_cases he : x = y
    · subst y
      have hid (S : Finset V) : indicator S x * indicator S x = indicator S x := by
        by_cases h : x ∈ S <;> simp [indicator,h]
      simp only [hid,one_label_succ U k x (hBU hx) (by
        have := card_erase_add_one (hBU hx); omega)]
      change q - q^2 ≤ q*(1-q)
      nlinarith
    · rw [ite_eq_right he]
      linarith [two_labels_le_product U k x y (hBU hx) (hBU hy) he hk]
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, if x = y then q*(1-q) else 0 :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => by
        simpa only [eq_comm] using hoff y x hy hx
    _ = _ := by
      simp only [sum_ite_eq]
      rw [sum_congr rfl (fun x hx => ite_eq_left hx),sum_const,nsmul_eq_mul]
      ring

#print axioms hypergeom_var_le
#print axioms conditional_mark_collision_bound

#print axioms one_label
#print axioms two_labels
#print axioms two_labels_le_product
end
end JSP960.CriticalQuery.FixedSample

