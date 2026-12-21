module

public import Response.SAT.Cross
public import Response.SAT.Node
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open Disk Observation

theorem scalar {s : ℝ} (h : |s| ≤ 1) : |logCost (1-s) + s| ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hn := sub_nonneg.mpr hu
  rw [abs_le]
  unfold logCost
  constructor
  · linarith [self_sub_one_le_mul_log hn]
  rcases hn.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_add]; exact hu
  nlinarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos he) hn,
    mul_nonneg hn (show 0 ≤ 1+s by linarith)]

theorem limit_core {a b c d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |core a b c d| ≤ 2 := by
  have h := inner (fun i : Bool => if i then a else c) (fun i : Bool => if i then b else d)
    true false
  simp only [ang,dot,ite_true,Bool.false_eq_true,ite_false] at h
  have hh : |skew a b*skew c d + 2*(prod a b*prod c d)| ≤ 1 := by
    linarith [size_le ha hb,size_le hc hd]
  rw [rewrite_core ha.1 hb.1 hc.1 hd.1]
  dsimp only
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (scalar hh)).trans
  unfold base
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (add_nonneg ha.1 hb.1)
    (add_nonneg hc.1 hd.1)) zero_le_two)]
  linarith [mul_le_mul (add_le_add ha.2 hb.2) (add_le_add hc.2 hd.2)
    (add_nonneg hc.1 hd.1) (by norm_num : (0:ℝ) ≤ 1+1)]

abbrev State := Input × Input
def good (x : State) := 0 < x.1.1.val ∧ 0 < x.2.1.val
def prior (x y : State) := total x.1.1.val x.2.1.val y.1.1.val y.2.1.val
def post (x y : State) := total x.1.2.val x.2.2.val y.1.2.val y.2.2.val
def field (x y : State) := core x.1.2.val x.2.2.val y.1.2.val y.2.2.val / prior x y

theorem lower_prior (x y : State) : x.1.1.val*y.2.1.val ≤ prior x y := by
  unfold prior total
  have h := mul_nonneg x.2.1.property.1 y.1.1.property.1
  linarith only [mul_le_of_le_one_right (mul_nonneg x.1.1.property.1 h)
    y.2.1.property.2,mul_le_of_le_one_left h x.1.1.property.2]

theorem field_bound {x y : State} (hx : good x) (hy : good y) :
    |field x y| ≤ 2*x.1.1.val⁻¹*y.2.1.val⁻¹ := by
  have hp := mul_pos hx.1 hy.2
  have h := lower_prior x y
  rw [field,abs_div,abs_of_pos (hp.trans_le h)]
  apply (div_le_div₀ zero_le_two (limit_core x.1.2.property x.2.2.property y.1.2.property y.2.2.property)
    hp h).trans
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem field_sym (x y : State) : field x y = field y x := by
  have h (a b c d : ℝ) : total a b c d = total c d a b := by unfold total; ring
  unfold field prior core base
  simp only [h y.1.2.val y.2.2.val,h y.1.1.val y.2.1.val]
  ring

theorem field_meas : Measurable (fun p : State × State => field p.1 p.2) := by
  unfold field prior core base total logCost
  fun_prop

theorem tests (β : Type) [Fintype β] (x : β → State) (hx : ∀ i, good (x i)) :
    Positive (fun i j => field (x i) (x j)) :=
  kernel (fun i => (x i).1.2.val) (fun i => (x i).2.2.val)
    (fun i => (x i).1.1.val) (fun i => (x i).2.1.val)
    (fun i => (x i).1.2.property) (fun i => (x i).2.2.property)
    (fun i => ⟨(hx i).1,(x i).1.1.property.2⟩) (fun i => ⟨(hx i).2,(x i).2.1.property.2⟩)
end Response.SAT.Reflection
