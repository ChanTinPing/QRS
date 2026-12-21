module

public import ERPortCost
@[expose] public section

/-! Compare the empirical transfer matrix to any finite sequence of
test vectors. Each discrepancy is a sum of single-star quantities.
Zero denominators on unused states are immaterial. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Response.ER Response.ER.Profile
open scoped Classical

variable {m : ℕ} {A T : Type} (src : T → A) (rev : A → A)
    (link : T → T → Prop) (label : Slots m → T) (sib : Slots m → Finset (Slots m))
    (v : ℕ → T → ℝ)

def chargeAt (s : T) (n : ℕ) (y : Slots m) : ℝ :=
  (if src (label y) = rev (src s) ∧ link s (label y) then
    ∑ u ∈ sib y, v n (label u) else 0) -
  (if src (label y) = src s then v (n+1) s else 0)

def discrepancy [Fintype T] (n : ℕ) : ℝ :=
  ∑ s, |∑ y, chargeAt src rev link label sib v s n y|

def followsLink (x y : Slots m) := link (label x) (label y)

theorem discrepancy_nn [Fintype T] (n : ℕ) :
    0 ≤ discrepancy src rev link label sib v n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem row_difference [Fintype T] (n : ℕ) (x : Slots m) :
    (∑ y ∈ pool (src ∘ label) (rev (src (label x))),
      value sib (followsLink link label) (v n ∘ label) x y) ≤
      ((pool (src ∘ label) (src (label x))).card:ℝ) * v (n+1) (label x) +
        discrepancy src rev link label sib v n := by
  have one : (∑ y, chargeAt src rev link label sib v (label x) n y) ≤
      discrepancy src rev link label sib v n :=
    (le_abs_self _).trans (single_le_sum
      (f:=fun s => |∑ y, chargeAt src rev link label sib v s n y|)
      (fun _ _ => abs_nonneg _) (mem_univ _))
  have eq : (∑ y, chargeAt src rev link label sib v (label x) n y) =
      (∑ y ∈ pool (src ∘ label) (rev (src (label x))),
        value sib (followsLink link label) (v n ∘ label) x y) -
      ((pool (src ∘ label) (src (label x))).card:ℝ) * v (n+1) (label x) := by
    unfold chargeAt
    rw [sum_sub_distrib]
    congr 1
    · rw [pool,sum_filter]
      exact sum_congr rfl fun y _ => by
        by_cases h : src (label y) = rev (src (label x)) <;>
          simp [value,followsLink,h]
    · rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
  rw [eq] at one
  exact sub_le_iff_le_add'.mp one

theorem row_control [Fintype T] (n : ℕ)
    (f d : Slots m → ℝ) (up : ∀ x, f x ≤ v n (label x) + d x) (x : Slots m) :
    step (src ∘ label) rev sib (followsLink link label) 0 f x ≤
      v (n+1) (label x) + step (src ∘ label) rev sib (followsLink link label)
        (discrepancy src rev link label sib v n) d x := by
  rw [step,step,zero_add,add_div_eq_mul_add_div _ _ (pool_pos (src ∘ label) x).ne']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let rel := followsLink link label
  let S := pool (src ∘ label) (rev (src (label x)))
  have split : (∑ y ∈ S, value sib rel f x y) ≤
      ∑ y ∈ S, (value sib rel (v n ∘ label) x y + value sib rel d x y) := by
    apply sum_le_sum
    intro y _
    rw [← value_add]
    unfold value
    split
    · exact sum_le_sum fun u _ => up u
    exact le_rfl
  rw [sum_add_distrib] at split
  refine split.trans ((add_le_add (row_difference src rev link label sib v n x) le_rfl).trans_eq ?_)
  dsimp only [rel,S,Function.comp_apply]
  ring

variable [Fintype A] [Fintype T] {D : ℕ}

def totalError (D : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (Fintype.card A:ℝ) * discrepancy src rev link label sib v n + D * totalError D n

theorem matrix_bound (hr : Function.Involutive rev) (cap : capacity sib D)
    (start : ∀ s, v 0 s = 1) (r : ℕ) :
    (∑ x, power (src ∘ label) rev sib (followsLink link label) 0 r x) ≤
      (∑ x, v r (label x)) + totalError src rev link label sib v D r := by
  let p := power (src ∘ label) rev sib (followsLink link label) 0
  have bound (n : ℕ) : ∃ f : Slots m → ℝ, (∀ x, 0 ≤ f x) ∧
      (∀ x, p n x ≤ v n (label x) + f x) ∧
      (∑ x, f x) ≤ totalError src rev link label sib v D n := by
    induction n with
    | zero => exact ⟨fun _ => 0,fun _ => le_rfl,by simp [p,power,start],by simp [totalError]⟩
    | succ n ih =>
      obtain ⟨f,nn,up,cost⟩ := ih
      let g := step (src ∘ label) rev sib (followsLink link label)
        (discrepancy src rev link label sib v n) f
      have n0 := discrepancy_nn src rev link label sib v n
      refine ⟨g,fun x => div_nonneg (add_nonneg n0
        (sum_nonneg fun y _ => value_nonneg _ _ nn x y)) (Nat.cast_nonneg _),
        row_control src rev link label sib v n (p n) f up,?_⟩
      exact (step_sum _ _ _ _ hr cap n0 nn).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)))
  obtain ⟨f,_,up,hf⟩ := bound r
  exact (sum_le_sum (s:=univ) (fun x _ => up x)).trans
    ((sum_add_distrib).le.trans (add_le_add le_rfl hf))

#print axioms matrix_bound
end Response.ERLower.PortPool
