module

public import ERPoolData
@[expose] public section

/-! Exact iid macro sums. A centred single-macro observable costs
at most its standard deviation times the square root of the number
of macros, also when the public draw is displayed separately. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Real Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {X : Type} [Fintype X] (q₀ : Probe.Law X) (f : X → ℝ)

theorem macro_sum (n : ℕ) :
    avg (tensor (fun _ : Fin n => q₀)) (fun x => ∑ j, f (x j)) = n * avg q₀ f := by
  rw [avg_finset_sum']
  have mean (j : Fin n) : avg (tensor (fun _ : Fin n => q₀)) (fun x => f (x j)) = avg q₀ f := by
    rw [tensor_refresh _ j]
    simp only [Function.update_self,avg_const]
  simp only [mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem macro_sq (zero : avg q₀ f = 0) (n : ℕ) :
    avg (tensor (fun _ : Fin n => q₀)) (fun x => (∑ j, f (x j))^2) =
      n * avg q₀ (fun x => (f x)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tensor_cons]
    have eq (a : X) (x : Fin n → X) :
        (∑ j, f ((@Fin.cons n (fun _ => X) a x) j))^2 =
          (f a)^2 + (2*f a)*(∑ j, f (x j)) + (∑ j, f (x j))^2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    simp only [eq,Probe.add,Probe.scale,avg_const,macro_sum,zero,mul_zero,add_zero,ih,
      Nat.cast_succ]
    ring

theorem macro_abs (zero : avg q₀ f = 0) (n : ℕ) :
    avg (tensor (fun _ : Fin n => q₀)) (fun x => |∑ j, f (x j)|) ≤
      √(n:ℝ) * √(avg q₀ (fun x => (f x)^2)) := by
  have b := finite_jensen (tensor (fun _ : Fin n => q₀)) (fun x => |∑ j, f (x j)|)
  simp only [sq_abs,macro_sq q₀ f zero] at b
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le b

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A] {R : Type} [Fintype R]
    (hd : 0 < d) (κ : Z l → Probe.Law (Tape l A k)) (req : Probe.Law R)

def joint := disintegration (tag hd l) κ

def withDraws (i : ℕ) (f : (I d l i → Z l) → (I d l i → Tape l A k) × R → ℝ) :=
  avg (tensor (q hd l i)) (fun z => avg (draws κ req z) (f z))

theorem draws_joint (f : (I d l i → Z l × Tape l A k) → ℝ) :
    withDraws hd κ req i (fun z p => f (fun j => (z j,p.1 j))) =
      avg (tensor (fun _ : I d l i => joint hd κ)) f := by
  unfold withDraws
  simp only [draws_avg,avg_const]
  exact (conditional_tensor (q hd l i) (fun _ => κ) f).symm

theorem draws_sum (f : Z l × Tape l A k → ℝ) (i : ℕ) :
    withDraws hd κ req i (fun z p => ∑ j, f (z j,p.1 j)) =
      (N d l i:ℝ) * avg (joint hd κ) f :=
  (draws_joint hd κ req (i:=i) (fun x => ∑ j, f (x j))).trans (macro_sum _ f _)

theorem draws_abs (f : Z l × Tape l A k → ℝ) (zero : avg (joint hd κ) f = 0) (i : ℕ) :
    withDraws hd κ req i (fun z p => |∑ j, f (z j,p.1 j)|) ≤
      √(N d l i:ℝ) * √(avg (joint hd κ) (fun x => (f x)^2)) :=
  (draws_joint hd κ req (i:=i) (fun x => |∑ j, f (x j)|)).le.trans (macro_abs _ f zero _)

#print axioms draws_abs
end Response.ERLower.Macro
