module

public import Response.Observation.Pin
@[expose] public section
open Finset Response.ER
noncomputable section
namespace Response.Observation
open ER.Pins
open ER.Probe (avg iid)
variable {W I : Type} [Fintype W] [Fintype I]
variable (μ : Probe.Law I) (p : Probe.Law W) (x : I → Query W)

def draws : ℕ → (List I → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => draws n (fun xs => avg μ (fun i => F (i :: xs)))

def bundle (xs : List I) : Query W where
  bit := fun w => (xs.map (fun i => (x i).bit w)).prod
  nn w := List.prod_nonneg (fun a ha => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (x i).nn _)
  le w := by
    induction xs with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_of_le_one_right ((x i).nn w) ih).trans ((x i).le w)

def defect (xs : List I) :=
  |prob p (bundle x xs) - (xs.map (fun i => prob p (x i))).prod|

def loss (n : ℕ) := draws μ n (defect p x)

omit [Fintype I] in
theorem factor (xs : List I) (i : I) :
    defect p x (i::xs) ≤ |cov p (x i) (bundle x xs)| + defect p x xs := by
  let z := (xs.map (fun i => prob p (x i))).prod
  have he : defect p x (i::xs) =
      |cov p (x i) (bundle x xs) + prob p (x i)*(prob p (bundle x xs)-z)| := by
    unfold cov
    have ht : prob p (bundle x (i::xs)) = avg p
        (fun w => (x i).bit w * (bundle x xs).bit w) := by simp [prob,bundle]
    rw [defect,ht,List.map_cons,List.prod_cons]
    unfold z
    congr 1
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [abs_mul,abs_of_nonneg (mem p (x i)).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (mem p (x i)).2

theorem draws_le_add (n : ℕ) (F G : List I → ℝ) (b : ℝ)
    (h : ∀ xs, F xs ≤ b + G xs) :
    draws μ n F ≤ b + draws μ n G := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih =>
    rw [draws,draws]
    apply ih
    intro xs
    simpa only [Probe.add,Probe.avg_const] using Probe.mono μ (h := fun i => h (i::xs))

theorem joint_loss (n : ℕ) (ε : ℝ) (he : 0 ≤ ε) :
    4*ε^3 * loss μ p x n ≤ (n:ℝ) * (cost μ x p + 3*ε^4) := by
  have h (g : Query W) :
      4*ε^3 * avg μ (fun i => |cov p (x i) g|) ≤ cost μ x p + 3*ε^4 := by
    let z := avg μ (fun i => |cov p (x i) g|)
    have h1 : z^4 ≤ cost μ x p := decorrelate μ p x g
    have hz : 0 ≤ z := Probe.nonneg _ fun _ => abs_nonneg _
    change 4*ε^3*z ≤ _
    have ht : 0 ≤ (z-ε)^2*(z^2 + 2*z*ε + 3*ε^2) := by positivity
    linarith
  have hlin (r : ℝ) (m : ℕ) (F : List I → ℝ) :
      draws μ m (fun xs => r * F xs) = r * draws μ m F := by
    induction m generalizing F with
    | zero => rfl
    | succ m ih =>
      simp only [draws,Probe.scale]
      exact ih _
  unfold loss
  rw [← hlin]
  induction n with
  | zero => simp [draws,defect,bundle,prob]
  | succ n ih =>
    rw [draws,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply draws_le_add
    intro xs
    have hf := Probe.mono μ (factor p x xs)
    rw [Probe.add,Probe.avg_const] at hf
    rw [Probe.scale]
    apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*ε^3)).trans
    rw [mul_add]
    exact add_le_add (h _) le_rfl
end Response.Observation

open Finset Response.ER
noncomputable section
namespace Response.Observation
open ER.Pins
open ER.Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]
variable (μ : Probe.Law I) (x : I → Query W)

def lengths (n : ℕ) : ℕ → Probe.Law W → ℝ
  | 0, _ => 0
  | T+1, p => loss μ p x n + draw μ x (lengths n T) p

theorem draw_linear (p : Probe.Law W) (a b : ℝ) (F : Probe.Law W → ℝ) :
    a * draw μ x F p + b = draw μ x (fun q => a * F q + b) p := by
  simp only [draw,observe,opposite]
  rw [← Probe.scale]
  conv_lhs => rhs; rw [← Probe.avg_const μ b]
  rw [← Probe.add]
  congr 1
  funext
  ring

theorem total_loss (n T : ℕ) (p : Probe.Law W) (ε : ℝ) (he : 0 ≤ ε) :
    4*ε^3 * lengths μ x n T p ≤ (n:ℝ) * (bill μ x T p + 3*T*ε^4) := by
  induction T generalizing p with
  | zero => simp [lengths,bill]
  | succ T ih =>
    have h := next_mono μ x ih p
    have heq (q : Probe.Law W) :
        (n:ℝ) * (bill μ x T q + 3*T*ε^4) = n * bill μ x T q + n*(3*T*ε^4) :=
      mul_add _ _ _
    simp only [heq] at h
    rw [← draw_linear μ x p (n:ℝ) _ (bill μ x T)] at h
    have hh := draw_linear μ x p (4*ε^3) 0 (lengths μ x n T)
    simp only [add_zero] at hh
    rw [← hh] at h
    rw [lengths,bill,Nat.cast_succ]
    linarith [joint_loss μ p x n ε he]

theorem tuple_pins (n T : ℕ) (p : Probe.Law W) (ε : ℝ) (he : 0 ≤ ε) :
    4*ε^3 * lengths μ x n T p ≤ (n:ℝ) * (1 + 3*T*ε^4) := by
  apply (total_loss μ x n T p ε he).trans
  have hb : 0 ≤ energy μ x p := Probe.nonneg _ fun _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_left (add_le_add (by linarith [budget μ x T p]) le_rfl)
    (Nat.cast_nonneg _)
end Response.Observation
#print axioms Response.Observation.tuple_pins

