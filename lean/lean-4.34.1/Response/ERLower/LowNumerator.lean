module

public import Response.ERLower.LowMoments
@[expose] public section

/-! Deterministic quadratic charges for the low-information numerator.
The two-arm cross terms are summed in L¹ before squaring, so the
dominant one-colour term keeps its diagonal norm. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

def normChange (p q : Letter k) := ∑ a,(p.p a-q.p a)^2

def secondRow (ps : List (Letter k)) (a : Fin k) :=
  ∑ b ∈ univ.erase a,Both ps a b

theorem nonneg_secondRow (ps : List (Letter k)) (a : Fin k) : 0 ≤ secondRow ps a :=
  sum_nonneg (fun b _ => both_nn ps a b)

theorem diagonal_exclude_swap (f : Fin k → Fin k → ℝ) :
    (∑ b,∑ a ∈ univ.erase b,f a b) = ∑ a,∑ b ∈ univ.erase a,f a b := by
  classical
  have e₁ (b : Fin k) : (∑ a ∈ univ.erase b,f a b) = ∑ a,if a=b then 0 else f a b := by
    have e (a : Fin k) : (if a=b then 0 else f a b) = if a≠b then f a b else 0 := by
      by_cases h : a=b <;> simp [h]
    simp_rw [e]
    rw [← sum_filter]
    congr 1
    ext a
    simp
  have e₂ (a : Fin k) : (∑ b ∈ univ.erase a,f a b) = ∑ b,if a=b then 0 else f a b := by
    have e (b : Fin k) : (if a=b then 0 else f a b) = if b≠a then f a b else 0 := by
      by_cases h : b=a
      · subst b; simp
      · simp [h,Ne.symm h]
    simp_rw [e]
    rw [← sum_filter]
    congr 1
    ext b
    simp
  simp_rw [e₁,e₂]
  exact sum_comm

theorem sum_sq_le_sq_sum_nonneg {S : Type} (u : Finset S) (f : S → ℝ) (h : ∀ x ∈ u,0 ≤ f x) :
    (∑ x ∈ u,f x^2) ≤ (∑ x ∈ u,f x)^2 := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have H : ∀ x ∈ u,0 ≤ f x := fun x hx => h x (mem_insert_of_mem hx)
    nlinarith only [ih H,mul_nonneg (h a (mem_insert_self _ _)) (sum_nonneg H)]

theorem Z_change_square (ps : List (Letter k)) (p q : Letter k) :
    (Channel.Z (p::ps)-Channel.Z (q::ps))^2 ≤
      normChange p q * ∑ a,(Channel.A ps a)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (change_Z ps p q) 2
  rw [sq_abs] at h
  refine h.trans ?_
  simpa only [normChange,sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun a => |p.p a-q.p a|) (Channel.A ps)

theorem XWild_change_square (ps : List (Letter k)) (p q : Letter k) :
    (∑ b,(Channel.X (p::ps) b-Channel.X (q::ps) b)^2) +
      (Wild (p::ps)-Wild (q::ps))^2 ≤
      2*(∑ a,(p.p a-q.p a)^2*(Channel.A ps a)^2) +
      3*(normChange p q)*(∑ a,(secondRow ps a)^2) := by
  let D := fun b => |p.p b-q.p b| * Channel.A ps b
  let F := fun a b => |p.p a-q.p a| * Both ps a b
  let O := fun b => ∑ a ∈ univ.erase b,F a b
  let Xc := fun b => (Channel.X (p::ps) b-Channel.X (q::ps) b)^2
  let Wc := (Wild (p::ps)-Wild (q::ps))^2
  let R := ∑ a, |p.p a-q.p a| * secondRow ps a
  have Ho (b) : 0 ≤ O b := sum_nonneg (fun a _ => mul_nonneg (abs_nonneg _) (both_nn ps a b))
  have hR : (∑ b,O b) = R := by
    unfold O F R secondRow
    rw [diagonal_exclude_swap]
    simp only [mul_sum]
  have hX (b) : Xc b ≤ 2*(D b)^2+2*(O b)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (change_X ps p q b) 2
    rw [sq_abs] at h
    change Xc b ≤ (D b+O b)^2 at h
    nlinarith only [h,sq_nonneg (D b-O b)]
  have hW : Wc ≤ R^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (change_Wild ps p q) 2
    rw [sq_abs] at h
    exact h
  have hDiag : (∑ a,(D a)^2) = ∑ a,(p.p a-q.p a)^2*(Channel.A ps a)^2 := by
    simp only [D,mul_pow,sq_abs]
  have hOff : (∑ b,(O b)^2) ≤ R^2 := by
    rw [← hR]
    exact sum_sq_le_sq_sum_nonneg univ O (fun a _ => Ho a)
  have hCs : R^2 ≤ normChange p q * ∑ a,(secondRow ps a)^2 := by
    simp only [R,normChange,← sq_abs (p.p _-q.p _)]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  have hSum := sum_le_sum (s:=univ) (fun a _ => hX a)
  rw [sum_add_distrib,← mul_sum,← mul_sum,hDiag] at hSum
  change (∑ b,Xc b)+Wc ≤ _
  linarith only [hSum,hOff,hW,hCs]

end Response.ERLower

#print axioms Response.ERLower.Z_change_square
#print axioms Response.ERLower.XWild_change_square
