module

public import Response.SATGraph.Smoothed
public import Response.Observation.Shift
@[expose] public section

/-! Deleting a bounded requested orbit inventory costs only a
multinomial shift. The test may include the remaining graph experiment,
and the count subtraction is made after specifying the fresh word. -/
open Finset Real Response.ER Response.ER.Probe Response.Observation
open scoped Classical
noncomputable section
namespace Response.ERLower
open Response.SATGraph
variable {A : Type} [Fintype A] [DecidableEq A] (p : Probe.Law A)

theorem walk_fixed_offset (n : ℕ) (l : List A) (F : Counts A → ℝ) {q B : ℝ}
    (hq : 0<q) (hp : ∀ a,q≤p.w a) (hF : ∀ x,|F x|≤B) :
    |walk p n (fun x => F (x+vector l)) - walk p (n+l.length) F| ≤
      (l.length:ℝ)*(B/√(((n:ℝ)+1)*q)) := by
  have hB : 0≤B := (abs_nonneg _).trans (hF 0)
  induction l generalizing F with
  | nil => simp [vector]
  | cons a l ih =>
    have ha : 0<p.w a := hq.trans_le (hp a)
    have hD : 0<((n:ℝ)+1)*q := by positivity
    let G : Counts A → ℝ := fun x => F (x+unit a)
    have h₁ := ih G (fun x => hF _)
    have h₂ := translation p (n+l.length) a ha F hF
    have hP : ((n:ℝ)+1)*q ≤ (((n+l.length:ℕ):ℝ)+1)*p.w a := by
      push_cast
      exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) l.length]) (hp a) hq.le (by positivity)
    have h₃ : B/√((((n+l.length:ℕ):ℝ)+1)*p.w a) ≤ B/√(((n:ℝ)+1)*q) :=
      div_le_div_of_nonneg_left hB (sqrt_pos.mpr hD) (sqrt_le_sqrt hP)
    have hv (x : Counts A) : x+vector (a::l)=(x+vector l)+unit a := by
      simp [vector,add_comm,add_left_comm]
    have H :
      |walk p n (fun x => F (x+vector (a::l))) - walk p (n+(a::l).length) F| ≤
        |walk p n (fun x => G (x+vector l)) - walk p (n+l.length) G| +
        |walk p (n+l.length) G - walk p (n+l.length+1) F| := by
      simp only [List.length_cons,← Nat.add_assoc,hv,G]
      exact abs_sub_le _ _ _
    refine H.trans ?_
    have hG : |walk p (n+l.length) G-walk p (n+l.length+1) F| ≤ B/√(((n:ℝ)+1)*q) :=
      h₂.trans h₃
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add h₁ hG

theorem iid_delete_offset (n : ℕ) (l : List A) (F : Counts A → ℝ) {q B : ℝ}
    (hq : 0<q) (hp : ∀ a,q≤p.w a) (hF : ∀ x,|F x|≤B) :
    |avg (iid p (Fin (n+l.length))) (fun v => F (vector (List.ofFn v)-vector l)) -
      avg (iid p (Fin n)) (fun v => F (vector (List.ofFn v)))| ≤
        (l.length:ℝ)*(B/√(((n:ℝ)+1)*q)) := by
  have H := walk_fixed_offset p n l (fun x => F (x-vector l)) hq hp (fun _ => hF _)
  have he (x : Counts A) : x+vector l-vector l=x := by
    funext a
    exact Nat.add_sub_cancel_right _ _
  simp only [he] at H
  rw [histogram_walk p (n+l.length) (fun x => F (x-vector l)), histogram_walk p n F,abs_sub_comm]
  exact H

end Response.ERLower

#print axioms Response.ERLower.iid_delete_offset
