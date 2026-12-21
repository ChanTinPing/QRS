module

public import Response.Observation.Shift
@[expose] public section
open Finset Response.ER Real
noncomputable section
namespace Response.Observation
variable {A : Type} [Fintype A] [DecidableEq A]
abbrev Counts (A : Type) := A → ℕ
def delta (G : Counts A → ℝ) (o a : A) (v : Counts A) :=
  G (v + unit a) - G (v + unit o)
def smooth (p : Probe.Law A) (m : ℕ) (F : Counts A → ℝ) (u : Counts A) :=
  walk p m (fun v => F (v+u))

theorem smoothed_delta (p : Probe.Law A) (m : ℕ) (F : Counts A → ℝ)
    (o a i : A) {D ε : ℝ} (hd : ∀ b v, |delta F o b v| ≤ D)
    (hp : ∀ b, 0 < p.w b) (ht : ∀ b, D / √(((m:ℝ)+1)*p.w b) ≤ ε)
    (z : Counts A) :
    |delta (smooth p m F) o a (z + unit i) -
      delta (smooth p m F) o a (z + unit o)| ≤ 2*ε := by
  let f (v : Counts A) := delta F o a (v+z)
  have he (j : A) : delta (smooth p m F) o a (z + unit j) =
      walk p m (fun v => f (v+unit j)) := by
    unfold delta smooth
    rw [← minus]
    congr 1
    funext v
    unfold f delta
    rw [add_right_comm v (unit j)]
    simp only [add_assoc]
  rw [he,he]
  have hu (j : A) := (translation p m j (hp j) f (fun v => hd a (v+z))).trans (ht j)
  rw [two_mul]
  exact (abs_sub_le _ (walk p (m+1) f) _).trans
    (add_le_add (hu i) (by rw [abs_sub_comm]; exact hu o))

def vector (l : List A) := (l.map unit).sum

omit [Fintype A] in
theorem replace_all (H : Counts A → ℝ) (o : A) {r : ℝ}
    (hr : ∀ i z, |H (z+unit i) - H (z+unit o)| ≤ r)
    (l : List A) (z : Counts A) :
    |H (z + vector l) - H (z + l.length • unit o)| ≤ l.length * r := by
  induction l generalizing z with
  | nil => simp [vector]
  | cons a l ih =>
    rw [show vector (a::l) = unit a + vector l by simp [vector],← add_assoc,List.length_cons,
      add_smul,one_smul,← add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (abs_sub_le _ (H (z+unit a+l.length • unit o)) _).trans
    apply add_le_add (ih _)
    rw [add_right_comm z (unit a)]
    exact hr _ _

def price (H : Counts A → ℝ) (o : A) (h : ℕ) (a : A) :=
  delta H o a ((h-1) • unit o)

omit [Fintype A] in
theorem expansion (H : Counts A → ℝ) (o : A) {r : ℝ} (hn : 0 ≤ r)
    (hr : ∀ a i z, |delta H o a (z+unit i) - delta H o a (z+unit o)| ≤ r)
    (l : List A) (k : ℕ) :
    |H (k • unit o + vector l) - H ((k+l.length) • unit o) -
        (l.map (price H o (k+l.length))).sum| ≤ (l.length:ℝ)^2 * r := by
  induction l generalizing k with
  | nil => simp [vector]
  | cons a l ih =>
    have hs : k+(a::l).length = k+1+l.length := by simp; omega
    have he : |delta H o a (k • unit o + vector l) - price H o (k+1+l.length) a| ≤
        l.length * r := by
      unfold price
      rw [show k+1+l.length-1 = k+l.length by omega,add_smul]
      exact replace_all _ _ (hr a) _ _
    have hst := abs_add_le (delta H o a (k • unit o + vector l) - price H o (k+1+l.length) a)
      (H ((k+1) • unit o + vector l) - H ((k+1+l.length) • unit o) -
        (l.map (price H o (k+1+l.length))).sum)
    replace hst := hst.trans (add_le_add he (ih (k+1)))
    rw [hs,List.map_cons,List.sum_cons,show vector (a::l) = unit a+vector l by simp [vector],
      ← add_assoc,add_right_comm _ (unit a)]
    unfold delta at hst
    rw [add_smul k 1,one_smul,add_right_comm _ (unit o)] at hst
    apply le_trans (le_of_eq _) (hst.trans _)
    · congr 1
      ring
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hn]
end Response.Observation
