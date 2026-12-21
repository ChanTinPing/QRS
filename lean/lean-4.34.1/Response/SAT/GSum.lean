module

public import Response.SAT.GCeil
@[expose] public section
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
abbrev Atom := ℕ × ℕ
def avg (L : List Atom) (n : ℕ) (f : Atom → ℝ) :=
  (L.map fun x => price n x * f x).sum

theorem avg_mono {L : List Atom} {n : ℕ} {f g : Atom → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) : avg L n f ≤ avg L n g := by
  induction L with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (by simp))
      (by unfold price; positivity)) (ih (fun x hx => h _ (by simp [hx])))

theorem avg_pull (L : List Atom) (n : ℕ) (f : Atom → ℝ) (u : ℝ) :
    u * avg L n f = avg L n (fun x => u*f x) := by
  induction L with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,List.map_cons,List.sum_cons] at *
    rw [mul_add,ih,mul_left_comm u]

theorem avg_upper {L : List Atom} {n : ℕ} {f : Atom → ℝ} {w : Atom → ℕ}
    (h : ∀ a ∈ L, price n a * f a ≤ (w a:ℝ)/unit) :
    avg L n f ≤ ((L.map w).sum:ℝ)/unit := by
  induction L with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add (h _ (by simp)) (ih (fun x hx => h _ (by simp [hx])))

def Table (ρ : Law) :=
  ∀ F : ℝ → ℝ → ℝ, (∫ p, F p.1.val p.2.val ∂independent ρ ρ) =
    avg arms scale fun x => avg arms scale fun y => F (pt scale x) (pt scale y)

def image (ρ : Law) (i : ℕ) :=
  avg probes 10000 (fun z => mean i (pt 100 z) ρ)

theorem table_bound {ρ : Law} (h : Table ρ) (i : ℕ) :
    image ρ i ≤ (upper i:ℝ)/unit := by
  unfold image upper
  apply avg_upper
  intro z hz
  rw [mean,h (row i (pt 100 z)),avg_pull]
  apply avg_upper
  intro x hx
  rw [avg_pull,avg_pull]
  apply avg_upper
  intro y hy
  convert ceil_bound hx hy hz i using 1
  ring

end Response.SAT.Disk.Geo
