module

public import Response.Regular.MeshUniform
public import Response.Regular.MeshStable
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

include g in
theorem fluctuation_point {N : ℕ} (hn : 0 < N) (sym : ∀ a b, H a b = H b a)
    (t : X → ℕ) (ok : admissible f N t) :
    fluct N (freq N t) p = B.tangent (point (width N) (B.origin p N) (B.coords t)) := by
  rw [width,← B.offset g sym,B.recover t ok]
  funext x
  rw [fluct,freq,Int.cast_natCast]
  have z : 0 < √(N:ℝ) := by positivity
  field_simp
  rw [sq_sqrt (Nat.cast_nonneg _)]

theorem normalized_eq (t : X → ℕ) (N m r : ℕ) (f : X → Fin (n+1) → A × A) (R : ℝ)
    (slots : N*(n+1) = m*2) :
    normalized m N R t f r = leadingTerm N m f t r *
      exp (action N t - action (N*(n+1)) (joinedCounts f t)/2 - N*R) := by
  simp only [normalized,leadingTerm,slots,exp_sub]
  field_simp

include g in
theorem gaussian_bound {N m : ℕ} (hn : 0 < N) (slots : N*(n+1) = m*2)
    (sym : ∀ a b, H a b = H b a)
    {c ρ K η : ℝ} (hp : 0 < ρ) (ht : ρ < 1) (hc : 2*ρ ≤ c)
    (scale : ∀ x, η ≤ ρ*p x)
    (loss : ∀ y, form f p H (B.tangent y) ≤ -c*B.sizeQ p y)
    (t : X → ℕ) (memt : t ∈ window f p N η) (bd : |leadingTerm N m f t r| ≤ K) :
    |normalized m N (mainRate (n+1) z q) t f r| ≤
      K * bell c (point (width N) (B.origin p N) (B.coords t)) := by
  obtain ⟨ok,close⟩ := mem.mp memt
  have a (x) : (1-ρ)*p x ≤ freq N t x ∧ freq N t x ≤ (1+ρ)*p x := by
    obtain ⟨l,u⟩ := abs_le.mp (close x)
    constructor <;> linarith only [l,u,scale x]
  let y := point (width N) (B.origin p N) (B.coords t)
  have e := penalty g t ok.1 hn ok.2 hp ht hc
    (sum_nonneg (s:=univ) (f:=fun i => (y i)^2) (fun _ _ => sq_nonneg _))
    (fun x => (a x).1) (fun x => (a x).2)
    (by rw [B.fluctuation_point g hn sym _ ok]; exact loss y)
  rw [normalized_eq _ _ _ _ _ _ slots,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul bd (exp_le_exp.mpr e) (exp_pos _).le ((abs_nonneg _).trans bd)

end Response.Regular.Mesh.Chart
