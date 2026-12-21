module

public import Response.Regular.MeshMotion
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def window (f : X → Fin (n+1) → A × A) (p : X → ℝ) (N : ℕ) (η : ℝ) :=
  ((box (Fin N) X).filter fun t => admissible f N t ∧ ∀ x, |freq N t x - p x| ≤ η)

omit [Fintype A] in
theorem mem {t : X → ℕ} {N : ℕ} {η : ℝ} :
    t ∈ window f p N η ↔ admissible f N t ∧ ∀ x, |freq N t x - p x| ≤ η := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply (mem_box _).mpr
  intro x
  rw [Fintype.card_fin,← h.1.1]
  exact single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem inject {N : ℕ} {η : ℝ} :
    Set.InjOn B.coords (window f p N η) := by
  intro t ht u hu e
  have a := B.invert t (mem.mp ht).1
  have b := B.invert u (mem.mp hu).1
  rw [e,b] at a
  exact a.symm

def normalized (m N : ℕ) (R : ℝ) (t : X → ℕ) (f : X → Fin (n+1) → A × A) (r : ℕ) :=
  coefficient m N Prod.swap f t / exp (N*R) * √(N:ℝ)^r

theorem sum_image (m N : ℕ) (R η : ℝ) (hn : 0 < N) (p : X → ℝ) :
    width N ^ r * (∑ j ∈ (window f p N η).image B.coords,
      normalized m N R (B.multiplicity N j) f r) =
      (∑ t ∈ window f p N η, coefficient m N Prod.swap f t) / exp (N*R) := by
  rw [Finset.sum_image B.inject,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [B.invert _ (mem.mp ht).1,normalized,width,inv_pow]
  have z : 0 < √(N:ℝ) := by positivity
  field_simp

end Response.Regular.Mesh.Chart
