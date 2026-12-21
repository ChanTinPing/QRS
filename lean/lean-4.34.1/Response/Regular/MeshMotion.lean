module

public import Response.Regular.MeshTypes
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def width (N : ℕ) := (√(N:ℝ))⁻¹

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} (hn : Tendsto N l atTop)
    (sym : ∀ a b, H a b = H b a)
    {j : ι → Fin r → ℤ} {y : Fin r → ℝ}
    (motion : Tendsto (fun i => point (width (N i)) (B.origin p (N i)) (j i)) l (𝓝 y))

theorem continuous_tangent : Continuous B.tangent := by
  refine (cont B.E.toLinearMap).comp (show Continuous (fun x : Fin r → ℝ => Sum.elim x (0 : Option (Dir H) → ℝ)) from ?_)
  exact continuous_pi fun i => by cases i; exact continuous_apply _; exact continuous_const

include g hn sym motion in
theorem moving_counts :
    (∀ᶠ i in l, admissible f (N i) (B.multiplicity (N i) (j i)) ∧
      B.coords (B.multiplicity (N i) (j i)) = j i) ∧
    ∀ x, Tendsto (fun i => √(N i:ℝ) * (freq (N i) (B.multiplicity (N i) (j i)) x - p x)) l
      (𝓝 (B.tangent y x)) := by
  let c := fun i x => (B.place (N i) (j i) x:ℝ) / N i
  have a (x) : Tendsto (fun i => √(N i:ℝ) * (c i x - p x)) l (𝓝 (B.tangent y x)) := by
    refine (tendsto_pi_nhds.mp ((B.continuous_tangent.tendsto _).comp motion) x).congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    change B.tangent (point (√(N i:ℝ))⁻¹ (B.origin p (N i)) (j i)) x = _
    rw [← B.offset g sym]
    unfold c
    have z : 0 < √(N i:ℝ) := by positivity
    have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (N i))
    field_simp
    rw [t]
    ring
  have good : ∀ᶠ i in l, ∀ x, 0 ≤ B.place (N i) (j i) x := by
    apply eventually_all.mpr
    intro x
    filter_upwards [(close_of_scaled hn (a x)).eventually (lt_mem_nhds (g.pos x))] with i hi
    have e : 0 < (B.place (N i) (j i) x:ℝ) := by
      by_contra! h
      exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact_mod_cast e.le
  refine ⟨good.mono (fun _ h => B.realize g sym h),?_⟩
  intro x
  refine (a x).congr' ?_
  filter_upwards [good] with i h
  have r : ((B.place (N i) (j i) x).toNat:ℝ) = B.place (N i) (j i) x := by exact_mod_cast Int.toNat_of_nonneg (h x)
  simp only [c,freq,multiplicity,r]

end Response.Regular.Mesh.Chart
