module

public import Response.Regular.MeshBound
@[expose] public section

open Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N m : ι → ℕ} {η : ι → ℝ}
    {o : A} (h : Lone H o)

include g h in
theorem sum_limit (sym : ∀ a b, H a b = H b a) (stable : B.Stable p)
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0))
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop) :
    Tendsto (fun i => (∑ t ∈ window f p (N i) (η i), coefficient (m i) (N i) Prod.swap f t) /
      exp (N i*mainRate (n+1) z q)) l
      (𝓝 (prefactor (n+1) p H * ∫ x, exp (form f p H (B.tangent x)))) := by
  obtain ⟨c,hc,loss⟩ := B.compact stable
  let ρ := min (c/2) (1/2)
  have hp : 0 < ρ := by unfold ρ; positivity
  have ht : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρ : 2*ρ ≤ c := by linarith only [show ρ ≤ c/2 from min_le_left _ _]
  have front := B.front_bound g h hn hm slots small
  have sc : ∀ᶠ i in l, ∀ x, η i ≤ ρ*p x := eventually_all.mpr fun x =>
    (small.eventually (gt_mem_nhds (mul_pos hp (g.pos x)))).mono (fun _ t => t.le)
  refine B.integrate g h sym hn hm slots large
    (by positivity : 0 ≤ |prefactor (n+1) p H| + 1) hc ?_
  filter_upwards [front,slots,sc,hn.eventually (eventually_gt_atTop 0)] with i b e v hi
  intro t u
  exact B.gaussian_bound g hi e sym hp ht hρ v loss _ u (b t u)

end Response.Regular.Mesh.Chart
