module

public import Response.Regular.MeshWindow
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

def mainRate (d : ℕ) (z q : ℝ) := z-(d:ℝ)/2*q

include g h in
set_option maxHeartbeats 600000 in
theorem integrate (sym : ∀ a b, H a b = H b a)
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2)
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop)
    {K c : ℝ} (hk : 0 ≤ K) (hc : 0 < c)
    (bound : ∀ᶠ i in l, ∀ t ∈ window f p (N i) (η i),
      |normalized (m i) (N i) (mainRate (n+1) z q) t f r| ≤ K * bell c
        (point (width (N i)) (B.origin p (N i)) (B.coords t))) :
    Tendsto (fun i => (∑ t ∈ window f p (N i) (η i), coefficient (m i) (N i) Prod.swap f t) /
      exp (N i*mainRate (n+1) z q)) l
      (𝓝 (prefactor (n+1) p H * ∫ x, exp (form f p H (B.tangent x)))) := by
  let R := mainRate (n+1) z q
  let s := fun i => (window f p (N i) (η i)).image B.coords
  let F := fun i j => normalized (m i) (N i) R (B.multiplicity (N i) j) f r
  let G := fun x => prefactor (n+1) p H * exp (form f p H (B.tangent x))
  have small : Tendsto (fun i => width (N i)) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).inv_tendsto_atTop
  have pos : ∀ᶠ i in l, 0 < width (N i) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    unfold width; positivity
  rw [← integral_const_mul]
  refine (riemann pos small (fun i => B.origin p (N i)) s F G hk hc ?_ ?_).congr' ?_
  · filter_upwards [bound] with i t
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [show F i (B.coords v) = normalized (m i) (N i) R v f r by
      unfold F; rw [B.invert v (mem.mp hv).1]]
    exact t _ hv
  · intro j x motion
    obtain ⟨good,dx⟩ := B.moving_counts g hn sym motion
    refine ⟨?_,gaussian_point g h _ hn hm (good.mono fun _ t => t.1.1) slots
      (good.mono fun _ t => t.1.2) B.dimension _ dx⟩
    have e : ∀ᶠ i in l, ∀ a, |freq (N i) (B.multiplicity (N i) (j i)) a - p a| ≤ η i := by
      apply eventually_all.mpr
      intro a
      filter_upwards [hn.eventually (eventually_gt_atTop 0),
        (dx a).abs.eventually (gt_mem_nhds (lt_add_one _)),
        large.eventually (eventually_ge_atTop (|B.tangent x a|+1))] with i hi d y
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at d
      exact le_of_mul_le_mul_left (d.le.trans y) (by positivity)
    filter_upwards [good,e] with i a b
    exact mem_image.mpr ⟨_,mem.mpr ⟨a.1,b⟩,a.2⟩

  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [Fintype.card_fin]
    exact B.sum_image (m i) _ R (η i) hi p

end Response.Regular.Mesh.Chart
