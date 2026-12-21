module

public import Response.Regular.MeshLimit
@[expose] public section

open Real Finset Filter Topology MeasureTheory Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh

variable {X A C : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    {n : ℕ} {p : ℝ} (g : FixedInput C n p)

structure Model (f : X → Fin (n+1) → A × A) (P : X → ℝ) (H : A → A → ℝ)
    (R : ℝ) : Prop where
  data : ∃ L z q, Base f P H L z q ∧ Chart.mainRate (n+1) z q = R
  lone : ∃ o, Lone H o
  rev : ∀ a b, H a b = H b a
  charts : ∃ r, Nonempty (Chart r f H)

include g

theorem single (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Model (fun x : GoodWord C (n+1) => portPair x.val) (fun x => starLaw p x.val)
      (headTable p n) (Low.rate (Fintype.card C) (n+1) p) :=
  ⟨⟨_,_,_,single_base g,rfl⟩,⟨_,single_lone g⟩,head_reversal g.equation g.norm,
    chart_exists (integral_single g size room)⟩

theorem double (size : 3 ≤ Fintype.card C) (room : 2*Fintype.card C ≤ n) :
    Model (wordPorts (C:=C) (d:=n)) (pairedLaw p) (Low.reference p)
      (2*Low.rate (Fintype.card C) (n+1) p) := by
  refine ⟨⟨_,_,_,double_base g,?_⟩,⟨_,double_lone g⟩,?_,chart_exists (integral_double g size room)⟩
  · unfold Chart.mainRate Low.rate
    ring
  · intro a b
    rw [Low.reference,Low.reference,productTable,productTable,tensor_sym _ _ a b,
      mul_comm (pairPort p a)]

omit g in
theorem Model.local_limit {f : X → Fin (n+1) → A × A} {P : X → ℝ} {H : A → A → ℝ}
    {R : ℝ} (model : Model f P H R)
    {r : ℕ} (B : Chart r f H) (stable : B.Stable P)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {N m : ι → ℕ} {η : ι → ℝ}
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0))
    (large : Tendsto (fun i => √(N i:ℝ) * η i) l atTop) :
    Tendsto (fun i => (∑ t ∈ Chart.window f P (N i) (η i), coefficient (m i) (N i) Prod.swap f t) /
      exp (N i*R)) l
      (𝓝 (prefactor (n+1) P H * ∫ x, exp (form f P H (B.tangent x)))) := by
  obtain ⟨⟨_,_,_,data,rfl⟩,⟨_,h⟩,sym,_⟩ := model
  exact B.sum_limit data h sym stable hn hm slots small large

end Response.Regular.Mesh
