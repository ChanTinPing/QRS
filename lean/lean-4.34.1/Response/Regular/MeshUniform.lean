module

public import Response.Regular.PivotWindowScale
public import Response.Regular.MeshIntegrate
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)
    {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {η : ι → ℝ}
    {o : A} (h : Lone H o)

include B g h in
theorem front_bound (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2) (small : Tendsto η l (𝓝 0)) :
    ∀ᶠ i in l, ∀ t ∈ window f p (N i) (η i),
      |leadingTerm (N i) (m i) f t r| ≤ |prefactor (n+1) p H| + 1 := by
  let S : Set (ι × (X → ℕ)) := {i | i.2 ∈ window f p (N i.1) (η i.1)}
  let F := comap (Prod.fst : ι × (X → ℕ) → ι) l ⊓ principal S
  have a : Tendsto Prod.fst F l := tendsto_comap.mono_left inf_le_left
  have w : ∀ᶠ i in F, i ∈ S := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have size := w.mono (fun _ h => (mem.mp h).1.1)
  have sym := w.mono (fun _ h => (mem.mp h).1.2)
  have close (x) : Tendsto (fun i : ι × (X → ℕ) => freq (N i.1) i.2 x) F (𝓝 (p x)) := by
    have e := small.comp a
    have v := tendsto_const_nhds (f:=F) (x:=p x)
    have low := v.sub e
    have hi := v.add e
    rw [sub_zero] at low
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low hi ?_ ?_
    · filter_upwards [w] with i t
      have u := (abs_le.mp ((mem.mp t).2 x)).1
      change p x - η i.1 ≤ _
      linarith
    · filter_upwards [w] with i t
      have u := (abs_le.mp ((mem.mp t).2 x)).2
      change _ ≤ p x + η i.1
      linarith
  have t := moving_prefactor g h Prod.snd (hn.comp a) (hm.comp a) size
    (a.eventually slots) sym B.dimension close
  have b := t.abs.eventually (gt_mem_nhds (lt_add_one _))
  unfold F at b
  rw [eventually_inf_principal,eventually_comap] at b
  filter_upwards [b] with i e
  intro t ht
  exact (e (i,t) rfl ht).le

end Response.Regular.Mesh.Chart
