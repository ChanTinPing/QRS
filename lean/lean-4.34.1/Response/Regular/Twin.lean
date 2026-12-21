module

public import Response.Regular.TwinSelect
public import Response.Regular.TwinAssign
public import Response.Regular.TwinCoins
@[expose] public section

open Finset Response.ER Response.ER.Warning Response.ER.Balance
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type} [Fintype V] [Fintype C] [Fintype T]

omit [Fintype T] in
theorem mem_colours {G : Net S V} {m : S → Option C} {f : T → V → C → ℝ}
    {δ : ℝ} {a : V → C} :
    a ∈ colours G f δ m ↔ G.admissible m a ∧
      ∀ t, |∑ v, (f t v (a v) - listMean G m f t v)| ≤ δ := by
  simp only [colours,mem_filter,mem_univ,true_and]

/-- At least half the isolated-site factor survives all tests at twice
the original tolerance, centered on the *individual* uniform lists. -/
theorem plenty {G : Net S V} {m : S → Option C} {g : V → L} {δ : ℝ} {r b : ℕ}
    (f : T → V → C → ℝ)
    (eligible : G.Eligible (T:=T) δ g r b m)
    (hr : ∀ i, G.rev i ≠ i) (hf : ∀ t v c, f t v c ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) :
    2^b ≤ 2 * (colours G f (2*δ) m).card := by
  obtain ⟨h,B,H,hb,soft,isol⟩ := eligible.valid
  obtain ⟨D,d,close⟩ := select_pair H g f hf hd eligible.small
  obtain ⟨F,j,same,fix,eq,ok⟩ := twin_assignment H hr d eligible.stable B isol
  let w := fun t v (z : V → Bool) => f t v (F v (z (j v)))
  have large := independent_half (A:=fun _ => Bool) g j eq w
    (fun t v _ => hf t v _) (fun t v x y e => by simp [w,e]) hd eligible.small
  have diff (v) (hv : v ∈ B) := (same v).distinct (d.distinct _ (soft v hv))
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans
    (projected_count B F j fix diff _ large _ ?_)
  intro z hz
  refine mem_colours.mpr ⟨ok z,fun t => ?_⟩
  have e (v) : mean (w t v) = pairMean f D t v :=
    (coin_mean (fun a => f t v (F v a)) (j v)).trans (samePair.preserve same f t v)
  have a := (mem_filter.mp hz).2 t
  simp only [centered,e] at a
  change |∑ v, (w t v z - listMean G m f t v)| ≤ _
  rw [two_mul]
  have b := (abs_add_le _ _).trans (add_le_add a (close t))
  rw [← sum_add_distrib] at b
  simpa only [sub_add_sub_cancel] using b

omit [Fintype T] in
theorem admissible {G : Net S V} {m : S → Option C} {f : T → V → C → ℝ}
    {δ : ℝ} {a : V → C} (h : a ∈ colours G f δ m) : G.admissible m a :=
  (mem_filter.mp h).2.1

omit [Fintype T] in
theorem tested {G : Net S V} {m : S → Option C} {f : T → V → C → ℝ}
    {δ : ℝ} {a : V → C} (h : a ∈ colours G f δ m) (t : T) :
    |∑ v, (f t v (a v) - listMean G m f t v)| ≤ δ := (mem_filter.mp h).2.2 t

end Response.Regular.Twin
