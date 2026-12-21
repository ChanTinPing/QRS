module

public import Response.Regular.Twin
public import Response.Regular.TwinCompare
public import Response.Regular.TestedFrequency
@[expose] public section

open Finset Real Response.ER Response.ER.Profile Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n d : ℕ} {p η t δ : ℝ} {g : FixedInput (Fin k) n p}

omit [Fintype V] [DecidableEq V] in
theorem mean_share (G : Net (V × Fin d) V) (src : G.src = Prod.fst)
    (m : V × Fin d → Option (Fin k)) (i : Fin k) (v : V) :
    listMean G m colourTest i v = share i (inTape G m v) := by
  let s := menu (inTape G m v)
  have e (a) : G.allowed m v a ↔ a ∈ s := by
    simp [s,menu,tape_allowed G src]
  let q : Menu G m v ≃ ↥s := Equiv.subtypeEquivRight e
  have t := Equiv.sum_comp q (fun j => if j.val = i then (1:ℝ) else 0)
  rw [Finset.sum_coe_sort s (fun j => if j = i then (1:ℝ) else 0)] at t
  unfold listMean Balance.mean
  rw [Fintype.card_congr q,Fintype.card_coe]
  change (∑ j, if (q j).val = i then (1:ℝ) else 0) / _ = _
  rw [t]
  simp [s,share]

theorem frequency {j : ℕ} (P : StarProfile V E g η) {G : Net (V × Fin (n+1)) V}
    (src : G.src = Prod.fst) {m : V × Fin (n+1) → Option (Fin k)} {a : V → Fin k}
    (h : inTape G m ∈ typeSet V P.t) (N : 0 < Fintype.card V)
    (sm : exp η-1 + ((k:ℝ)/Fintype.card V)*t ≤ min δ (1/((j:ℝ)+1)))
    (f : a ∈ colours G colourTest t m) : closeFrequency k j δ a := by
  intro i
  let w := (k:ℝ)/Fintype.card V
  have nn : 0 ≤ w := by unfold w; positivity
  let y := ∑ v, share i (inTape G m v)
  have u : |w*y-1| ≤ exp η-1 := by
    simpa only [Fintype.card_fin] using empirical_share P h N i
  have e : |(histogram a i:ℝ)-y| ≤ t := by
    have b := tested f i
    simp only [mean_share G src,sum_sub_distrib] at b
    rw [Profile.hist_sum]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact b
  have l := mul_le_mul_of_nonneg_left e nn
  rw [← abs_of_nonneg nn,← abs_mul,abs_of_nonneg nn] at l
  rw [show lineMass k a i = w*(histogram a i:ℝ) by unfold lineMass w; ring]
  have z := abs_add_le (w*y-1) (w*((histogram a i:ℝ)-y))
  rw [show w*y-1 + w*((histogram a i:ℝ)-y) = w*(histogram a i:ℝ)-1 by ring] at z
  exact z.trans ((add_le_add u l).trans sm)

end Response.Regular.Twin
