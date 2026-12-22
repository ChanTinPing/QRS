module

public import FVGibbsFields
@[expose] public section

/-!
# The exterior field of a finite region

Remove the region from both shells of each distance truncation before
taking a limit. No rearrangement of the infinite series is used.
-/

namespace FVGibbs
open MeasureTheory Filter Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

abbrev Pattern (Λ : Finset ℤ) := Λ → Bool

def restrictSpin (Λ : Finset ℤ) (s : Config) : Pattern Λ := fun i => s i

def valSpin {Λ : Finset ℤ} (u : Pattern Λ) (i : Λ) : ℝ := if u i then 1 else -1

def Outside {X : Type} (Λ : Finset ℤ) (g : Config → X) : Prop :=
  ∀ s t, (∀ j ∉ Λ, s j = t j) → g s = g t

variable (β σ : ℝ) (ω : Ω) (Λ : Finset ℤ)

def interaction (i j : ℤ) : ℝ := if i = j then 0 else coeff β σ ω i j

theorem interaction_symm (i j : ℤ) : interaction β σ ω i j = interaction β σ ω j i := by
  by_cases h : i = j
  · rw [h]
  simp only [interaction, h, Ne.symm h, ite_false, coeff, min_comm j i, max_comm j i,
    show (j-i).natAbs = (i-j).natAbs by omega]

/-- Sum the left and right contributions at each distance through the cutoff. -/
def shells (i : ℤ) (r : ℕ) (f : ℤ → ℝ) :=
  ∑ k ∈ Finset.range r, (f (i-(k+1:ℕ)) + f (i+(k+1:ℕ)))

def exteriorTrunc (i : ℤ) (r : ℕ) (s : Config) : ℝ :=
  shells i r fun j => if j ∈ Λ then 0 else coeff β σ ω i j * spin s j

def exterior (i : ℤ) (s : Config) := limsup (fun r => exteriorTrunc β σ ω Λ i r s) atTop

theorem exterior_outside (i : ℤ) : Outside Λ (exterior β σ ω Λ i) := by
  intro s t h
  have he (j : ℤ) : (if j ∈ Λ then 0 else coeff β σ ω i j * spin s j) =
      (if j ∈ Λ then 0 else coeff β σ ω i j * spin t j) := by
    by_cases hj : j ∈ Λ
    · simp [hj]
    · simp [hj, spin, h j hj]
  simp only [exterior, exteriorTrunc, he]

theorem exterior_continuous (i : ℤ) (r : ℕ) : Continuous (exteriorTrunc β σ ω Λ i r) := by
  have hc (j : ℤ) : Continuous
      (fun s => if j ∈ Λ then 0 else coeff β σ ω i j * spin s j) := by
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (continuous_spin j)
  unfold exteriorTrunc shells
  exact continuous_finsetSum _ fun _ _ => (hc _).add (hc _)

theorem exterior_measurable (i : ℤ) : Measurable (exterior β σ ω Λ i) :=
  Measurable.limsup fun r => (exterior_continuous β σ ω Λ i r).measurable

private theorem point (i j : ℤ) (r : ℕ) (a : ℝ) (hr : (i-j).natAbs ≤ r) :
    shells i r (fun t => if j = t then a else 0) = if i = j then 0 else a := by
  simp only [shells]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]
  rw [ite_eq_right h, Finset.sum_eq_single_of_mem ((i-j).natAbs-1)
    (Finset.mem_range.mpr (by omega))]
  · split_ifs <;> first | omega | ring
  · intro k _ hk
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

private theorem inside (i : ℤ) (s : Config) :
    ∀ᶠ r in atTop, trunc β σ ω i r s = exteriorTrunc β σ ω Λ i r s +
      ∑ j : Λ, interaction β σ ω i j * spin s j := by
  let a (j : ℤ) := coeff β σ ω i j * spin s j
  let D (j : Λ) (t : ℤ) := if j.val = t then a j else 0
  let B (j : ℤ) := if j ∈ Λ then 0 else a j
  have ha (t : ℤ) : a t = B t + ∑ j : Λ, D j t := by
    by_cases ht : t ∈ Λ
    · rw [Finset.sum_eq_single (⟨t,ht⟩ : Λ)]
      · simp [B,ht,D]
      · intro j _ hj
        exact ite_eq_right (fun h => hj (Subtype.ext h))
      · simp
    · have h (j : Λ) : D j t = 0 := ite_eq_right (fun e : j.val = t => ht (e ▸ j.property))
      simp [B,ht,h]
  have ev : ∀ᶠ r in atTop, ∀ j : Λ, (i-j.val).natAbs ≤ r :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [ev] with r hr
  have hd (j : Λ) : shells i r (D j) = interaction β σ ω i j * spin s j := by
    rw [show D j = (fun t => if j.val = t then a j else 0) from rfl, point _ _ _ _ (hr j)]
    unfold interaction a
    split <;> ring
  change shells i r a = shells i r B + _
  simp only [← hd]
  unfold shells
  rw [Finset.sum_comm (s := Finset.univ)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, ha, ha (i + (k+1:ℕ))]
  ring

theorem exterior_limit (i : ℤ) (s : Config)
    (h : Tendsto (fun r => trunc β σ ω i r s) atTop (𝓝 (localField β σ ω i s))) :
    Tendsto (fun r => exteriorTrunc β σ ω Λ i r s) atTop (𝓝 (exterior β σ ω Λ i s)) ∧
    localField β σ ω i s = exterior β σ ω Λ i s +
      ∑ j : Λ, interaction β σ ω i j * spin s j := by
  let d := ∑ j : Λ, interaction β σ ω i j * spin s j
  have he : Tendsto (fun r => exteriorTrunc β σ ω Λ i r s) atTop
      (𝓝 (localField β σ ω i s - d)) := by
    apply (h.sub_const d).congr'
    filter_upwards [inside β σ ω Λ i s] with r hr
    exact sub_eq_of_eq_add hr
  have hl : exterior β σ ω Λ i s = localField β σ ω i s - d := he.limsup_eq
  rw [hl]
  exact ⟨he, (sub_add_cancel _ _).symm⟩

end
end FVGibbs
