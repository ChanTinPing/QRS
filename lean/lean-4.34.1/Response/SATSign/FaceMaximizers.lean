module

public import Response.SATSign.Loss
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
@[expose] public section

namespace Response.SATSign
open Set Finset

def realBox {ι : Type*} (l u : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Icc (l i) (u i))

theorem mem_realBox {ι : Type*} {l u x : ι → ℝ} :
    x∈realBox l u ↔ ∀ i, l i≤x i ∧ x i≤u i := by
  simp [realBox,Pi.le_def,forall_and]

theorem realBox_mono {ι : Type*} {l u l' u' : ι → ℝ}
    (hl : ∀ i,l i≤l' i) (hu : ∀ i,u' i≤u i) : realBox l' u' ⊆ realBox l u := by
  intro x hx
  rw [mem_realBox] at hx ⊢
  exact fun i => ⟨(hl i).trans (hx i).1,(hx i).2.trans (hu i)⟩

theorem realBox_isCompact {ι : Type*} (l u : ι → ℝ) : IsCompact (realBox l u) :=
  isCompact_univ_pi fun _ => isCompact_Icc

def oneCoordinate {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) (i : ι) (t : ℝ) : ℝ := F (Function.update x i t)

theorem oneCoordinate_max {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {l u x : ι → ℝ} (hx : x∈realBox l u) (hm : IsMaxOn F (realBox l u) x) (i : ι) :
    IsMaxOn (oneCoordinate F x i) (Icc (l i) (u i)) (x i) := by
  intro t ht
  have hbox : Function.update x i t ∈ realBox l u := by
    rw [mem_realBox] at hx ⊢
    intro j
    by_cases h : j=i
    · subst j
      simpa [Function.update_self] using ht
    · simpa [Function.update_of_ne h] using hx j
  have H : F (Function.update x i t) ≤ F x := hm hbox
  simpa [oneCoordinate,Function.update_eq_self] using H

/-- Endpoint maximum with a feasible displacement toward the left. -/
theorem leftSlope_nonneg {f : ℝ → ℝ} {l u x d : ℝ}
    (hx : x ∈ Icc l u) (hl : l<x) (hm : IsMaxOn f (Icc l u) x)
    (hd : HasDerivAt f d x) : 0≤d := by
  have hseg : segment ℝ x l ⊆ Icc l u :=
    (convex_Icc l u).segment_subset hx ⟨le_rfl,hl.le.trans hx.2⟩
  have hp := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hd.hasFDerivAt.hasFDerivWithinAt (sub_mem_posTangentConeAt_of_segment_subset hseg)
  have h : (l-x)*d≤0 := by simpa [smul_eq_mul] using hp
  by_contra! hn
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (sub_neg.mpr hl) hn)

/-- Endpoint maximum with a feasible displacement toward the right. -/
theorem rightSlope_nonpos {f : ℝ → ℝ} {l u x d : ℝ}
    (hx : x ∈ Icc l u) (hu : x<u) (hm : IsMaxOn f (Icc l u) x)
    (hd : HasDerivAt f d x) : d≤0 := by
  have hseg : segment ℝ x u ⊆ Icc l u :=
    (convex_Icc l u).segment_subset hx ⟨hx.1.trans hu.le,le_rfl⟩
  have hp := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hd.hasFDerivAt.hasFDerivWithinAt (sub_mem_posTangentConeAt_of_segment_subset hseg)
  have h : (u-x)*d≤0 := by simpa [smul_eq_mul] using hp
  exact nonpos_of_mul_nonpos_right h (sub_pos.mpr hu)

/-- A simultaneous box change preserves *every* maximizing point. This
does not assume strict concavity, uniqueness, or convergence of repeated
corner changes. -/
theorem tighten_realBox {ι : Type*} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    {l u l' u' x : ι → ℝ} (hx : x∈realBox l u) (hm : IsMaxOn F (realBox l u) x)
    (hL : ∀ i,l i≤l' i) (hU : ∀ i,u' i≤u i)
    (hLU : ∀ i,l' i≤u' i) (D : ι → ℝ)
    (hD : ∀ i, HasDerivAt (oneCoordinate F x i) (D i) (x i))
    (hdown : ∀ i,u' i<x i → D i<0) (hup : ∀ i,x i<l' i → 0<D i) :
    x∈realBox l' u' ∧ IsMaxOn F (realBox l' u') x := by
  refine ⟨?_,hm.of_subset (realBox_mono hL hU)⟩
  rw [mem_realBox]
  intro i
  have hi := mem_realBox.mp hx i
  have hi' := oneCoordinate_max hx hm i
  constructor
  · by_contra! h
    have hs := rightSlope_nonpos hi (h.trans_le ((hLU i).trans (hU i))) hi' (hD i)
    exact (not_lt_of_ge hs) (hup i h)
  · by_contra! h
    have hs := leftSlope_nonneg hi (((hL i).trans (hLU i)).trans_lt h) hi' (hD i)
    exact (not_lt_of_ge hs) (hdown i h)

/-- If each maximizer originally lies in the contracted box, proving the
claimed inequality only on that box covers the full range. -/
theorem reduce_to_box_max {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    {l u l' u' : ι → ℝ} (hLU : ∀ i,l i≤u i) (hf : ContinuousOn F (realBox l u))
    (h : ∀ x ∈ realBox l u, IsMaxOn F (realBox l u) x → x∈realBox l' u')
    {b : ℝ} (hb : ∀ x∈realBox l' u', F x≤b) :
    ∀ x∈realBox l u, F x≤b := by
  obtain ⟨y,hy,hm⟩ := (realBox_isCompact l u).exists_isMaxOn
    ⟨l,mem_realBox.mpr (fun i => ⟨le_rfl,hLU i⟩)⟩ hf
  exact fun x hx => (hm hx).trans (hb y (h y hy hm))

end Response.SATSign
