module

public import Response.Cube.ActualBudget
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal

theorem regroup (A B : Space) :
    Draw (pair (pair A B) (pair A B)) (pair (pair A A) (pair B B))
      (fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) :=
  (measurePreserving_prodAssoc A.μ A.μ (B.μ.prod B.μ)).symm.comp
    (((MeasurePreserving.id A.μ).prod (turn B A B)).comp
      (measurePreserving_prodAssoc A.μ B.μ (A.μ.prod B.μ)))

namespace Forest
open Route

abbrev sample (d n : ℕ) := pair (root d n).X (root d n).X
abbrev desc (d n : ℕ) := pair (Route.rows d n) (Route.rows d n)

variable {d n k : ℕ} {t : ℝ}

def live (d n : ℕ) (t : ℝ) := active d n t ×ˢ active d n t

def conditional (t : ℝ) (E : Set (sample d n).Ω) :=
  (sample d n).μ.real (live d n t ∩ E) / (sample d n).μ.real (live d n t)

def accepted (d n k : ℕ) (t : ℝ) :=
  (root d n).atTime t ×ˢ (if k=1 then active d n t else (root d n).atTime t)

theorem live_mass (d n : ℕ) (ht : 0 ≤ t) (hi : t ≤ 1) :
    (sample d n).μ.real (live d n t) = t*t := by
  rw [live,rect,active_mass d n ht hi]

theorem exact_accept (d n : ℕ) (hk : 1 ≤ k) (hu : k ≤ 2)
    (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    conditional t (accepted d n k t) = (cavityR d t/t)^k := by
  have sub : accepted d n k t ⊆ live d n t := by
    intro x hx
    refine ⟨hx.1.1,?_⟩
    have b := hx.2
    split at b
    · exact b
    · exact b.1
  have e : (root d n).X.μ.real ((root d n).atTime t) = cavityR d t :=
    root_cdf d n ht.le hi small
  rw [conditional,inter_eq_self_of_subset_right sub,live_mass d n ht.le hi,accepted,rect,e]
  rcases show k=1 ∨ k=2 by omega with rfl|rfl
  · rw [ite_eq_left rfl,active_mass d n ht.le hi,pow_one]
    field_simp
  · rw [ite_eq_right (by decide),e,div_pow,pow_two,pow_two]

def rowsOf (x : (sample d n).Ω) : (desc d n).Ω := (x.1.2,x.2.2)

theorem descendants {E : Set (desc d n).Ω} (he : MeasurableSet E)
    (ht : 0 < t) (hi : t ≤ 1) :
    conditional t (rowsOf ⁻¹' E) = (desc d n).μ.real E := by
  let r := regroup coin (Route.rows d n)
  let A := Iic t ×ˢ Iic t
  have a : MeasurableSet A := measurableSet_Iic.prod measurableSet_Iic
  have e : live d n t ∩ rowsOf ⁻¹' E =
      (fun x : (sample d n).Ω => ((x.1.1,x.2.1),(x.1.2,x.2.2))) ⁻¹' (A ×ˢ E) := by
    ext x
    rfl
  rw [conditional,live_mass d n ht.le hi,e]
  have h : (sample d n).μ.real ((fun x : (sample d n).Ω =>
      ((x.1.1,x.2.1),(x.1.2,x.2.2))) ⁻¹' (A ×ˢ E)) =
      (pair (pair coin coin) (desc d n)).μ.real (A ×ˢ E) :=
    r.measureReal_preimage (a.prod he).nullMeasurableSet
  rw [h,rect]
  have u : coin.μ.real (Iic t) = t := uniform_below ht.le hi
  unfold A
  rw [rect,u]
  field_simp

def counts (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (x : (desc d n).Ω) :=
  let hπ : Draw (desc d n) (Route.rows d n) Prod.fst := measurePreserving_fst
  let hρ : Draw (desc d n) (Route.rows d n) Prod.snd := measurePreserving_snd
  counter hd ht.le hi hπ x + counter hd ht.le hi hρ x

private theorem counts_load_meas (F : Spine.Charges (desc d n) d t) :
    Measurable (Spine.load F (n+1)) := by
  unfold Spine.load
  refine measurable_const.add (Finset.measurable_fun_sum (M := ℝ) (Finset.range (n+1)) ?_)
  intro k _
  refine Finset.measurable_fun_sum (M := ℝ) (Finset.univ : Finset (Spine.Code d k)) ?_
  intro i _
  unfold Spine.chargeAt Spine.bit
  refine measurable_const.mul ((measurable_const.indicator (F.vm k i)).add ?_)
  refine Finset.measurable_fun_sum (M := ℝ)
    (f := fun a x => ∑ b : Fin d, (F.mark k i a b).indicator 1 x)
    (Finset.univ : Finset (Fin 3)) ?_
  intro a _
  refine Finset.measurable_fun_sum (M := ℝ) (f := fun b x => (F.mark k i a b).indicator 1 x)
    (Finset.univ : Finset (Fin d)) ?_
  intro b _
  exact measurable_const.indicator (F.mm k i a b)

theorem counts_meas (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (B : ℝ) :
    MeasurableSet {x : (desc d n).Ω | B-3 ≤ counts hd ht hi x} := by
  apply measurableSet_le measurable_const
  unfold counts counter
  exact (counts_load_meas _).add (counts_load_meas _)


theorem counts_cap (hd : 4 ≤ d) (ht : 0 < t) (hi : t ≤ 1) (small : t^3 ≤ 1/2)
    {B : ℝ} (large : 6 ≤ B) (E : Set (sample d n).Ω)
    (dom : ∀ x ∈ live d n t ∩ E, B-3 ≤ counts hd ht hi (rowsOf x)) :
    conditional t E ≤ 135*(2+d*t^3)^135/B := by
  let A : Set (desc d n).Ω := {x | B-3 ≤ counts hd ht hi x}
  have h : MeasurableSet A := counts_meas hd ht hi B
  have sub : live d n t ∩ E ⊆ live d n t ∩ rowsOf ⁻¹' A := fun x hx => ⟨hx.1,dom x hx⟩
  apply le_trans (b:=conditional t (rowsOf ⁻¹' A))
  · exact div_le_div_of_nonneg_right (measureReal_mono sub) measureReal_nonneg
  rw [descendants h ht hi]
  exact two_roots hd ht hi small n large

end Forest
end Response.Cube.Ideal
