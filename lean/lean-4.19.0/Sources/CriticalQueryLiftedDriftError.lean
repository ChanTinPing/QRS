module

public import CriticalQueryLiftedScoreMean
@[expose] public section

/-! Pointwise difference between the real lifted score drift and the
Poisson-field approximation. The degree discrepancy, total count
discrepancy and deletion of earlier exposures have different costs. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem lifted_score_drift_error (f : V→ℝ) (B D : Finset V) (hBD : B⊆D)
    (hB : B.Nonempty) (b p μ d₀ : ℝ) (hb : 0≤b) (hp : 0≤p)
    (hf : ∀ z, |f z|≤b) :
    |μ/(B.card:ℝ)*scoreSum f B-p*scoreSum f D|≤
      b*(|μ-p*d₀|+p*|(D.card:ℝ)-d₀|+2*p*(D\B).card) := by
  let u : ℝ := B.card
  let v : ℝ := D.card
  let l : ℝ := (D\B).card
  have hu : 0<u := by dsimp [u]; exact_mod_cast card_pos.mpr hB
  have hl : l=v-u := by
    dsimp [l,v,u]
    rw [card_sdiff_of_subset hBD,Nat.cast_sub (card_le_card hBD)]
  have hSplit : scoreSum f D=scoreSum f B+scoreSum f (D\B) := by
    unfold scoreSum
    have hd : Disjoint B (D\B) := disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
    have he : B∪(D\B)=D := by
      ext x
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (hx|hx)
        · exact hBD hx
        · exact hx.1
      · intro hx
        by_cases hb' : x∈B
        · exact Or.inl hb'
        · exact Or.inr ⟨hx,hb'⟩
    rw [←sum_union hd,he]
  have hNear : |μ-p*u|≤|μ-p*d₀|+p*|v-d₀|+p*l := by
    have hh : μ-p*u=(μ-p*d₀)-p*(v-d₀)+p*l := by rw [hl]; ring
    rw [hh]
    apply (abs_add_le _ _).trans
    have hps : |p*(v-d₀)|=p*|v-d₀| := by rw [abs_mul,abs_of_nonneg hp]
    have hpl : |p*l|=p*l := abs_of_nonneg (mul_nonneg hp (by dsimp [l]; positivity))
    rw [hpl]
    exact add_le_add_left ((abs_sub _ _).trans_eq (by rw [hps])) _
  change |μ/u*scoreSum f B-p*scoreSum f D|≤_
  rw [hSplit,show μ/u*scoreSum f B-p*(scoreSum f B+scoreSum f (D\B))=
      (μ-p*u)*(scoreSum f B/u)-p*scoreSum f (D\B) by field_simp [hu.ne']; ring]
  have hScore : |scoreSum f B/u|≤b := by
    rw [abs_div,abs_of_pos hu]
    apply (div_le_iff₀ hu).mpr
    exact (score_sum_abs f b hf B).trans_eq (by dsimp [u]; ring)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ |μ-p*u| *b+p*(l*b) :=
      add_le_add (mul_le_mul_of_nonneg_left hScore (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (score_sum_abs f b hf (D\B)) hp)
    _ ≤ (|μ-p*d₀|+p*|v-d₀|+p*l)*b+p*(l*b) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hNear hb) _
    _ = _ := by ring

#print axioms lifted_score_drift_error
end
end JSP960.CriticalQuery.FixedSample

