module

public import CriticalQueryColorPoissonization
@[expose] public section

/-!
# Relabel an ordered bit vector into its actual FIFO mark colors
The bijection groups site coordinates but does not change the true law of
the site vector. Independent reference sites factor exactly over these
groups. This lets the true sampling-without-replacement Hellinger penalty
be paid once for the complete batch, not separately after hidden filtering.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

theorem hsq_le_twice_eventTV {A : Type*} [Fintype A] (P Q : FiniteLaw A) (t : ℝ)
    (h : EventTVBound P.mass Q.mass t) : hsq P Q ≤ 2*t := by
  classical
  let S := (univ : Finset A).filter (fun x => Q.mass x<P.mass x)
  have hA : (∑ x∈S,P.mass x)-(∑ x∈S,Q.mass x) ≤ t := (le_abs_self _).trans (h S)
  have he : (∑ x,min (P.mass x) (Q.mass x)) =
      1-((∑ x∈S,P.mass x)-(∑ x∈S,Q.mass x)) := by
    have hh (x : A) : min (P.mass x) (Q.mass x) =
        P.mass x - (if Q.mass x<P.mass x then P.mass x-Q.mass x else 0) := by
      by_cases hx : Q.mass x<P.mass x
      · simp [hx,min_eq_right hx.le]
      · simp [hx,min_eq_left (le_of_not_gt hx)]
    simp_rw [hh,sum_sub_distrib,P.total]
    rw [← sum_filter,sum_sub_distrib]
  have hB : ∑ x,min (P.mass x) (Q.mass x) ≤ aff P Q := by
    unfold aff
    apply sum_le_sum
    intro x _
    by_cases hx : P.mass x≤Q.mass x
    · rw [min_eq_left hx]
      calc
        _ = √(P.mass x)*√(P.mass x) := (Real.mul_self_sqrt (P.nonneg x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _)
    · have hx' : Q.mass x≤P.mass x := le_of_not_ge hx
      rw [min_eq_right hx']
      calc
        _ = √(Q.mass x)*√(Q.mass x) := (Real.mul_self_sqrt (Q.nonneg x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx') (Real.sqrt_nonneg _)
  rw [he] at hB
  rw [hsq_aff]
  linarith

def pathEquiv (X : Type*) : (m : ℕ) → Path X m ≃ (Fin m→X)
  | 0 => {
      toFun := fun _ i => i.elim0
      invFun := fun _ => PUnit.unit
      left_inv := fun u => by cases u; rfl
      right_inv := fun f => by funext i; exact i.elim0 }
  | m+1 => (Equiv.prodCongr (Equiv.refl X) (pathEquiv X m)).trans
      (Fin.consEquiv (fun _ => X))

theorem constantTape_mass_prod {X : Type*} [Fintype X] (P : FiniteLaw X)
    (m : ℕ) (w : Path X m) :
    (constantTape P m).mass w = ∏ i, P.mass (pathEquiv X m w i) := by
  induction m with
  | zero => simp [constantTape,nilLaw,pathEquiv]
  | succ m ih =>
    change P.mass w.1*(constantTape P m).mass w.2 = _
    rw [Fin.prod_univ_succ,ih]
    simp [pathEquiv]
    rfl

def reshape {I X : Type*} {M : ℕ} (m : I→ℕ)
    (e : Fin M ≃ Σ i, Fin (m i)) : Path X M ≃ (∀ i, Path X (m i)) where
  toFun w i := (pathEquiv X (m i)).symm (fun j => pathEquiv X M w (e.symm ⟨i,j⟩))
  invFun w := (pathEquiv X M).symm (fun j => pathEquiv X (m (e j).1) (w (e j).1) (e j).2)
  left_inv w := by
    apply (pathEquiv X M).injective
    funext i
    dsimp only
    simp
  right_inv w := by
    funext i
    apply (pathEquiv X (m i)).injective
    funext j
    dsimp only
    rw [(pathEquiv X _).apply_symm_apply,(pathEquiv X _).apply_symm_apply]
    let H : (Σ i, Fin (m i))→X := fun s => pathEquiv X (m s.1) (w s.1) s.2
    change H (e (e.symm ⟨i,j⟩)) = H ⟨i,j⟩
    rw [e.apply_symm_apply]

theorem mass_map_equiv {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (e : X≃Y) (y : Y) :
    (mapLaw P e).mass y = P.mass (e.symm y) := by
  change (∑ x, if e x=y then P.mass x else 0) = _
  have he (x : X) : e x=y ↔ x=e.symm y := by
    constructor
    · intro h; rw [← h,e.symm_apply_apply]
    · rintro rfl; exact e.apply_symm_apply y
  rw [sum_eq_single (e.symm y)]
  · simp [e.apply_symm_apply]
  · intro x _ hx
    exact ite_eq_right (fun h => hx ((he x).mp h))
  · simp

theorem reshape_constantTape {I X : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (P : FiniteLaw X) {M : ℕ} (m : I→ℕ)
    (e : Fin M ≃ Σ i, Fin (m i)) :
    mapLaw (constantTape P M) (reshape m e) =
      depPiLaw (fun i => constantTape P (m i)) := by
  apply eqLaw_of_mass
  funext w
  rw [mass_map_equiv,constantTape_mass_prod]
  change (∏ j, P.mass (pathEquiv X M ((reshape m e).symm w) j)) =
    ∏ i, (constantTape P (m i)).mass (w i)
  simp_rw [constantTape_mass_prod]
  let H : (Σ i, Fin (m i))→ℝ := fun s => P.mass (pathEquiv X (m s.1) (w s.1) s.2)
  change (∏ j, P.mass (pathEquiv X M ((reshape m e).symm w) j)) =
    ∏ i, ∏ j, H ⟨i,j⟩
  rw [← Fintype.prod_sigma H]
  apply Fintype.prod_equiv e
  intro j
  simp [reshape,H]

/-- The canonical color grouping of an arbitrary ordered queried batch. -/
def colorBuckets {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ} (color : Fin M→I) :
    Fin M ≃ Σ i, Fin (Fintype.card {j : Fin M // color j=i}) :=
  (Equiv.sigmaFiberEquiv color).symm.trans
    (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _))

theorem colorBuckets_correct {I : Type*} [Fintype I] [DecidableEq I] {M : ℕ} (color : Fin M→I)
    (j : Fin M) : (colorBuckets color j).1 = color j := by
  rfl

#print axioms hsq_le_twice_eventTV
#print axioms reshape_constantTape
#print axioms colorBuckets_correct
end
end JSP960.CriticalQuery.Predictable
