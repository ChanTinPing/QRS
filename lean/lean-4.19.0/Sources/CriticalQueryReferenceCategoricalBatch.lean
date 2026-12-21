module

public import CriticalQueryReferenceCategoricalPoisson
public import CriticalQueryRealMarkedPoisson
public import CriticalQueryPoissonWindowHellinger
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {I X : Type*}

def referenceTranspose : (m : ℕ) → Path (I→X) m ≃ (I→Path X m)
  | 0 => ⟨fun _ _ => PUnit.unit,fun _ => PUnit.unit,by intro x; cases x; rfl,
      by intro x; funext i; cases x i; rfl⟩
  | m+1 =>
    let e := referenceTranspose m
    ⟨fun x i => (x.1 i,e x.2 i),fun y => (fun i => (y i).1,e.symm (fun i => (y i).2)),
      by
        intro x
        apply Prod.ext
        · rfl
        · exact e.symm_apply_apply x.2,
      by
        intro y
        funext i
        apply Prod.ext
        · rfl
        · exact congrFun (e.apply_symm_apply _) i⟩

variable [Fintype I] [DecidableEq I] [Fintype X]

theorem referenceTranspose_mass (P : I→FiniteLaw X) (m : ℕ) (w : Path (I→X) m) :
    (constantTape (piLaw P) m).mass w =
      (piLaw (fun i => constantTape (P i) m)).mass (referenceTranspose m w) := by
  induction m with
  | zero =>
    cases w
    simp [constantTape,piLaw,nilLaw,referenceTranspose]
  | succ m ih =>
    change ((piLaw P).mass w.1)*((constantTape (piLaw P) m).mass w.2) =
      ∏ i,(P i).mass (w.1 i) * (constantTape (P i) m).mass (referenceTranspose m w.2 i)
    rw [prod_mul_distrib,ih,piLaw,piLaw]

theorem referenceTranspose_push (P : I→FiniteLaw X) (m : ℕ) [DecidableEq (I→Path X m)] :
    mapLaw (constantTape (piLaw P) m) (referenceTranspose m) =
      piLaw (fun i => constantTape (P i) m) := by
  apply eqLaw_of_mass
  funext y
  rw [mass_map_equiv,referenceTranspose_mass,(referenceTranspose m).apply_symm_apply]

def referenceMarkedBatch (W m : ℕ) (w : Path (I→Option (Fin (W+2))) m) :
    I→Option (Fin (W+2)) := fun i => countFold W m (referenceTranspose m w i)

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem referenceMarkedBatch_poi [Fintype I] [DecidableEq I] (a : I→ℝ)
    (ha : ∀ j,0≤a j) (W m : ℕ) :
    mapLaw (constantTape (poiColors a ha W) m) (referenceMarkedBatch W m) =
      poiColors (fun j => (m:ℝ)*a j) (fun j => mul_nonneg (Nat.cast_nonneg _) (ha j)) W := by
  classical
  change mapLaw (constantTape (poiColors a ha W) m)
    ((fun y i => countFold W m (y i)) ∘ referenceTranspose m)=_
  rw [←map_comp_law,show poiColors a ha W=piLaw (fun i => window (a i) (ha i) (W+2)) from rfl,
    referenceTranspose_push]
  apply eqLaw_of_mass
  funext y
  rw [mass_piMap]
  change (∏ i,(mapLaw (constantTape (window (a i) (ha i) (W+2)) m) (countFold W m)).mass (y i))=_
  simp_rw [poisson_countFold]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem reference_const_tape_hsq (P Q : FiniteLaw X) (m : ℕ) :
    hsq (constantTape P m) (constantTape Q m) ≤ (m:ℝ)*hsq P Q := by
  have hEq (R : FiniteLaw X) (m : ℕ) : constantTape R m=productLaw m (fun _ => R) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [constantTape,productLaw,ih]
  rw [hEq P,hEq Q]
  exact (hsq_productLaw_le m (fun _ => P) (fun _ => Q)).trans_eq (by simp [nsmul_eq_mul])

omit [Fintype X] in
/-- Each genuinely independent candidate row site pays one q². The color
counts are clipped *after* aggregation, so all overflow atoms have a
single common map, and there is no number-of-colors loss. -/
theorem referenceCategorical_batch_hsq
    (a : I→ℝ) (ha : ∀ i,0≤a i) (hA : (∑ i,a i)≤1) (W m : ℕ) :
    hsq (mapLaw (constantTape (mapLaw (referenceCategorical a ha hA) (referenceOneSite W)) m)
      (referenceMarkedBatch W m))
      (poiColors (fun j => (m:ℝ)*a j) (fun j => mul_nonneg (Nat.cast_nonneg _) (ha j)) W)
      ≤ (m:ℝ)*(∑ i,a i)^2 := by
  classical
  rw [←referenceMarkedBatch_poi a ha W m]
  apply (hsq_mapLaw _ _ _).trans
  apply (reference_const_tape_hsq _ _ _).trans
  exact mul_le_mul_of_nonneg_left (referenceCategorical_site_hsq a ha hA W) (Nat.cast_nonneg _)

end
end JSP960.CriticalQuery.Reference
