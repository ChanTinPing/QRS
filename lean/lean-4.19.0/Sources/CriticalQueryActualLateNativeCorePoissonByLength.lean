module

public import CriticalQueryColorPoissonization
@[expose] public section

/-! The catalogue counts have different physical intensities. Exact
finite Poisson addition pools all coordinates of one length, without
any loss proportional to the number of physical core embeddings. -/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable
open scoped Classical
noncomputable section

def inhomogeneousPoissonTape (W : ℕ) : (m : ℕ)→(a : Fin m→ℝ)→
    (∀ i,0≤a i)→FiniteLaw (Path (Option (Fin (W+2))) m)
  | 0,_,_ => nilLaw
  | m+1,a,ha =>
    join (window (a 0) (ha 0) (W+2))
      (fun _=>inhomogeneousPoissonTape W m (a ∘ Fin.succ) (fun i=>ha i.succ))

theorem inhomogeneous_poisson_countFold (W m : ℕ) (a : Fin m→ℝ) (ha : ∀i,0≤a i) :
    mapLaw (inhomogeneousPoissonTape W m a ha) (countFold W m)=
      window (∑ i,a i) (sum_nonneg (fun i _=>ha i)) (W+2) := by
  induction m with
  | zero =>
    simp only [Fintype.sum_empty,window_zero]
    apply eqLaw_of_mass
    funext y
    change (∑ a : PUnit,if some (0 : Fin (W+2))=y then (1:ℝ) else 0)=_
    simp [dummy,eq_comm]
  | succ m ih =>
    change mapLaw (join (window (a 0) (ha 0) (W+2))
      (fun _=>inhomogeneousPoissonTape W m (a ∘ Fin.succ) (fun i=>ha i.succ)))
      (fun w=>addWindow (w.1,countFold W m w.2))=_
    rw [independent_right_map,ih,window_add_law]
    congr 1
    exact (Fin.sum_univ_succ a).symm

theorem inhomogeneous_poisson_length_aggregation {L : Type*} [Fintype L] [DecidableEq L]
    (W : ℕ) (m : L→ℕ) (a : ∀ l,Fin (m l)→ℝ) (ha : ∀ l i,0≤a l i) :
    mapLaw (depPiLaw (fun l=>inhomogeneousPoissonTape W (m l) (a l) (ha l))) (outputColors m W)=
      poiColors (fun l=>∑ i,a l i) (fun l=>sum_nonneg (fun i _=>ha l i)) W := by
  apply eqLaw_of_mass
  funext y
  change (mapLaw (depPiLaw (fun l=>inhomogeneousPoissonTape W (m l) (a l) (ha l)))
    (fun x l=>countFold W (m l) (x l))).mass y=_
  rw [mass_depPiMap]
  change (∏ l,(mapLaw (inhomogeneousPoissonTape W (m l) (a l) (ha l))
    (countFold W (m l))).mass (y l))=_
  simp_rw [inhomogeneous_poisson_countFold]
  rfl

#print axioms inhomogeneous_poisson_length_aggregation
end
end JSP960.CriticalQuery.Poissonization

