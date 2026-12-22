module

public import CriticalQueryLiftedGuardedDrive
public import CriticalQueryCanonicalIntegerPath
@[expose] public section

/-! A physically feasible reference-lift path has genuinely possible
canonical answers, atom by atom. This is a support comparison (for
reusing exact deterministic FIFO identities), not a probability transfer. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A Z : Type*} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
theorem outputLift_pos_implies_true (P : FiniteLaw (A×Z)) (Q : FiniteLaw A) (z0 : Z)
    (x : A×Z) (hp : 0<(mapLaw P Prod.fst).mass x.1)
    (hx : 0<(outputLift P Q z0).mass x) : 0<P.mass x := by
  have h := pos_of_mul_pos_right
    (show 0<Q.mass x.1*(fiberUpdate P z0 x.1).mass x.2 from hx) (Q.nonneg _)
  rw [fiberUpdate,dite_eq_right hp.ne'] at h
  exact (div_pos_iff_of_pos_right hp).mp (show 0<P.mass x/(mapLaw P Prod.fst).mass x.1 from h)

def LiftSupportAlong (K : List (A×Z)→FiniteLaw (A×Z)) :
    (n : ℕ)→List (A×Z)→Path (A×Z) n→Prop
  | 0,_,_ => True
  | n+1,h,w => 0<(mapLaw (K h) Prod.fst).mass w.1.1 ∧ LiftSupportAlong K n (w.1::h) w.2

omit [DecidableEq Z] in
theorem lift_positive_supported_path (K : List (A×Z)→FiniteLaw (A×Z))
    (L : List A→FiniteLaw A) (z0 : Z) (n : ℕ) (h : List (A×Z)) (w : Path (A×Z) n)
    (hf : LiftSupportAlong K n h w) (hw : 0<(pathLaw (liftPath K L z0) h n).mass w) :
    0<(pathLaw K h n).mass w := by
  induction n generalizing h with
  | zero => exact hw
  | succ n ih =>
    have hp := pos_of_mul_pos_left
      (show 0<(liftPath K L z0 h).mass w.1*(pathLaw (liftPath K L z0) (w.1::h) n).mass w.2 from hw)
      ((pathLaw (liftPath K L z0) (w.1::h) n).nonneg _)
    have hT := pos_of_mul_pos_right
      (show 0<(liftPath K L z0 h).mass w.1*(pathLaw (liftPath K L z0) (w.1::h) n).mass w.2 from hw)
      ((liftPath K L z0 h).nonneg _)
    exact mul_pos (outputLift_pos_implies_true (K h) _ _ _ hf.1 hp)
      (ih (w.1::h) w.2 hf.2 hT)

#print axioms lift_positive_supported_path
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem integer_feasible_count_positive
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (m : Fin (W+3))
    (hCap : (hostHits G x U).card≤W+2) (hmB : m.val≤(hostHits G x U).card)
    (hmk : m.val≤k) (hR : k-m.val≤(U\hostHits G x U).card) :
    0<(mapLaw (integerTaggedArrivalLaw G W (.pop x U k hk)) Prod.fst).mass (some m) := by
  let J := integerTaggedArrivalLaw G W (.pop x U k hk)
  change 0<(mapLaw J Prod.fst).mass (some m)
  by_contra hh
  have hz : (mapLaw J Prod.fst).mass (some m)=0 :=
    le_antisymm (le_of_not_gt hh) ((mapLaw J Prod.fst).nonneg _)
  have h := integer_child_fiber_physical G W x U k hk m hCap hmB hmk hR
  change fiberUpdate J none (some m)=_ at h
  rw [fiberUpdate,dite_eq_left hz] at h
  have hu : (dummy (none : Arrival (V:=V))).mass none=1 := by simp [dummy]
  rw [h] at hu
  exact zero_ne_one (by simpa only [mapLaw,pushMass,reduceCtorEq,ite_false,sum_const_zero] using hu)

theorem lifted_supported_arrival_is_canonical_positive
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W n : ℕ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (h : List (IntegerAction W×Arrival (V:=V))) (w : Path (IntegerAction W×Arrival (V:=V)) n)
    (hf : LiftSupportAlong (canonicalIntegerKernel G T W) n h w)
    (hw : 0<(pathLaw (liftPath (canonicalIntegerKernel G T W) L none) h n).mass w) :
    0<(canonicalPathLaw G T n (h.map Prod.snd)).mass (mapPath Prod.snd n w) := by
  have H := lift_positive_supported_path _ L none n h w hf hw
  rw [canonical_integer_path_mass] at H
  split at H
  · exact H
  · exact False.elim ((lt_irrefl (0:ℝ)) H)

#print axioms integer_feasible_count_positive
#print axioms lifted_supported_arrival_is_canonical_positive
end
end JSP960.CriticalQuery.FixedSample

