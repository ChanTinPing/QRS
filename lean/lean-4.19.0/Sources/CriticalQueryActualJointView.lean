module

public import CriticalQueryActualMarkedHellinger
public import CriticalQueryVisibleFIFO
@[expose] public section

/-!
# Enrich the actual path with visible outputs without changing its fine law
The error budgets were proved under the original retained-label path,
whereas Hellinger comparison wants a joint (visible output, fine label)
kernel. Copying a deterministic readout into the first coordinate
does not change any raw-path event probability, exactly.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]

def actualJointView (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (hs : List (A×Z)) : FiniteLaw (A×Z) :=
  let raw := hs.map Prod.snd
  mapLaw (K raw) (fun z=>(out raw z,z))

theorem pathMean_join_exact {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteLaw X) (R : X→FiniteLaw Y) (f : X×Y→ℝ) :
    pathMean (join p R) f=∑ x,p.mass x*pathMean (R x) (fun y=>f (x,y)) := by
  unfold pathMean
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _=>by simp [join,mul_assoc]

theorem actualJointView_one_coordinate (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (hs : List (A×Z)) (f : A→ℝ) :
    pathMean (mapLaw (actualJointView K out hs) Prod.fst) f =
      pathMean (K (hs.map Prod.snd)) (fun z=>f (out (hs.map Prod.snd) z)) := by
  rw [pathMean_mapLaw,actualJointView,pathMean_mapLaw]
  rfl

theorem actualJointView_raw_path (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (n : ℕ) (hs : List (A×Z)) (f : Path Z n→ℝ) :
    pathMean (pathLaw (actualJointView K out) hs n) (fun tr=>f (mapPath Prod.snd n tr)) =
      pathMean (pathLaw K (hs.map Prod.snd) n) f := by
  induction n generalizing hs with
  | zero =>
    change pathMean nilLaw (fun _ => f PUnit.unit) = pathMean nilLaw (fun x => f x)
    simp [nilLaw,pathMean]
    exact (Finset.sum_singleton _ _).symm
  | succ n ih =>
    rw [pathLaw,pathLaw]
    erw [pathMean_join_exact,pathMean_join_exact]
    have he (x : A×Z) :
        pathMean (pathLaw (actualJointView K out) (x::hs) n)
          (fun y=>f (mapPath Prod.snd (n+1) (x,y))) =
        pathMean (pathLaw K (x.2::hs.map Prod.snd) n) (fun y=>f (x.2,y)) := by
      exact ih (x::hs) (fun y=>f (x.2,y))
    simp only [he]
    change pathMean (actualJointView K out hs) (fun x=>pathMean
      (pathLaw K (x.2::hs.map Prod.snd) n) (fun y=>f (x.2,y))) = _
    rw [actualJointView,pathMean_mapLaw]
    rfl

theorem actualJointView_raw_event (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (n : ℕ) (hs : List (A×Z)) (e : Path Z n→Prop) :
    probability (pathLaw (actualJointView K out) hs n) (fun tr=>e (mapPath Prod.snd n tr)) =
      probability (pathLaw K (hs.map Prod.snd) n) e := by
  classical
  have hh := actualJointView_raw_path K out n hs (fun z=>if e z then (1:ℝ) else 0)
  simpa only [probability,pathMean,mul_ite,mul_one,mul_zero] using hh

#print axioms actualJointView_raw_event
end
end JSP960.CriticalQuery.Predictable
