module

public import CriticalQueryCanonicalIntegerLift
@[expose] public section

/-! The fine law on the genuine side of the reverse lift is precisely
the canonical sampled-graph FIFO law with a deterministic extra count
field. It has no newly randomized labels or independent pending bits. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def attachIntegerTag (W : ℕ) (z : Arrival (V:=V)) : IntegerAction W×Arrival (V:=V) :=
  (integerArrival W z,z)

theorem canonical_integer_kernel_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (h : List (IntegerAction W×Arrival (V:=V)))
    (z : IntegerAction W×Arrival (V:=V)) :
    (canonicalIntegerKernel G T W h).mass z =
      if attachIntegerTag W z.2=z then
        (arrivalLaw G (canonicalSchedule G T (h.map Prod.snd))).mass z.2 else 0 := by
  classical
  let P := arrivalLaw G (canonicalSchedule G T (h.map Prod.snd))
  change (∑ x,if attachIntegerTag W x=z then P.mass x else 0)=_
  rw [sum_eq_single z.2]
  · intro x _ hx
    rw [ite_eq_right]
    intro hE
    exact hx (congrArg Prod.snd hE)
  · simp

omit [Fintype V] [DecidableEq V] in
theorem integer_attached_path_snd (W : ℕ) (n : ℕ) (w : Path (Arrival (V:=V)) n) :
    mapPath Prod.snd n (mapPath (attachIntegerTag W) n w)=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨a,z⟩:=w
    simp only [mapPath,attachIntegerTag,ih z]
    rfl

theorem canonical_integer_path_mass (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) (h : List (IntegerAction W×Arrival (V:=V)))
    (w : Path (IntegerAction W×Arrival (V:=V)) n) :
    (pathLaw (canonicalIntegerKernel G T W) h n).mass w =
      if mapPath (attachIntegerTag W) n (mapPath Prod.snd n w)=w then
        (canonicalPathLaw G T n (h.map Prod.snd)).mass (mapPath Prod.snd n w) else 0 := by
  classical
  induction n generalizing h with
  | zero => cases w; rfl
  | succ n ih =>
    obtain ⟨a,z⟩:=w
    change (canonicalIntegerKernel G T W h).mass a * (pathLaw (canonicalIntegerKernel G T W) (a::h) n).mass z =
      if (attachIntegerTag W a.2,mapPath (attachIntegerTag W) n (mapPath Prod.snd n z))=(a,z)
      then (arrivalLaw G (canonicalSchedule G T (h.map Prod.snd))).mass a.2 *
        (canonicalPathLaw G T n (a.2::h.map Prod.snd)).mass (mapPath Prod.snd n z) else 0
    rw [canonical_integer_kernel_mass,ih]
    simp only [List.map_cons,Prod.mk.injEq]
    split <;> split <;> simp_all

theorem true_canonical_integer_lift_source_is_actual (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) (h : List (IntegerAction W×Arrival (V:=V))) :
    pathLaw (canonicalIntegerKernel G T W) h n=
      mapLaw (canonicalPathLaw G T n (h.map Prod.snd)) (mapPath (attachIntegerTag W) n) := by
  classical
  apply eqLaw_of_mass
  funext w
  rw [canonical_integer_path_mass]
  let P := canonicalPathLaw G T n (h.map Prod.snd)
  change _=(∑ t,if mapPath (attachIntegerTag W) n t=w then P.mass t else 0)
  rw [sum_eq_single (mapPath Prod.snd n w)]
  · intro t _ ht
    rw [ite_eq_right]
    intro e
    apply ht
    rw [←e,integer_attached_path_snd]
  · simp

#print axioms true_canonical_integer_lift_source_is_actual
end
end JSP960.CriticalQuery.FixedSample

