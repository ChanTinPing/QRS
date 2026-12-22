module

public import CriticalQueryActualLateNativeCyclicPGWCanonical
@[expose] public section

namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable Reference FixedSample
open scoped Classical
noncomputable section

/-- Exact pushforward of a Poisson window to any smaller window, including
the genuine probability of overflow. -/
def nativePoissonShrink (s r : ℕ) (a : Option (Fin r)) : Option (Fin s) :=
  a.bind (fun x=>if hx : x.val<s then some ⟨x.val,hx⟩ else none)

theorem native_poisson_shrink_some_fibre {s r : ℕ} (hs : s≤r) (a : Fin s) :
    (fun z=>nativePoissonShrink s r z=some a)=
      (fun z=>z=some (Fin.castLE hs a)) := by
  funext z
  apply propext
  cases z with
  | none => simp [nativePoissonShrink]
  | some x =>
    by_cases hx : x.val<s
    · simp only [nativePoissonShrink,Option.bind,dite_eq_left hx,Option.some.injEq]
      constructor
      · intro h
        exact Fin.ext (congrArg (fun i : Fin s=>i.val) h)
      · intro h
        exact Fin.ext (congrArg (fun i : Fin r=>i.val) h)
    · have hh : x≠Fin.castLE hs a := by
        intro h
        apply hx
        rw [h]
        exact a.isLt
      simp [nativePoissonShrink,hx,hh]

theorem native_poisson_shrink_law {s r : ℕ} (hs : s≤r) (q : ℝ) (hq : 0≤q) :
    mapLaw (window q hq r) (nativePoissonShrink s r)=window q hq s := by
  apply eqLaw_of_mass
  let P := mapLaw (window q hq r) (nativePoissonShrink s r)
  let Q := window q hq s
  have h (i : Fin s) : P.mass (some i)=Q.mass (some i) := by
    unfold P
    rw [forest_planted_map_mass_event,native_poisson_shrink_some_fibre hs i,
      native_eventProb_atom_mass]
    rfl
  have hp := P.total
  have hq' := Q.total
  rw [Fintype.sum_option] at hp hq'
  simp only [h] at hp
  funext i
  cases i with
  | none => exact add_right_cancel (hp.trans hq'.symm)
  | some i => exact h i

theorem native_poisson_shrink_independent {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {s r : ℕ} (hs : s≤r) (q : Ω→ℝ) (hq : ∀ω,0≤q ω) :
    mapLaw (piLaw (fun ω=>window (q ω) (hq ω) r))
      (fun z ω=>nativePoissonShrink s r (z ω))=
    piLaw (fun ω=>window (q ω) (hq ω) s) := by
  apply eqLaw_of_mass
  funext z
  change (mapLaw (depPiLaw (fun ω=>window (q ω) (hq ω) r))
      (fun z ω=>nativePoissonShrink s r (z ω))).mass z=_
  rw [mass_depPiMap]
  simp_rw [native_poisson_shrink_law hs]
  rfl

#print axioms native_poisson_shrink_law
#print axioms native_poisson_shrink_independent
end
end JSP960.CriticalQuery.Poissonization

