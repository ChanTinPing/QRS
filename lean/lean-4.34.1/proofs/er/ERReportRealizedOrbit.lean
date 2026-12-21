module

public import ERReportOrbitRoom
public import Response.SATGraph.MacroMean
@[expose] public section

/-! Every non-clipped corrected reversal census is realized by a shorter
oriented request list of exactly the required length. The representative
choice is only an existence witness, not a change of the sampling law. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

private theorem vector_eq_count {X : Type} [DecidableEq X] (l : List X) (x : X) :
    vector l x = l.count x := by
  induction l with
  | nil => simp [vector]
  | cons a l ih =>
    change unit a x + vector l x = (a::l).count x
    rw [ih,List.count_cons]
    by_cases h : a = x <;> simp [unit,h,Nat.add_comm]

private theorem erase_complete {X : Type} [DecidableEq X] (xs off : List X)
    (enough : vector off ≤ vector xs) :
    ∃ ys : List X, vector ys = vector xs - vector off ∧ ys.length + off.length = xs.length := by
  induction off generalizing xs with
  | nil => exact ⟨xs,by funext y; simp [vector,Pi.sub_apply],by simp⟩
  | cons x off ih =>
    have hp : x ∈ xs := by
      apply List.count_pos_iff.mp
      have e := enough x
      simp only [vector_eq_count,List.count_cons,beq_self_eq_true,ite_true] at e
      omega
    have reduced : vector off ≤ vector (xs.erase x) := by
      intro y
      have e := enough y
      simp only [vector_eq_count] at *
      by_cases h : x = y
      · subst y
        rw [List.count_erase_self]
        simp at e
        omega
      · rw [List.count_erase_of_ne (Ne.symm h)]
        simpa [List.count_cons, h] using e
    obtain ⟨ys, h1, h2⟩ := ih (xs.erase x) reduced
    have len := List.length_erase_of_mem hp
    have pos : 0 < xs.length := List.length_pos_of_mem hp
    refine ⟨ys, ?_, ?_⟩
    · funext y
      have e := congrFun h1 y
      change vector ys y = vector (xs.erase x) y - vector off y at e
      rw [e]
      change vector (xs.erase x) y - vector off y = vector xs y - vector (x::off) y
      simp only [vector_eq_count]
      by_cases h : x = y
      · subst y
        rw [List.count_erase_self]
        simp [Nat.sub_sub,Nat.add_comm]
      · rw [List.count_erase_of_ne (Ne.symm h)]
        simp [h]
    · rw [List.length_cons]
      omega

variable {A : Type} [Fintype A] {rev : A → A} {n : ℕ}

omit [Fintype A] in
theorem corrected_census_realized (off : List (RequestOrbit rev))
    (r : Fin (n + off.length) → A)
    (enough : vector off ≤ vector (List.ofFn (orbitOf rev ∘ r))) :
    ∃ r' : Fin n → A, vector (List.ofFn (orbitOf rev ∘ r')) =
      vector (List.ofFn (orbitOf rev ∘ r)) - vector off := by
  obtain ⟨ys, hys, hlen⟩ := erase_complete (List.ofFn (orbitOf rev ∘ r)) off enough
  have he : ys.length = n := by simp only [List.length_ofFn] at hlen; omega
  let pick (o : RequestOrbit rev) : A := o.property.choose
  have picked (o : RequestOrbit rev) : orbitOf rev (pick o) = o := Subtype.ext o.property.choose_spec
  refine ⟨fun i => pick (ys.get (Fin.cast he.symm i)),?_⟩
  refine Eq.trans ?_ hys
  congr 1
  have ef : (fun i : Fin n => orbitOf rev (pick (ys.get (Fin.cast he.symm i)))) =
      fun i => ys.get (Fin.cast he.symm i) := funext (fun i => picked _)
  rw [Function.comp_def,ef]
  subst n
  simpa only [Fin.cast_refl,id_eq] using List.ofFn_get ys

omit [Fintype A] in
theorem corrected_census_realized_sub {m : ℕ} (off : List (RequestOrbit rev))
    (r : Fin m → A) (enough : vector off ≤ vector (List.ofFn (orbitOf rev ∘ r))) :
    ∃ r' : Fin (m-off.length) → A, vector (List.ofFn (orbitOf rev ∘ r')) =
      vector (List.ofFn (orbitOf rev ∘ r)) - vector off := by
  obtain ⟨ys, hys, hlen⟩ := erase_complete (List.ofFn (orbitOf rev ∘ r)) off enough
  let N := m - off.length
  have he : ys.length = N := by
    simp only [List.length_ofFn] at hlen
    dsimp [N]
    omega
  let pick (o : RequestOrbit rev) : A := o.property.choose
  have picked (o : RequestOrbit rev) : orbitOf rev (pick o) = o := Subtype.ext o.property.choose_spec
  suffices ∀ d : ℕ, ys.length = d → ∃ r' : Fin d → A,
    vector (List.ofFn (orbitOf rev ∘ r')) =
      vector (List.ofFn (orbitOf rev ∘ r)) - vector off from this N he
  intro d hd
  subst d
  refine ⟨fun i => pick (ys.get i),?_⟩
  refine Eq.trans ?_ hys
  congr 1
  have ef : (fun i : Fin ys.length => orbitOf rev (pick (ys.get i))) =
      fun i => ys.get i := funext (fun i => picked _)
  rw [Function.comp_def,ef,List.ofFn_get]

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.corrected_census_realized

#print axioms Response.ERLower.ReportFixed.corrected_census_realized_sub
