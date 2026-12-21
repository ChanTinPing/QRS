module

public import CriticalQueryPhysicalOrderedAtom
public import CriticalQueryTrueRankHits
@[expose] public section

/-! Uniform injections and chronological physical draws are literally
the same ordered-batch law. Exact old-surplus endpoints can therefore
use the existing single/two distinct rank rate formulas. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ordered_admissible_coordinatewise (B : Finset V) (m : ℕ) (w : Path (Option V) m) :
    orderedDrawAdmissible B m w ↔
      (∀ i : Fin m,∃ z∈B,pathEquiv (Option V) m w i=some z) ∧
        Function.Injective (pathEquiv (Option V) m w) := by
  induction m generalizing B with
  | zero =>
    constructor
    · intro _
      exact ⟨fun i=>i.elim0,fun i=>i.elim0⟩
    · exact fun _=>True.intro
  | succ m ih =>
    obtain ⟨a,z⟩:=w
    cases a with
    | none =>
      constructor
      · exact False.elim
      · intro h
        obtain ⟨y,hy,he⟩:=h.1 0
        change (none : Option V)=some y at he
        cases he
    | some x =>
      let g := pathEquiv (Option V) m z
      have h0 : pathEquiv (Option V) (m+1) (some x,z) 0=some x := rfl
      have hs (i : Fin m) : pathEquiv (Option V) (m+1) (some x,z) i.succ=g i := rfl
      constructor
      · intro h
        obtain ⟨hx,hTail⟩:=h
        obtain ⟨hV,hInj⟩:=(ih _ z).mp hTail
        constructor
        · intro i
          refine Fin.cases ⟨x,hx,h0⟩ (fun j=>?_) i
          obtain ⟨y,hy,hY⟩:=hV j
          exact ⟨y,(mem_erase.mp hy).2,(hs j).trans hY⟩
        · intro i j hEq
          refine Fin.cases ?_ (fun i h=>?_) i hEq
          · intro h
            refine Fin.cases (fun _=>rfl) (fun j hh=>?_) j h
            rw [h0,hs] at hh
            obtain ⟨y,hy,hY⟩:=hV j
            have he : x=y := Option.some.inj (hh.trans hY)
            exact ((mem_erase.mp hy).1 he.symm).elim
          · refine Fin.cases ?_ (fun j hh=>?_ ) j h
            · intro hh
              rw [h0,hs] at hh
              obtain ⟨y,hy,hY⟩:=hV i
              exact ((mem_erase.mp hy).1 (Option.some.inj (hY.symm.trans hh))).elim
            · rw [hs,hs] at hh
              exact congrArg Fin.succ (hInj hh)
      · rintro ⟨hV,hInj⟩
        obtain ⟨y,hy,hY⟩:=hV 0
        rw [h0] at hY
        have hx : x∈B := (Option.some.inj hY).symm ▸ hy
        change x∈B ∧ orderedDrawAdmissible (B.erase x) m z
        refine ⟨hx,(ih _ z).mpr ⟨?_,?_⟩⟩
        · intro i
          obtain ⟨y,hy,hY⟩:=hV i.succ
          rw [hs] at hY
          have hNe : y≠x := by
            intro he
            have hC := hInj (show pathEquiv (Option V) (m+1) (some x,z) i.succ=
                pathEquiv (Option V) (m+1) (some x,z) 0 by rw [hs,h0,hY,he])
            exact Fin.succ_ne_zero _ hC
          exact ⟨y,mem_erase.mpr ⟨hNe,hy⟩,hY⟩
        · intro i j hEq
          apply Fin.succ_inj.mp
          apply hInj
          rw [hs,hs]
          exact hEq

def injectedRankTape (B : Finset V) (m : ℕ) (a : Fin m↪↥B) : Path (Option V) m :=
  (pathEquiv (Option V) m).symm (fun i=>some (a i).val)

omit [Fintype V] in
theorem injected_rank_tape_admissible (B : Finset V) (m : ℕ) (a : Fin m↪↥B) :
    orderedDrawAdmissible B m (injectedRankTape B m a) := by
  rw [ordered_admissible_coordinatewise]
  simp only [injectedRankTape,Equiv.apply_symm_apply]
  refine ⟨fun i=>⟨(a i).val,(a i).property,rfl⟩,?_⟩
  intro i j he
  exact a.injective (Subtype.ext (Option.some.inj he))

omit [Fintype V] [DecidableEq V] in
theorem injected_rank_tape_injective (B : Finset V) (m : ℕ) :
    Function.Injective (injectedRankTape B m) := by
  intro a b he
  ext i
  have h := congrFun (congrArg (pathEquiv (Option V) m) he) i
  simp only [injectedRankTape,Equiv.apply_symm_apply] at h
  exact Option.some.inj h

omit [Fintype V] in
theorem admissible_rank_tape_has_injection (B : Finset V) (m : ℕ) (w : Path (Option V) m)
    (h : orderedDrawAdmissible B m w) : ∃ a : Fin m↪↥B,injectedRankTape B m a=w := by
  classical
  obtain ⟨hValid,hInj⟩:=(ordered_admissible_coordinatewise B m w).mp h
  let f : Fin m→↥B := fun i=>⟨Classical.choose (hValid i),(Classical.choose_spec (hValid i)).1⟩
  have hEq (i : Fin m) : pathEquiv (Option V) m w i=some (f i).val := (Classical.choose_spec (hValid i)).2
  let a : Fin m↪↥B := ⟨f,fun i j he=>hInj (by rw [hEq,hEq,he])⟩
  refine ⟨a,(pathEquiv (Option V) m).injective ?_⟩
  funext i
  simp only [injectedRankTape,Equiv.apply_symm_apply]
  exact (hEq i).symm

#print axioms admissible_rank_tape_has_injection
end
end JSP960.CriticalQuery.FixedSample

