module

public import CriticalQueryReferenceActionClipped
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J]

/-- Once the decoded state has crossed the physical guard, use an
absorbing stop instead of interpreting padding as another root. -/
theorem referenceAction_latch_agrees
    (R : Finset V) (g : ℕ×ℕ→Prop) (W i : ℕ)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J) (x : Finset V→Bool) :
    let G := fun s : RefFIFOState V => g (referenceActionCoordinates s)
    let p := referenceActionCoordinates (referenceActionState R G x i)
    let d := referenceLatchedCoordinates g (referenceGraphHistory (referenceActionOut R G W bin) i x)
    (g p↔g d) ∧ (g p→p=d) := by
  classical
  induction i with
  | zero => exact ⟨Iff.rfl,fun _=>rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    let G := fun s : RefFIFOState V => g (referenceActionCoordinates s)
    let s := referenceActionState R G x i
    let p := referenceActionCoordinates s
    let p' := referenceActionCoordinates (referenceActionState R G x (i+1))
    let h := referenceGraphHistory (referenceActionOut R G W bin) i x
    let d := referenceLatchedCoordinates g h
    let o := referenceActionOut R G W bin i x
    let d' := referenceLatchedCoordinates g (o::h)
    change (g p↔g d) ∧ (g p→p=d) at ih
    change (g p'↔g d') ∧ (g p'→p'=d')
    by_cases hp : g p
    · have hd := ih.1.mp hp
      have hpD := ih.2 hp
      have hR : G s ∧ s.processed.card<R.card := by
        refine ⟨hp,?_⟩
        have H := (hg p hp).2
        have E := (referenceActionState_clean R G x i).card_known
        change s.found.card=s.processed.card+s.queue.length at E
        change s.found.card-s.queue.length<R.card at H
        omega
      cases hQ : s.queue with
      | nil =>
        have hO : o=none := by
          change referenceActionKnownOut R G W bin s x=_
          simp [referenceActionKnownOut,hR,hQ]
        have hP : p'=(1,s.found.card+1) :=
          referenceAction_root_coordinates R G x i hR hQ
        have hD : d'=(1,s.found.card+1) := by
          simp only [d',hO,referenceLatchedCoordinates]
          change (if g d then (1,d.2+1) else d)=_
          rw [ite_eq_left hd,←hpD]
          rfl
        rw [hP,hD]
        exact ⟨Iff.rfl,fun _=>rfl⟩
      | cons v L =>
        let b := ((R\s.found).filter (fun u=>x {v,u}=true)).card
        have hP : p'=(s.queue.length-1+b,s.found.card+b) :=
          referenceAction_pop_coordinates R G x i hR v L hQ
        by_cases hB : b≤W+2
        · obtain ⟨a,hO,hC⟩ := referenceActionOut_exact_birth_count R G W bin x i hR v L hQ hB
          change o=some a at hO
          change visibleBirthCount a=b at hC
          have hD : d'=(s.queue.length-1+b,s.found.card+b) := by
            simp only [d',hO,referenceLatchedCoordinates]
            change (if g d then (d.1-1+visibleBirthCount a,d.2+visibleBirthCount a) else d)=_
            rw [ite_eq_left hd,←hpD,hC]
            rfl
          rw [hP,hD]
          exact ⟨Iff.rfl,fun _=>rfl⟩
        · obtain ⟨a,hO,hC⟩ := referenceActionOut_clipped_birth_count R G W bin x i hR v L hQ
          change o=some a at hO
          change min (W+2) b≤visibleBirthCount a at hC
          rw [Nat.min_eq_left (by omega)] at hC
          have hNP : ¬g p' := by
            intro H
            have := (hg p' H).1
            rw [hP] at this
            change s.queue.length-1+b≤W at this
            omega
          have hND : ¬g d' := by
            change ¬g (referenceLatchedCoordinates g (o::h))
            rw [hO]
            apply referenceLatchedCoordinates_inactive_of_width g (fun z hz=>(hg z hz).1)
            change W<d.1-1+visibleBirthCount a
            omega
          exact ⟨⟨fun H=>(hNP H).elim,fun H=>(hND H).elim⟩,fun H=>(hNP H).elim⟩
    · have hd := fun H=>hp (ih.1.mpr H)
      have hS : referenceActionState R G x (i+1)=s :=
        referenceActionState_freeze R G x i (fun H=>hp H.1)
      have hP : p'=p := congrArg referenceActionCoordinates hS
      have hD : d'=d := by
        simp only [d',referenceLatchedCoordinates]
        exact ite_eq_right hd
      rw [hP,hD]
      exact ih

end
end JSP960.CriticalQuery.Reference
