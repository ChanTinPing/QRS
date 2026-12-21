module

public import Response.Regular.GroupedNet
@[expose] public section

open Finset Equiv Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular
variable {E V C : Type} {d : ℕ} [Fintype C] [LinearOrder C] [DecidableEq V]

def switchSlots (φ : E × Bool ≃ V × Fin d) (a b : V × Fin d) :=
  (φ.trans (Equiv.swap a b)).trans φ.symm

theorem switched (φ : E × Bool ≃ V × Fin d) (σ : Perm (E × Bool)) (a b : V × Fin d) :
    (groupedNet φ (switchSlots φ a b * σ)).rev =
    Equiv.swap a b ∘ (groupedNet φ σ).rev ∘ Equiv.swap a b := by
  funext w
  have e (z) : (switchSlots φ a b * σ).symm z = σ.symm (φ.symm (Equiv.swap a b (φ z))) := rfl
  have q (z) : (switchSlots φ a b * σ) z = φ.symm (Equiv.swap a b (φ (σ z))) := rfl
  simp only [groupedNet,e,q,Function.comp_apply,Equiv.apply_symm_apply]

theorem switching_preserves {φ : E × Bool ≃ V × Fin (d+1)} {σ : Perm (E × Bool)}
    {x : StarTape V C (d+1)} (g : pairedTape φ σ x)
    {a b : V × Fin (d+1)} (same : tapePort x a = tapePort x b) :
    pairedTape φ (switchSlots φ a b * σ) x := by
  have fix (w) : tapePort x (Equiv.swap a b w) = tapePort x w := by
    by_cases l : w = a
    · simpa [l] using same.symm
    by_cases r : w = b
    · simpa [r] using same
    rw [Equiv.swap_apply_of_ne_of_ne l r]
  rw [tape_reverse] at g ⊢
  intro w
  rw [switched,Function.comp_apply,Function.comp_apply,fix,g,fix]

abbrev TapeOutcome (E V C : Type) (d : ℕ) :=
  Perm (E × Bool) × StarTape V C (d+1)

def tapeNet (φ : E × Bool ≃ V × Fin (d+1)) (o : TapeOutcome E V C d) :=
  groupedNet φ o.1

def tapeOut (o : TapeOutcome E V C d) := outTape o.2
def tapeCentre (o : TapeOutcome E V C d) := centreTape o.2

def outcomes [Fintype E] [DecidableEq E] [Fintype V]
    (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1))) :=
  univ.filter fun o : TapeOutcome E V C d => o.2 ∈ A ∧ pairedTape φ o.1 o.2

def idSocket (_ : TapeOutcome E V C d) := Equiv.refl (V × Fin (d+1))

variable [Fintype E] [DecidableEq E] [Fintype V]
    (φ : E × Bool ≃ V × Fin (d+1)) (A : Finset (StarTape V C (d+1)))

theorem tape_member (o : TapeOutcome E V C d) (x : StarTape V C (d+1)) :
    o ∈ tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x ↔
    o.2 = x ∧ x ∈ A ∧ pairedTape φ o.1 x := by
  simp only [tapeClass,outcomes,mem_filter,mem_univ,true_and]
  change (o.2 ∈ A ∧ inTape (groupedNet φ o.1) (outTape o.2) = o.2) ∧
    inTape (groupedNet φ o.1) (outTape o.2) = x ↔ _
  constructor
  · rintro ⟨⟨m,p⟩,e⟩
    have g := p.symm.trans e
    rw [← g]
    exact ⟨rfl,m,p⟩
  · rintro ⟨rfl,m,p⟩
    exact ⟨⟨m,p⟩,p⟩

theorem tape_switch_invariant (x : StarTape V C (d+1)) (w : StarTape V C (d+1) → ℝ) :
    SwitchInvariant (tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x)
      (fun o => w o.2) (namedReversal (tapeNet φ) idSocket) (tapePort x) := by
  intro a b same P
  let f : TapeOutcome E V C d → TapeOutcome E V C d :=
    fun o => (switchSlots φ a b * o.1,o.2)
  have invol : Function.Involutive f := by
    intro o
    refine Prod.ext (Equiv.ext fun z => ?_) rfl
    simp only [f,Equiv.Perm.mul_apply,switchSlots,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.swap_apply_self,Equiv.symm_apply_apply]
  let t := tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x
  have into (o) (h : o ∈ t) : f o ∈ t := by
    obtain ⟨e,m,p⟩ := (tape_member φ A o x).mp h
    exact (tape_member φ A _ _).mpr ⟨e,m,switching_preserves p same⟩
  symm
  refine sum_bij (fun o _ => f o) into (fun _ _ _ _ e => invol.injective e)
    (fun o h => ⟨f o,into _ h,invol o⟩) ?_
  intro o _
  have e : namedReversal (tapeNet φ) idSocket (f o) =
      Equiv.swap a b ∘ namedReversal (tapeNet φ) idSocket o ∘ Equiv.swap a b :=
    switched φ o.1 a b
  simp only [e]
  rfl

end Response.Regular
