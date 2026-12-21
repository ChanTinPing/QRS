module

public import TrueFourCycleEffectivePathExpansion
@[expose] public section

/-! Factor the current resource from a finite one-child named
recursion. Comparison is uniform on the finite required horizon
set, not on every real cutoff against a fixed priority tape. -/
namespace JSP960.TrueFourCycle

set_option maxHeartbeats 6500000 in
theorem finite_named_port_recursion_equals_effective_path
    (steps : List EffectivePathStep) (H : Set ℝ)
    (eval alive : ℕ→ℝ→Bool) (hRoot : ℝ)
    (hLast : ∀ t∈H,eval steps.length t=alive steps.length t)
    (hMark : ∀ i : Fin steps.length,(steps.get i).mark∈H)
    (hStep : ∀ (i : Fin steps.length) (t : ℝ), t ∈ H →
      eval i.val t=(alive i.val t &&
        !(decide ((steps.get i).mark<t) && eval (i.val+1) (steps.get i).mark)))
    (hNext : ∀ (i : Fin steps.length) (t : ℝ), t ∈ H →alive (i.val+1) t=
      decide (t<(steps.get i).nextDeath ∧ t<(steps.get i).sideDeath))
    (hCurrent : ∀ t∈H,alive 0 t=decide (t<hRoot)) :
    ∀ t∈H,eval 0 t=effectivePathEndpoint hRoot steps t := by
  classical
  have go (xs : List EffectivePathStep) (f a : ℕ→ℝ→Bool)
      (hEnd : ∀ t∈H,f xs.length t=a xs.length t)
      (hU : ∀ i : Fin xs.length,(xs.get i).mark∈H)
      (hR : ∀ (i : Fin xs.length) (t : ℝ), t ∈ H →
        f i.val t=(a i.val t && !(decide ((xs.get i).mark<t) && f (i.val+1) (xs.get i).mark)))
      (hD : ∀ (i : Fin xs.length) (t : ℝ), t ∈ H →a (i.val+1) t=
        decide (t<(xs.get i).nextDeath ∧ t<(xs.get i).sideDeath)) :
      ∀ t∈H,f 0 t=(a 0 t && normalizedEffectivePath xs t) := by
    induction xs generalizing f a with
    | nil =>
      intro t ht
      simpa [normalizedEffectivePath] using hEnd t ht
    | cons s ss ih =>
      intro t ht
      let f' (j : ℕ) := f (j+1)
      let a' (j : ℕ) := a (j+1)
      have hTail := ih f' a'
        (fun t h=>by simpa [f',a'] using hEnd t h)
        (fun i=>by
          have hi := hU (Fin.succ i)
          simpa using hi)
        (fun i t ht=>by
          have hi := hR (Fin.succ i) t ht
          simpa [f',a',Nat.add_assoc] using hi)
        (fun i t ht=>by
          have hi := hD (Fin.succ i) t ht
          simpa [a',Nat.add_assoc] using hi)
      let head : Fin (s::ss).length := ⟨0,by simp⟩
      have hs : s.mark∈H := hU head
      have hFx : f 1 s.mark=(a 1 s.mark && normalizedEffectivePath ss s.mark) :=
        hTail s.mark hs
      have hAx : a 1 s.mark=decide (s.mark<s.nextDeath ∧ s.mark<s.sideDeath) :=
        hD head s.mark hs
      have hFx' : f 0 t=(a 0 t && !(decide (s.mark<t) && f 1 s.mark)) := hR head t ht
      rw [hFx',hFx,hAx,normalizedEffectivePath,EffectivePathStep.eligible]
      simp only [Bool.and_assoc,Bool.decide_and]
  intro t ht
  rw [go steps eval alive hLast hMark hStep hNext t ht,hCurrent t ht]
  rfl

end JSP960.TrueFourCycle
