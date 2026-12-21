module

public import Response.Regular.PrescribedPairs
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Regular
variable {W I A Ω : Type} [DecidableEq W] [Fintype W] [Fintype A] [DecidableEq A]

theorem oriented_pairs {t : Finset Ω} {μ : Ω → ℝ} {r : Ω → W → W}
    {c : W → A × A} {x : W → A}
    (inv : SwitchInvariant t μ r c) (nn : ∀ ω ∈ t, 0 ≤ μ ω)
    (turn : ∀ ω ∈ t, Function.Involutive (r ω))
    (ce : ∀ ω ∈ t, ∀ w, c w = (x w,x (r ω w)))
    {Q : ℝ} (hq : 0 ≤ Q) (floor : ∀ w, (c w).1 ≠ (c w).2 →
      exp 1 ≤ Q * colourSize c (c w))
    [Fintype I] (e : I × Bool → W) (inj : Function.Injective e)
    (diff : ∀ i, x (e (i,false)) ≠ x (e (i,true))) :
    eventWeight t μ (fun ω => ∀ i, r ω (e (i,false)) = e (i,true)) ≤
      (∑ ω ∈ t, μ ω) * Q^Fintype.card I := by
  let f := Fintype.equivFin A
  let dir := fun i => decide (f (x (e (i,true))) < f (x (e (i,false))))
  let L := fun i => e (i,dir i)
  let R := fun i => e (i,!(dir i))
  have lr (i) : f (x (L i)) < f (x (R i)) := by
    rcases lt_or_gt_of_ne (f.injective.ne (diff i)) with l|l
    · simpa [L,R,dir,l.not_gt] using l
    · simpa [L,R,dir,l] using l
  let P := fun ω => ∀ i, r ω (e (i,false)) = e (i,true)
  have pair (ω) (hω : ω ∈ t) (p : P ω) (i) : r ω (L i) = R i := by
    unfold L R
    cases dir i
    · exact p i
    · exact (congrArg (r ω) (p i).symm).trans (turn ω hω _)
  by_cases z : ∃ ω ∈ t, P ω
  swap
  · rw [event_empty z]
    exact mul_nonneg (sum_nonneg nn) (pow_nonneg hq _)
  obtain ⟨ω,hω,p⟩ := z
  have ll (i) : c (L i) = (x (L i),x (R i)) := by rw [ce ω hω,pair ω hω p]
  have rr (i) : c (R i) = (x (R i),x (L i)) := by
    rw [ce ω hω,← pair ω hω p i,turn ω hω (L i)]
  have sep (i j) : c (L i) ≠ c (R j) := by
    rw [ll,rr]
    intro g
    have l := lr i
    rw [Prod.mk.inj g |>.1,Prod.mk.inj g |>.2] at l
    exact l.not_ge (lr j).le
  have floor' (i) : exp 1 ≤ Q * colourSize c (c (R i)) :=
    floor _ (by rw [rr]; exact fun h => (lr i).ne' (congrArg f h))
  have h := prescribed_pairs inv nn (y:=R)
    (fun i j g => congrArg Prod.fst (inj g)) sep hq floor' univ
  rw [card_univ] at h
  exact (event_mono nn (fun σ hσ a i _ => pair σ hσ a i)).trans h

end Response.Regular
