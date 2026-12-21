module

public import Response.ERLower.SlotMix
public import Response.ERLower.NumEffect
@[expose] public section

/-! Actual calibrated numerator of the independent cavity experiment,
with a sector cut made on the array of priors. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {D X : Type} [Fintype D] [Fintype X] {k n : ℕ}

def inputDefect (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) :=
  avg u (fun d => avg (v d) (fun x => normChange (p x) (q d)))

def headPrice (B t w : ℝ) (k : ℕ) := 2*(2*t+3*(k:ℝ)^3*w)+2*B*(k:ℝ)*t

theorem sector_numerator (u : Probe.Law D) (v : D → Probe.Law X)
    (q : D → Letter k) (p : X → Letter k) (hq : ∀ d, meanLetter (v d) p = q d)
    (good : (Fin (n+1) → D) → Prop) {B t w : ℝ} (hB : 0≤B) (hw : 0≤w)
    (hgood : ∀ d,good d → (∑ a,(normalizedLetter (word q d) a)^2) ≤ B)
    (ht : ∀ a, avg (iid (mixedLaw u v) (Fin n)) (fun x => (Channel.A (word p x) a)^2) ≤ t)
    (hs : ∀ a b,a≠b → avg (iid (mixedLaw u v) (Fin n)) (fun x => (Both (word p x) a b)^2) ≤ w) :
    avg (iid u (Fin (n+1))) (fun d => if good d then
      avg (tensor (fun i => v (d i))) (fun x => numeratorEnergy (word p x) (word q d)) else 0) ≤
    ((n:ℝ)+1)*headPrice B t w k * inputDefect u v q p := by
  let g := fun (i : Fin (n+1)) (d : Fin (n+1) → D) => if good d then
    avg (tensor (fun j => v (d j))) (fun x => avg (v (d i)) (fun y =>
      numeratorMove (word p x) (word p (Function.update x i y)) (word q d))) else 0
  let C := headPrice B t w k
  have hg (i : Fin (n+1)) : avg (iid u (Fin (n+1))) (g i) ≤ 2*C*inputDefect u v q p := by
    have hpoint (d : Fin (n+1) → D) : g i d ≤
        avg (tensor (fun j => v (d j))) (fun x => avg (v (d i)) (fun y =>
          chargedMove B (p (x i)::word p (x ∘ i.succAbove)) (p y::word p (x ∘ i.succAbove)))) := by
      unfold g
      split
      · rename_i hh
        apply Probe.mono
        intro x
        apply Probe.mono
        intro y
        rw [numerator_move_at p x i y]
        exact numeratorMove_bound _ _ _ (hgood d hh)
      · exact Probe.nonneg _ (fun x => Probe.nonneg _ (fun y => charged_head_nonneg B hB _ _))
    refine (Probe.mono _ hpoint).trans ?_
    rw [averaged_slot_replacement u v i
      (fun x y xs => chargedMove B (p x::word p xs) (p y::word p xs))]
    have hA (d : D) (x y : X) :
        avg (iid (mixedLaw u v) (Fin n)) (fun xs => chargedMove B (p x::word p xs) (p y::word p xs)) ≤
          C*normChange (p x) (p y) := charged_head_average _ _ hw hB ht hs _ _
    refine (Probe.mono _ (fun d => Probe.mono _ (fun x => Probe.mono _ (fun y => hA d x y)))).trans ?_
    simp only [Probe.scale]
    have hF (d : D) :
        avg (v d) (fun x => avg (v d) (fun y => normChange (p x) (p y))) =
          2*avg (v d) (fun x => normChange (p x) (q d)) := by
      rw [same_prior_cost,hq]
    simp_rw [hF]
    unfold inputDefect
    rw [Probe.scale]
    ring_nf
    exact le_rfl
  have hfirst (d : Fin (n+1) → D) :
      (if good d then avg (tensor (fun i => v (d i))) (fun x => numeratorEnergy (word p x) (word q d)) else 0)
        ≤ (∑ i,g i d)/2 := by
    by_cases hh : good d
    · simpa [g,hh,word] using centered_energy_effect (fun i => v (d i)) p (q ∘ d) (fun i => hq (d i))
    · simp [g,hh]
  refine (Probe.mono _ hfirst).trans ?_
  simp only [div_eq_mul_inv,scale_right,avg_finite_sum]
  have H := sum_le_sum (s:=univ) (fun i _ => hg i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at H
  change (∑ i,avg (iid u (Fin (n+1))) (g i))*2⁻¹ ≤ ((n:ℝ)+1)*C*inputDefect u v q p
  linarith only [H]

end Response.ERLower

#print axioms Response.ERLower.sector_numerator
