module

public import ERStageCost
public import Response.SATGraph.ShortOrder
@[expose] public section

/-! Compare the actual source and window observations by decoding the
visible data. Auxiliary symbols may depend on the input. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Readout (p : Probe.Law X) (q : Probe.Law Y) where
  I : Type
  J : Type
  bits : Fintype I
  side : Fintype J
  encode : X → I → Bool
  inj : Function.Injective encode
  extra : Y → Probe.Law J
  read : Y × J → X
  slope : ℝ
  price : ℝ
  nonneg : 0 ≤ slope
  close : letI := bits
          letI := side
          ShortOrder encode slope p (push (joint q extra) read) price

attribute [instance] Readout.bits Readout.side

variable {p : Probe.Law X} {q : Probe.Law Y}

def Readout.fee (D : Readout p q) :=
  log (Fintype.card D.J:ℝ) + D.price + Fintype.card D.I * exp (-D.slope)

theorem Readout.bound (D : Readout p q) : entropy p ≤ entropy q + D.fee := by
  have a := D.close.weaken D.nonneg D.inj
  have b := entropy_push_le (joint q D.extra) D.read
  have exists_input {U : Type} [Fintype U] (p : Probe.Law U) : Nonempty U := by
    by_contra! h
    have := p.total
    simp at this
  let : Nonempty D.J := exists_input (D.extra (Classical.choice (exists_input q)))
  have c := Probe.nonneg q (fun y => flatCost_nonneg (D.extra y))
  rw [chain] at b
  unfold flatCost at c
  rw [Response.SATGraph.avg_sub,avg_const] at c
  unfold fee
  linarith only [a,b,c]

variable (μ : Probe.Law X) {b h : ℕ} (P : Stages X b h)

abbrev Ordered (m b : ℕ) := (Fin b ↪ Fin m) × (Fin b → Bool)

def ticket (t : ℕ) (size : b ≤ t*b-h) :=
  letI : Nonempty (Ordered (t*b-h) b) :=
    ⟨⟨⟨Fin.castLE size, Fin.castLE_injective size⟩,fun _ => false⟩⟩
  joint (observed μ P t) (fun _ => joint μ (fun _ => uniform (Ordered (t*b-h) b)))

theorem ticket_entropy (t : ℕ) (size : b ≤ t*b-h) :
    entropy (ticket μ P t size) = entropy (observed μ P t) + entropy μ + singleMarks (t*b-h) b := by
  unfold ticket
  simp only [chain,avg_const,entropy_uniform,single_mark_volume _ _ size,add_assoc]

#print axioms Readout.bound
#print axioms ticket_entropy
end Response.ERLower.Macro
