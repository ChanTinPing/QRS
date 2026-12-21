module

public import Response.ERLower.SingleMarkSym
public import Response.SATGraph.Suffix
public import Response.SATGraph.RepairCost
@[expose] public section

/-! The full and prefix guards pay only as reweightings of the same
actual latent source and the same physical kernel. Neither symmetry
nor a Markov property is asserted after an asymmetric guard. -/
open scoped Classical
open Real Finset Fintype Equiv Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.ERLower
open Response.SATGraph Pairing

variable {E W D : Type} [Fintype E] [Fintype W] [Fintype D] [DecidableEq D]

theorem two_guards (r : Probe.Law W) (F G : Query W) (K : W → Probe.Law E)
    (code : E → D → Bool) (hin : Function.Injective code) {c : ℝ} (hc : 0≤c) :
    Profile.entropy (mix (after r F) K) ≤ Profile.entropy (mix (after r G) K) +
       ((1-prob r F)+(1-prob r G))*(card D*c)+card D*exp (-c) := by
  have h₁ := ShortOrder.restrict (e:=code) r F K hc
  have h₂ := ShortOrder.restrict (e:=code) r G K hc
  simpa only [add_mul,add_assoc] using (h₁.trans h₂.reflect).weaken hc hin

namespace SingleStage

variable {A Z Y S L O : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype L] [Fintype O]
  {rev : A → A} {m h H : ℕ} (B : SingleStage rev Z Y S m h H)
  (size : card (L×Bool)=h) (read : Z → O)

abbrev RepairRecord := O × (Graph S × (L → S×S))

def receipt (z : Z × (Fin m ⊕ L → A)) (fallback : Probe.Law (RepairRecord (S:=S) (L:=L) (O:=O))) :
    Probe.Law (RepairRecord (S:=S) (L:=L) (O:=O)) :=
  if hz : Nonempty (BlankOrder rev (B.words z.1) z.2) then
    push (uniform (BlankOrder rev (B.words z.1) z.2)) (fun d =>
      (read z.1,(sewBlank B.hr d).adj,
        fun j => (d.old (Sum.inr j,false),d.old (Sum.inr j,true))))
  else fallback

variable (fallback : Probe.Law (RepairRecord (S:=S) (L:=L) (O:=O)))

def repairLatent :=
  Bipartite.sample B.q B.requests (Fin m ⊕ L)

def repairPrefix :=
  mix (after (B.repairLatent (L:=L)) (keep (Bipartite.prefixOf B.event))) (fun z => B.receipt read z fallback)

def drawing (w : B.Hidden) (r : L → A) :
    Nonempty ((B.state w).Order r) :=
  buffer_attachment _ _ (fun a => by rw [size]; exact B.stock_buffer w a)

theorem repair_prefix_actual (F : RepairRecord (S:=S) (L:=L) (O:=O) → ℝ) :
    avg (B.repairPrefix read fallback) F =
      avg B.original (fun w => avg (iid B.requests L) (fun r =>
        letI := B.drawing size w r
        avg (uniform ((B.state w).Order r)) (fun d => F
          (read (B.raw w),((B.state w).sew d B.hr).adj,
            fun j => (d.old (j,false),d.old (j,true)))))) := by
  unfold repairPrefix repairLatent
  rw [avg_mix,Bipartite.suffix_after,avg_push,avg_joint]
  have e := B.prefix_cross
  have ha : Bipartite.sample B.q B.requests (Fin m)=prefixLaw B.q B.requests m := e.symm
  rw [ha,← select_image B.positive,avg_push,SingleStage.original,avg_stacked]
  apply congrArg (avg _)
  funext z
  rw [Probe.swap]
  apply congrArg (avg _)
  funext r
  let a : Fin m→A := z.val.2
  have inst (d : BlankOrder rev (B.words z.val.1) a) :
      Nonempty ((sewBlank B.hr d).Order r) := B.drawing size ⟨z,d⟩ r
  letI : ∀ d : BlankOrder rev (B.words z.val.1) a,
      Nonempty ((sewBlank B.hr d).Order r) := inst
  let full := blank_full_available (w:=B.words z.val.1) B.hr a r
  have hfull : Nonempty (BlankOrder rev (B.words z.val.1) (Sum.elim a r)) := full
  unfold Bipartite.suffix receipt
  rw [dite_eq_left hfull,avg_push]
  exact repair_is_suffix B.hr a r (fun P trace => F (read z.val.1,P.adj,trace))

end SingleStage
end Response.ERLower

#print axioms Response.ERLower.two_guards
#print axioms Response.ERLower.SingleStage.repair_prefix_actual
