module

public import ERReportOldBand
public import ERReportTypedNamed
@[expose] public section

/-! Bad rate of the *old-only* guard under the actual typed-shorter
prefix law. Only the stock part pays the fixed public type's rate;
the shorter iid requests retain their original law. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
open Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

private theorem prefix_two_bad {X A : Type} [Fintype X] [Fintype A]
    (q : Probe.Law X) (p : Probe.Law A) (n : ℕ)
    (R : X → Prop) (S : (Fin n → A) → Prop) :
    bad (prefixLaw q p n) (fun x => R x.1 ∧ S x.2) ≤
      bad q R + bad (iid p (Fin n)) S := by
  apply (bad_inter (prefixLaw q p n) (fun x => R x.1) (fun x => S x.2)).trans
  simp only [bad_avg,prefixLaw,SATGraph.avg_mix,avg_push]
  refine add_le_add (Probe.mono q fun x => ?_) ?_
  · exact (avg_const (iid p (Fin n)) (if R x then 0 else 1)).le
  · exact (avg_const q (avg (iid p (Fin n)) (fun a => if S a then 0 else 1))).le

variable {A : Type} [Fintype A]
    {d : ℝ} {l k j n t H : ℕ} {hd : 0 < d} {stars : Stars l A k}
    {rev : A → A} {a : ℝ}
    (b : Buffer hd stars rev j (n+t) H a) (T : Input l A k j → Prop)

set_option maxHeartbeats 600000 in
theorem typed_old_band_failure
    (R : Finset (Response.ER.Profile.Slots (j*B l))) (r : Response.ER.Profile.Slots (j*B l))
    (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r) (hn : 0 < n)
    (hT : 0 < prob b.trial.q (keep T)) :
    bad (prefixLaw (after b.trial.q (keep T)) b.trial.requests n)
        (oldBandEvent (rev:=rev) R b.trial.words b.trial.requests (a+(t+1:ℕ))) ≤
      (Fintype.card A * (2*SATGraph.risk j (2*B l) a)) / prob b.trial.q (keep T) +
        Fintype.card A * (2*SATGraph.risk n 2 a) := by
  let q := after b.trial.q (keep T)
  let C := prefixLaw q b.trial.requests n
  let S := stockOK (n := j) hd stars rev a
  let D := demandOK (m := n) hd stars rev a
  have inc (z : Input l A k j × (Fin n → A)) :
      S z.1 ∧ D z.2 → oldBandEvent (rev:=rev) R b.trial.words b.trial.requests (a+(t+1:ℕ)) z := by
    rintro ⟨s,g⟩
    constructor
    · apply inherited_old_stockband R r hr e (b.trial.words z.1) b.trial.requests
      intro c
      have ph := s c
      change |((Pairing.blank rev (b.trial.words z.1)).stock c:ℝ) -
        ((2*(j*B l):ℕ):ℝ)*b.trial.requests.w c| ≤ a at ph
      rw [all_slots_blank, ← physicalSlots_card] at ph
      exact ph
    · intro c
      have h := g c
      change |(Pairing.demand rev (Pairing.asks rev z.2) c:ℝ) -
        ((2*n:ℕ):ℝ)*b.trial.requests.w c| ≤ a at h
      rw [← orbitDemand_actual_list rev b.invol z.2] at h
      exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  apply (bad_mono C inc).trans
  apply (prefix_two_bad q b.trial.requests n S D).trans
  apply add_le_add
  · have guard := typed_prefix_guard_loss b.trial.q T S hT
    have fail := stock_bad hd stars rev b.blocks b.radius
    exact guard.trans (div_le_div_of_nonneg_right fail hT.le)
  · exact demand_bad hd stars rev b.invol b.sym hn b.radius

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.typed_old_band_failure
