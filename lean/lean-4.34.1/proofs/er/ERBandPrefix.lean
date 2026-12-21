module

public import ERBandRisk
@[expose] public section

/-! Uniform conditioning cost for a whole stage, including the hidden
request sequence. Positivity is derived from the two tail estimates. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k n l m : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def bands (r : ℝ) (w : Input l A k n × (Fin m → A)) :=
  stockOK hd π rev r w.1 ∧ demandOK hd π rev r w.2

def exposure (A : Type) [Fintype A] (l n m : ℕ) (r : ℝ) :=
  Fintype.card A * (2*SATGraph.risk n (2*B l) r) + Fintype.card A * (2*SATGraph.risk m 2 r)

private theorem separate {X : Type} [Fintype X] (q₀ : Probe.Law X) (p : Probe.Law A)
    (P : X → Prop) (Q : (Fin m → A) → Prop) :
    bad (prefixLaw q₀ p m) (fun w => P w.1 ∧ Q w.2) ≤ bad q₀ P + bad (iid p (Fin m)) Q := by
  apply (bad_inter (prefixLaw q₀ p m) (fun w => P w.1) (fun w => Q w.2)).trans
  simp only [bad_avg,prefixLaw,avg_mix,avg_push]
  refine add_le_add (Probe.mono q₀ fun x => ?_) ?_
  · exact (avg_const (iid p (Fin m)) (if P x then 0 else 1)).le
  · exact (avg_const q₀ (avg (iid p (Fin m)) (fun a => if Q a then 0 else 1))).le

theorem bands_bad (hv : Function.Involutive rev)
    (sym : ∀ s, supply hd π (rev s) = supply hd π s)
    {r : ℝ} (hn : 0 < n) (hm : 0 < m) (hr : 0 ≤ r) :
    bad (prefixLaw (inventory hd π n) (marginal hd π) m) (bands hd π rev r) ≤
      exposure A l n m r :=
  (separate _ _ (stockOK hd π rev r) (demandOK hd π rev r)).trans
    (add_le_add (stock_bad hd π rev hn hr) (demand_bad hd π rev hv sym hm hr))

theorem bands_buffer {r : ℝ} {w : Input l A k n × (Fin m → A)} (hw : bands hd π rev r w)
    (room : ∀ s, 2*r + 2*B l ≤ (2*(n*B l:ℝ)-2*m) * (marginal hd π).w s) (s : A) :
    Pairing.demand rev (Pairing.asks rev w.2) s + 2*B l ≤
      (Pairing.blank rev (labels w.1)).stock s := by
  have h1 := (abs_le.mp (hw.1 s)).1
  have h2 := (abs_le.mp (hw.2 s)).2
  push_cast at h1 h2
  have bound : (Pairing.demand rev (Pairing.asks rev w.2) s:ℝ) + 2*B l ≤
      ((Pairing.blank rev (labels w.1)).stock s:ℝ) := by
    linarith only [h1,h2,room s]
  exact_mod_cast bound

end Response.ERLower.Macro
