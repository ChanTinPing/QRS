module

public import ERBandCounts
@[expose] public section

/-! Explicit cost of conditioning on simultaneous stock control. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k n l m : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def inventory (n : ℕ) := iid (joint hd (tapes π)) (Fin n)

def stockOK (r : ℝ) (x : Input l A k n) :=
  Band (marginal hd π) (2*(n*B l)) r (Pairing.blank rev (labels x)).stock

def demandOK (r : ℝ) (a : Fin m → A) :=
  Band (marginal hd π) (2*m) r (Pairing.demand rev (Pairing.asks rev a))

theorem stock_bad {r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    bad (inventory hd π n) (stockOK hd π rev r) ≤
      Fintype.card A * (2*SATGraph.risk n (2*B l) r) := by
  refine (bad_all _ (fun s x => |((Pairing.blank rev (labels x)).stock s:ℝ) -
    ((2*(n*B l):ℕ):ℝ)*(marginal hd π).w s| ≤ r)).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun s _ => ?_
  have hb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  have he := volume_bad (joint hd (tapes π)) (gives s) (gives_lip s)
    (by positivity) hr hn
  have eq : ((2*(n*B l):ℕ):ℝ)*(marginal hd π).w s =
      n*avg (joint hd (tapes π)) (gives s) := by
    unfold gives
    rw [supply_mean]
    simp only [marginal,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [labels_sum,eq]
  exact he

theorem demand_bad (hv : Function.Involutive rev)
    (sym : ∀ s, supply hd π (rev s) = supply hd π s)
    {r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) :
    bad (iid (marginal hd π) (Fin m)) (demandOK hd π rev r) ≤
      Fintype.card A * (2*SATGraph.risk m 2 r) := by
  refine (bad_all _ (fun s a => |(Pairing.demand rev (Pairing.asks rev a) s:ℝ) -
    ((2*m:ℕ):ℝ)*(marginal hd π).w s| ≤ r)).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun s _ => ?_
  have eq : ((2*m:ℕ):ℝ)*(marginal hd π).w s =
      m*avg (marginal hd π) (needs rev s) := by
    rw [← demandRate,rate_eq rev hv]
    simp only [marginal,sym,Nat.cast_mul,Nat.cast_ofNat]
    ring
  simp only [demand_sum,eq]
  exact volume_bad _ _ (needs_lip rev s) (by norm_num) hr hm

end Response.ERLower.Macro
