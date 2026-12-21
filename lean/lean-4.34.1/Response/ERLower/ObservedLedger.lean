module

public import Response.ERLower.LedgerCompact
public import Response.ERLower.SingleCertified
@[expose] public section

/-! The reference price, observed entropy and actual finite tariff
enter one size increment with the correct sign.  The public type
contribution cancels and the address enlargement price is explicit. -/
open scoped Classical
open BigOperators Finset Fintype Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower
open Response.SATGraph

theorem averaged_flat_price {P G : Type} [Fintype P] [Fintype G]
    (q : Probe.Law P) (K : P → Probe.Law G) :
    avg q (fun t => flatCost (K t)) =
      Profile.entropy q + log (card G:ℝ) - Profile.entropy (joint q K) := by
  rw [chain]
  unfold flatCost
  rw [Response.SATGraph.avg_sub,avg_const]
  ring

def stageDeficit {X : Type} [Fintype X] (P : Probe.Law X) (referencePrice : ℝ) :=
  referencePrice-Profile.entropy P

theorem actual_reference_step {X Y : Type} [Fintype X] [Fintype Y]
    (P : Probe.Law X) (Q : Probe.Law Y) (m b H : ℕ)
    {pBase qBase newType pins R A J eR eA eJ : ℝ}
    (href : qBase-pBase≤newType+pins)
    (hR : Profile.entropy P+newType+singleMarks (m+b) b≤ R+eR)
    (hA : A≤Profile.entropy Q+eA)
    (hJ : R-A≤ J+eJ) :
    stageDeficit Q (singleVolume (m+b+b) H+qBase)-
      stageDeficit P (singleVolume (m+b) H+pBase) ≤
       J+eR+eA+eJ+pins+singleBoundary m b H := by
  unfold stageDeficit
  linarith only [single_volume_gap m b H,href,hR,hA,hJ]

theorem stage_sum_step
    {X Y : ℕ → Type} [∀ t,Fintype (X t)] [∀ t,Fintype (Y t)]
    (T m b H : ℕ) (P : ∀ t,Probe.Law (X t)) (Q : ∀ t,Probe.Law (Y t))
    (pBase qBase pins R A eR eA : ℕ→ℝ) (newType : ℝ)
    {ε response err : ℝ} (hε : 0≤ε)
    (href : ∀ t∈range T,qBase t-pBase t≤newType+pins t)
    (hR : ∀ t∈range T,Profile.entropy (P t)+newType+singleMarks (m+b) b≤R t+eR t)
    (hA : ∀ t∈range T,A t≤Profile.entropy (Q t)+eA t)
    (hRA : 4*ε^3*(∑ t∈range T,(R t-A t))≤4*ε^3*response+err) :
    4*ε^3*(∑ t∈range T,
        (stageDeficit (Q t) (singleVolume (m+b+b) H+qBase t)-
          stageDeficit (P t) (singleVolume (m+b) H+pBase t))) ≤
      4*ε^3*(response+(∑ t∈range T,(eR t+eA t+pins t))+(T:ℝ)*singleBoundary m b H)+err := by
  have hm := sum_le_sum (s:=range T) (fun t ht =>
    actual_reference_step (P t) (Q t) m b H (href t ht) (hR t ht) (hA t ht) (J:=R t-A t) (eJ:=0) (by simp))
  have hm' :
      (∑ t∈range T,(stageDeficit (Q t) (singleVolume (m+b+b) H+qBase t)-
          stageDeficit (P t) (singleVolume (m+b) H+pBase t))) ≤
      (∑ t∈range T,(R t-A t))+(∑ t∈range T,(eR t+eA t+pins t))+(T:ℝ)*singleBoundary m b H := by
    refine hm.trans_eq ?_
    simp only [add_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    ring
  have hs := mul_le_mul_of_nonneg_left hm' (show 0≤4*ε^3 by positivity)
  linarith only [hs,hRA]

end Response.ERLower

#print axioms Response.ERLower.averaged_flat_price
#print axioms Response.ERLower.actual_reference_step
#print axioms Response.ERLower.stage_sum_step
