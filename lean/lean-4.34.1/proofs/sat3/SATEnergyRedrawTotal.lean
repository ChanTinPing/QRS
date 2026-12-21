module

public import SATEnergyRedrawPrice
public import SATEnergyRedrawWords
@[expose] public section

/-! The pairing packet is a product of one two-read density per
matched socket. This proves the subtraction term with the same sign
convention as the physical star experiment. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
open Response.SATGraph.Slate Response.SATGraph.Bipartite Response.SATGraph.Bipartite.Stage
namespace Response.SATModel.ReverseReport

variable {A : Type} [Fintype A] (p : Probe.Law A) (v : ReportLaw A) (b : ℕ)
def pairFlat : (Σ _ : Fin b, Fin 2) ≃ Fin (b+b) :=
  (Equiv.sigmaEquivProd (Fin b) (Fin 2)).trans
    ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv).trans (layout b))

def edgePrice := wordCharge p v p (fun (_ : Fin 2) a => a) finTwoEquiv

theorem pair_scalar (q : Fin (b+b) → SimplexRow A) :
    (pairPacket p (layout b)).scalar p q =
      ∏ i, localZ p p (fun (_ : Fin 2) a => a) (fun j => q (pairFlat b ⟨i,j⟩)) := by
  let f := fun (i : Fin b) (a : A) =>
    ∏ k : Fin 2, (q (pairFlat b ⟨i,k⟩)).val a / p.w a
  refine Eq.trans ?_ (avg_prod_iid p f)
  unfold Packet.scalar
  refine congrArg (avg (iid p (Fin b))) (funext fun x => ?_)
  let w := (pairPacket p (layout b)).request x
  have hw (i : Fin b) (k : Fin 2) : (w (pairFlat b ⟨i,k⟩)).2 = x i := by
    change (Bipartite.flip (Pairing.asks Bipartite.flip (request x)
      ((layout b).symm (layout b (i,finTwoEquiv k))))).2 = _
    rw [Equiv.symm_apply_apply, ask_label]
  change (∏ j, p.w (w j).2)⁻¹ * (∏ j, (q j).val (w j).2) = _
  rw [← Equiv.prod_comp (pairFlat b) (fun j => p.w (w j).2),
    ← Equiv.prod_comp (pairFlat b) (fun j => (q j).val (w j).2),
    Fintype.prod_sigma,Fintype.prod_sigma]
  simp only [hw,f,div_eq_mul_inv,mul_comm,prod_mul_distrib,prod_inv_distrib]

theorem pair_charge (hp : ∀ i, 0 < p.w i) (h : ReportLaw.Bary p v) :
    (pairPacket p (layout b)).weakCost p (fun i => ((layout b).symm i).2) v =
       b * edgePrice p v := by
  refine (packet_sum_charges _ p hp v h _ (fun _ : Fin b => 2) (pairFlat b)
    p (fun _ _ a => a) (pair_scalar p b)).trans ?_
  have hs (i : Fin b) : (fun j : Fin 2 => ((layout b).symm (pairFlat b ⟨i,j⟩)).2) =
      finTwoEquiv := by
    funext j
    change ((layout b).symm (layout b (i,finTwoEquiv j))).2 = _
    rw [Equiv.symm_apply_apply]
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,edgePrice]

end Response.SATModel.ReverseReport

namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open ReverseReport
variable {Y : Type} [Fintype Y] (s : Frame Y) (v : ReportLaw s.colours)

theorem score_split (h : ReportLaw.Bary (newSample s).garden.p v) :
    (newSample s).garden.weakScore v =
      (∑ o, s.ownerPrice v o) - (↑(s.u * 3) : ℝ) * edgePrice (newSample s).garden.p v := by
  unfold Garden.weakScore
  refine Eq.trans ?_ (avg_const (active (push (newSample s).garden.q (newSample s).garden.tag)) _)
  refine congrArg (avg _) (funext fun a => ?_)
  exact congrArg₂ (· - ·) (s.macro_charge v h a)
    (pair_charge _ _ _ (newSample s).garden.hp h)

#print axioms score_split
end Response.SATModel.EnergyBridge.WindowTrace.Frame
end

/-! Exact unnormalized score using the physical table of clauses and
variable words. Every occurrence of a repeated word contributes. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open ReverseReport CensusReturn
set_option maxHeartbeats 450000
variable {Y : Type} [Fintype Y] (s : Frame Y) (v : ReportLaw s.colours)

def clausePrice := wordCharge (newSample s).garden.p v (Probe.uniform (Fin s.u))
  (fun k : Fin 3 => fun i => s.clauseWord i k) (fun _ => true)

def variablePrice (x : s.V) :=
  wordCharge (newSample s).garden.p v (Probe.uniform (RowOf s.deg s.r x))
    (fun k : Fin (s.deg x) => fun y => s.typedWord x y k) (fun _ => false)

theorem left_price (i : Fin s.u) : s.ownerPrice v (.inl i) = s.clausePrice v := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => congrArg cash ?_
  exact s.letter_left_avg i (fun u => ∏ k, (q k).val (u k) / (newSample s).garden.p.w (u k))

theorem right_price (x : s.V) : s.ownerPrice v (.inr x) = s.variablePrice v x := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => congrArg cash ?_
  exact s.letter_right_avg x (fun u => ∏ k, (q k).val (u k) / (newSample s).garden.p.w (u k))

theorem census_price (h : ReportLaw.Bary (newSample s).garden.p v) :
    (newSample s).garden.weakScore v =
      (s.u * s.clausePrice v + ∑ x, s.variablePrice v x)
      - (↑(s.u * 3) : ℝ) * edgePrice (newSample s).garden.p v := by
  rw [s.score_split v h,Fintype.sum_sum_type]
  simp only [left_price,right_price,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms census_price
end Response.SATModel.EnergyBridge.WindowTrace.Frame
end

