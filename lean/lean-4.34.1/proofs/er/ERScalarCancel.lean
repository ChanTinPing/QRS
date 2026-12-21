module

public import ERScalarPrices
@[expose] public section

/-! The two scalar reference changes contribute identical expected
fees, because they are evaluated at the same actual socket. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

def starPay (j : Z l) := raw H.ν H.U (relStar hd hk H t K (n:=j.val+1))

def edgePay := avg (barePair H) (fun i =>
  ∫ z, relEdge hd hk H t K i z ∂scalarPair H i)

def fees := secondCost hk H (slotCost hd hk H t K)

include strict in
theorem starPay_eq (j : Z l) :
    starPay hd hk H t K j = scalarStar hd hk H t K j -
      ∑ b : Fin (j.val+1), raw H.ν H.U (socketTest hk H (fees hd hk H t K) b) := by
  have c (b : Fin (j.val+1)) (i : Fin (j.val+1) → H.J) :
      Continuous (socketTest hk H (fees hd hk H t K) b i) := by
    have cf := second_cont hk H _ (slot_cost_cont hd hk H t K strict) (i b)
    exact cf.comp (((continuous_message hk j.val).comp
      (show Continuous (tail b : Inputs (j.val+1) → Inputs j.val) by unfold tail; fun_prop)).prodMk
      (continuous_apply b))
  rw [← raw_sum _ _ _ (fun b => socketTest hk H (fees hd hk H t K) b) c,scalarStar,raw_sub]
  · apply congrArg (raw _ _)
    funext i u
    exact relStar_eq hd hk H t K strict i u
  · exact fun i => bill_cont (conditional hk) (word_cont hk) K (direct hd hk H t i)
  exact fun i => continuous_finsetSum _ fun b _ => c b i

include strict in
theorem edgePay_eq :
    edgePay hd hk H t K = scalarEdge hd hk H t K -
      2 * avg (barePair H) (fun i => ∫ z, fees hd hk H t K i.2 z ∂scalarPair H i) := by
  let f := slotCost hd hk H t K
  have c (i) := second_cont hk H f (slot_cost_cont hd hk H t K strict) i
  have a (i : H.J × H.J) : Integrable (firstCost hk H f i.1) (scalarPair H i) := by
    have cf : Continuous (firstCost hk H f i.1) := by
      rw [show firstCost hk H f i.1 = (secondCost hk H f i.1) ∘ Prod.swap from
        funext (first_swap hk H f i.1)]
      exact (c _).comp continuous_swap
    exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b (i : H.J × H.J) := (c i.2).integrable_of_hasCompactSupport
    (μ:=scalarPair H i) (HasCompactSupport.of_compactSpace _)
  have g (i) : Integrable (fullEdge hd hk H t K i) (scalarPair H i) :=
    (bill_cont (edgeLaw hk) (edgeLaw_cont hk) K (directPair hd hk H t i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold edgePay scalarEdge fees
  rw [two_mul,← congrArg (fun x => x + avg (barePair H) (fun i =>
    ∫ z, secondCost hk H f i.2 z ∂scalarPair H i)) (orientation hk H f)]
  rw [← Probe.add,← SATGraph.avg_sub]
  apply congrArg (avg _)
  funext i
  simp_rw [relEdge_eq hd hk H t K strict]
  have hi : Integrable (fun z => firstCost hk H f i.1 z + secondCost hk H f i.2 z)
      (scalarPair H i) := (a i).add (b i)
  unfold f at hi a b
  rw [integral_sub (g i) hi,integral_add (a i) (b i)]

include strict hs in
theorem relative_score :
    experimentScore hd hk H t K =
      avg (tag hd l) (fun j => (2/((j.val:ℝ)+1))*starPay hd hk H t K j) -
        edgePay hd hk H t K := by
  simp only [experimentScore,starPay_eq hd hk H t K strict,edgePay_eq hd hk H t K strict,
    mul_sub,SATGraph.avg_sub]
  rw [scalar_socket hd hk H hs (fees hd hk H t K)
    (second_cont hk H _ (slot_cost_cont hd hk H t K strict))]
  ring

#print axioms relative_score
end Response.ERLower.WordKernel
