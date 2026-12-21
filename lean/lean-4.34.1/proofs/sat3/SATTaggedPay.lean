module

public import SATTaggedAmount
public import SATTaggedTerms
public import SATTaggedPriceInput
public import SATTaggedCancel
@[expose] public section

/-! Integrals of the two polynomial alphabets: prior prices are
squared moments, while the cross profile is a weighted warning rate. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset MeasureTheory
open Response.SAT
open Response.ER (Law)
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def read (L : List Nat) (q : Nat → ℝ) :=
  ∑ i ∈ range L.length, coeff L i * q i

theorem integral_eval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F G : X → ℝ) (L : List Nat)
    (h : ∀ i : Nat, Integrable (fun x => F x * (G x)^i) μ) :
    (∫ x, F x * evalAt (G x) L ∂μ) = read L (fun i => ∫ x, F x * (G x)^i ∂μ) := by
  have he (x : X) : F x * evalAt (G x) L =
      ∑ i ∈ range L.length, coeff L i * (F x * (G x)^i) := by
    rw [terms,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (h i).const_mul (coeff L i))]
  simp only [integral_const_mul,read]

theorem prior_eval {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (L : List Nat) :
    (∫ u : Input, evalAt (1-u.1.val) L ∂MidCut.law Γ) =
       read L (fun t => (lawMoment refPrior t)^2) := by
  have hm (t : ℕ) : (∫ u : Input, (1-u.1.val)^t ∂MidCut.law Γ) =
      (lawMoment refPrior t)^2 := by
    have h := actualPairMoment Γ 0 t
    simp only [pow_zero,mul_one] at h
    have hh : mixed Γ 0 t = lawMoment refPrior t := by
      simpa [mixed,mono,lawMoment] using (hc (fun x => x.val^t) (by fun_prop)).1
    rwa [hh] at h
  simpa only [one_mul,hm] using integral_eval (MidCut.law Γ) (fun _=>1)
    (fun u => 1-u.1.val) L (fun i => compact_int (by fun_prop))

def matchKernel (K : List Nat) :=
  decide (K.length = 25) &&
  (List.range 25).all (fun i => K.getD i 0 == Tagged.coeff (i+1))

theorem kernel_eval {K : List Nat} (hk : matchKernel K = true) (Γ : ChannelLaw) (j : Nat) :
    let a (u : Input) := u.2.val*(1-u.2.val)^j
    rate * (∫ u : Input, a u * (evalAt (1-u.1.val) (0::K)/1000000000000) ∂MidCut.law Γ) =
      taggedAmount rate Γ j := by
  simp only [matchKernel,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at hk
  let a (u : Input) := u.2.val*(1-u.2.val)^j
  let b (u : Input) := 1-u.1.val
  have he (u : Input) : a u * (evalAt (1-u.1.val) (0::K)/1000000000000) =
      (a u*b u * evalAt (b u) K)/1000000000000 := by
    rw [evalAt,Nat.cast_zero,zero_add]
    unfold b
    ring
  dsimp only
  change rate * (∫ u : Input, a u * (evalAt (1-u.1.val) (0::K)/1000000000000) ∂MidCut.law Γ) = _
  simp_rw [he]
  rw [integral_div,integral_eval _ (fun u => a u*b u) b K
    (fun i => compact_int (by unfold a b; fun_prop)),read,hk.1,sum_div,mul_sum,taggedAmount]
  refine sum_congr rfl fun i hi => ?_
  have hi' := hk.2 i (mem_range.mp hi)
  have he' (u : Input) : a u*b u*b u^i = a u*b u^(i+1) := by rw [pow_succ]; ring
  simp_rw [he']
  rw [coeff,hi',highBlueR]
  unfold MidCut.law a b
  ring

#print axioms kernel_eval
#print axioms prior_eval
end Response.SATSign.Tagged.Packing
