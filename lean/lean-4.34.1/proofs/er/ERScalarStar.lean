module

public import ERScalarTensor
public import ERScalarCancel
@[expose] public section

/-! The exact star price under independent calibrated posterior
inputs equals the compact missing-colour experiment. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology ENNReal
open QRSColour

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

theorem tensor_read (f : C(Fin n → Chart.T k,ℝ)) :
    (∫ y, f y ∂Chart.iid (inputLaw hd hk H t K strict) n) =
      raw H.ν H.U (fun i u => ∫ q, starDensity hd hk H t K i (u,q) *
        f (viewWord hd hk H t K strict i (u,q)) ∂Draw Γ n) := by
  have nn (i : Fin n → H.J) (z) : 0 ≤ starDensity hd hk H t K i z := by
    rw [starDensity,_root_.prod_apply]
    exact prod_nonneg fun b _ => (slot_pos hd hk H t K strict (i b) _ _).le
  have inj : ∀ x y, (∀ b, atSlot k n b x = atSlot k n b y) → x = y :=
    fun x y h => funext h
  refine (Chart.test_eq hk _ _ _ _ _ _ inj nn (pure_star hd hk H t K strict) f).trans ?_
  exact congrArg (avg _) (funext fun i => star_split hd hk H t K strict i f)

theorem density_word (i : Fin n → H.J) (z : StarSamples hd hk H n) :
    starDensity hd hk H t K i z =
      baseDensity (fun b => slot hd hk H t K (i b) (z.1 b)) z.2 := by
  rw [starDensity,_root_.prod_apply]
  rfl

set_option maxHeartbeats 650000 in
theorem star_ratio (i : Fin n → H.J) (u : Inputs n) (q : Fin n → Posterior (Letters hd hk H)) :
    compactStarRead hk (Chart.col k) (Chart.u k) n (viewWord hd hk H t K strict i (u,q)) =
    SATGraph.cash (Information.total (Information.weight K
      (Information.observe (direct hd hk H t i) (conditional hk u)) q) /
      baseDensity (fun b => slot hd hk H t K (i b) (u b)) q) := by
  simp only [compactStarRead,viewWord,ContinuousMap.coe_mk]
  apply congrArg SATGraph.cash
  simp only [view_prior]
  have eq : ER.Channel.Z (List.ofFn (fun b => prior hk (u b))) = ER.Z k (inputs u) :=
    eval_prior hk u ER.live
  rw [eq,ER.Channel.Z,actual_word_eval]
  simp only [avg,Information.total,sum_div]
  apply sum_congr rfl
  intro w _
  simp only [tensor,view_letter,bayes,prod_div_distrib,prod_mul_distrib,Information.weight,
    Information.observe,conditional,product,Function.comp_apply,Reader.likelihood,direct,baseDensity]
  ring

theorem star_chart (j : Z l) :
    Chart.star hk (j.val+1) (inputLaw hd hk H t K strict) = starPay hd hk H t K j := by
  refine (tensor_read hd hk H t K strict
    (compactStarRead hk (Chart.col k) (Chart.u k) (j.val+1))).trans ?_
  unfold starPay relStar Information.relativePrice
  simp only [star_ratio,density_word]

#print axioms star_chart
end Response.ERLower.WordKernel
