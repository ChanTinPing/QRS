module

public import ERScalarSlot
public import ERChart
@[expose] public section

/-! Bayes' formula for a single positive reference experiment in
the compact colour coordinates. -/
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

def bayes (i : H.J) (s : UnitInterval) (q : Posterior (Letters hd hk H))
    (x : Option (Fin k)) :=
  (theta hk s).w x * K.read (t (i,x)) q / slot hd hk H t K i s q

include strict in
theorem bayes_total (i : H.J) (s : UnitInterval) (q) :
    bayes hd hk H t K i s q none + ∑ a, bayes hd hk H t K i s q (some a) = 1 := by
  rw [← Fintype.sum_option]
  unfold bayes
  rw [← sum_div]
  exact div_self (slot_pos hd hk H t K strict i s q).ne'

include strict in
theorem bayes_nn (i : H.J) (s : UnitInterval) (q x) : 0 ≤ bayes hd hk H t K i s q x :=
  div_nonneg (mul_nonneg (Probe.Law.nonneg _ _) (K.nonneg _ _))
    (slot_pos hd hk H t K strict i s q).le

def view (i : H.J) (s : UnitInterval) (q : Posterior (Letters hd hk H)) : Chart.T k :=
  ⟨s,fun a => bayes hd hk H t K i s q (some a),
    fun _ => bayes_nn hd hk H t K strict _ _ _ _,by
      linarith only [bayes_total hd hk H t K strict i s q,bayes_nn hd hk H t K strict i s q none]⟩

theorem view_cont (i : H.J) :
    Continuous (fun z : UnitInterval × Posterior (Letters hd hk H) =>
      view hd hk H t K strict i z.1 z.2) := by
  apply continuous_fst.prodMk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  exact (((theta_cont hk (some a)).comp continuous_fst).mul
    ((K.read (t (i,some a))).continuous.comp continuous_snd)).div
      (slot_cont hd hk H t K i) (fun z => (slot_pos hd hk H t K strict i z.1 z.2).ne')

theorem view_letter (i : H.J) (s : UnitInterval) (q) (x) :
    (letterLaw ((Chart.col k).letter (view hd hk H t K strict i s q))).w x =
      bayes hd hk H t K i s q x := by
  cases x with
  | some a => rfl
  | none =>
    change 1 - (∑ a, bayes hd hk H t K i s q (some a)) = _
    linarith only [bayes_total hd hk H t K strict i s q]

theorem view_prior (i : H.J) (s : UnitInterval) (q) :
    (symmetricFamily hk (Chart.u k)).letter (view hd hk H t K strict i s q) = prior hk s := by
  have eq : (fun a => ((symmetricFamily hk (Chart.u k)).letter
      (view hd hk H t K strict i s q)).p a) = (prior hk s).p := by
    funext a
    change (1/(k:ℝ)) * (1-s.val) = (1-s.val)/k
    ring
  have ext {a b : ER.Channel.Letter k} (h : a.p = b.p) : a = b := by
    cases a
    cases b
    congr
  exact ext eq

#print axioms view_letter
end Response.ERLower.WordKernel
