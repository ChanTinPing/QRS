module

public import ZigzagPosMomDrift
@[expose] public section

/-! Shifted exponential moments for the full single law or the
retained pair. The bound is uniform in every legal layout. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

variable {x b : ℕ → ℕ} {δ s ε : ℝ} {Z Θ : ℕ → ℝ}

theorem edgeCap_order {α : ℝ} (h : Peak x b (1+δ)) (hz : OrderAt x Z α) :
    OrderAt x (fun i => edgeCap (x i) (b i) (Z i)) (α+δ-1) := by
  have q := (hz.mul h.amount).mul ((((OrderAt.fixed h.large
    (by norm_num : (0:ℝ)<2)).mul (h.small.nat 2)).div ((OrderAt.base h.large).nat 2)))
  have e : α+(1+δ)+(0+(2:ℕ)*(0:ℝ)-(2:ℕ)*(1:ℝ)) = α+δ-1 := by
    norm_num
    ring
  rw [e] at q
  exact q

theorem edgeCost_window (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (hi : δ < 1) (sp : 0 < s) (ep : 0 < ε) :
    ∀ᶠ i in atTop, shiftCost (x i) (b i) (scoreShift (x i) (b i) s) (Z i) (Θ i) ≤ ε := by
  have X := OrderAt.base h.large
  have C := OrderAt.fixed h.large (show (0:ℝ)<2 by norm_num)
  have u := edgeCap_order h (shift_order h sp)
  have v := edgeCap_order h hz
  have a := (((C.mul X).mul h.small).mul u)
  have c := (X.nat 2).mul (u.mul (he.add (C.mul v) h.large))
  have lim := (a.add c h.large).zero h.large (by
    simp only [max_def]
    split_ifs <;> norm_num at * <;> linarith)
  filter_upwards [lim.eventually (gt_mem_nhds ep)] with i e
  exact e.le

def rawMass {u d : ℕ} (env : Bool) (R : ER.Edges u) (θ : EdgeField u) (γ : Label u d → ℝ) :=
  if env then taggedEnvelopeMass R θ γ else taggedGraphMass R θ univ γ

theorem rawMass_pos {u d : ℕ} (env : Bool) (R : ER.Edges u) (θ : EdgeField u) (γ : Label u d → ℝ) :
    0 < rawMass env R θ γ := by
  cases env
  · exact graphMass_pos ..
  · exact taggedEnvelope_positive ..

/-- A retained pair may be credited extra hits. This one-sided
padding costs nothing in an upper bound and removes the drift from
an arbitrary number of coincident forced top blocks. -/
def pad {u d : ℕ} (env : Bool) (R : ER.Edges u) (γ : Label u d → ℝ) :=
  if env then max 0 (fairIntensity (probTag γ)-forceCount d R) else 0

theorem pad_nn {u d : ℕ} (env : Bool) (R : ER.Edges u) (γ : Label u d → ℝ) :
    0 ≤ pad env R γ := by unfold pad;split;exact le_max_left ..;exact le_rfl

structure Layout {u d : ℕ} (env : Bool) (R : ER.Edges u) (θ : EdgeField u)
    (γ : Label u d → ℝ) (Z Θ : ℝ) : Prop where
  legal : R ⊆ ER.pairs u
  size : (R.card:ℝ) ≤ 2*(u:ℝ)*d
  degree : ∀ v, forcedDegree R v ≤ 2*d
  single : env = false → ∃ P : Finset (Block u), (P : Set (Block u)).PairwiseDisjoint id ∧
    (∀ D ∈ P, D.card ≤ d) ∧ internal P = R
  field : ∀ e ∈ ER.pairs u, |θ e| ≤ Θ
  tag : ∀ a, 0 ≤ γ a ∧ probTag γ a ≤ Z
  centered : |fairIntensity (probTag γ) - forceCount d R - pad env R γ| ≤ driftCap u

set_option maxHeartbeats 1200000 in
theorem rawMass_window (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (lo : 1/3 < δ) (hi : δ < 1) (sp : 0 < s) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (env : Bool) (R : ER.Edges (x i)) (θ : EdgeField (x i))
      (γ : Label (x i) (b i) → ℝ), Layout env R θ γ (Z i) (Θ i) →
      let t := scoreShift (x i) (b i) s
      |t*(expected (x i) (b i)-pad env R γ) + log (rawMass env R θ (fun a => γ a+t)) -
        log (rawMass env R θ γ)-s^2/2| ≤ ε := by
  have ee : 0 < ε/4 := by positivity
  have cn : (0:ℝ) < 2 := by norm_num
  have h2 : OrderAt x (fun i => 2*Z i) (-δ) := by
    simpa only [zero_add] using (OrderAt.fixed h.large cn).mul hz
  have t := shift_order h sp
  have tiny := t.smaller hz h.large (by linarith)
  have full := single_taggedGraphMass_window h h2 he (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) cn ee
  have pm := taggedEnvelope_formula_window h h2 he (by linarith) (by linarith)
    (by linarith) (by linarith) cn ee
  filter_upwards [peak_geometry h,t.pos,tiny,hz.pos,he.pos,full,pm,drift_window h h2 lo sp ee,
    edgeCost_window h h2 he hi sp ee] with i geo tp ts zp en full pm drift cost env R θ γ a
  intro t
  change 0 < t at tp
  change t < Z i at ts
  have gn (U : Label (x i) (b i)) := (a.tag U).1
  have old (U : Label (x i) (b i)) : 0 ≤ γ U ∧ 1-exp (-γ U) ≤ 2*Z i := by
    exact ⟨gn U,((a.tag U).2.trans (by linarith))⟩
  have sh (U : Label (x i) (b i)) : probTag γ U+t ≤ 2*Z i := by linarith only [(a.tag U).2,ts]
  have new (U : Label (x i) (b i)) : 0 ≤ γ U+t ∧ 1-exp (-(γ U+t)) ≤ 2*Z i := by
    refine ⟨add_nonneg (gn U) tp.le,?_⟩
    change probTag (fun i => γ i+t) U ≤ _
    linarith only [sh U,(abs_le.mp (shift_change gn tp.le U)).2]
  have approx (g : Label (x i) (b i) → ℝ) (g' : ∀ U, 0 ≤ g U ∧ 1-exp (-g U) ≤ 2*Z i) :
      |log (rawMass env R θ g) - taggedEffectiveExponent R θ g| ≤ ε/4 := by
    cases env
    · obtain ⟨P,pd,pc,rfl⟩ := a.single rfl
      exact full P pd pc a.size _ (by push_cast; rfl) a.degree θ g a.field g'
    · exact (pm R a.legal a.size _ (by push_cast; rfl) a.degree θ g a.field g').1
  have edge := (shift_error a.legal a.size (by omega) geo.2.2.1.le tp.le (by positivity) en.le a.field gn sh).trans cost
  have jn : 0 ≤ fairIntensity (probTag γ) := by
    unfold fairIntensity fairTagged
    exact sum_nonneg fun U _ => div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (gn U)))) (by positivity)
  have da : |fairIntensity (probTag γ) - ((forceCount (b i) R:ℝ)+pad env R γ)| ≤ driftCap (x i) := by
    rw [← sub_sub]
    exact a.centered
  have dr := drift _ _ jn (fairIntensity_le _ (fun U => (old U).2) geo.2.2.1.le (by positivity)) da
  unfold tagDrift at dr edge
  obtain ⟨f₁,f₂⟩ := abs_le.mp (approx _ old)
  obtain ⟨p₁,p₂⟩ := abs_le.mp (approx _ new)
  exact abs_le.mpr ⟨by linarith only [f₂,p₁,(abs_le.mp edge).1,(abs_le.mp dr).1],
    by linarith only [f₁,p₂,(abs_le.mp edge).2,(abs_le.mp dr).2]⟩

#print axioms rawMass_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
