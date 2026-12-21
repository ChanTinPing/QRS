module

public import Response.ER.Star
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section

/-! The binomial graph is sampled on unordered pairs, once per pair. The
variational domain contains every probability law on the closed unit interval. -/
noncomputable section
open Finset Filter MeasureTheory Real
open scoped Topology
namespace Response.ER

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
def pairs (n : ℕ) : Edges n := univ.filter fun e => e.1 < e.2
def weight {n : ℕ} (p : ℝ) (s : Edges n) :=
  (∏ _e ∈ s, p) * ∏ _e ∈ pairs n \ s, (1-p)
def proper {n : ℕ} (k : ℕ) (s : Edges n) :=
  ∃ c : Fin n → Fin k, ∀ e ∈ s, c e.1 ≠ c e.2

theorem total_weight (n : ℕ) (p : ℝ) :
    ∑ s ∈ (pairs n).powerset, weight p s = 1 := by
  unfold weight
  rw [← prod_add (fun _ => p) (fun _ => 1-p)]
  simp

theorem weight_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (s : Edges n) :
    0 ≤ weight p s :=
  mul_nonneg (prod_nonneg fun _ _ => hp.1) (prod_nonneg fun _ _ => sub_nonneg.mpr hp.2)

open scoped Classical in
def colorProb (k n : ℕ) (d : ℝ) : ℝ :=
  ∑ s ∈ (pairs n).powerset, if proper k s then weight (min 1 (max 0 (d/n))) s else 0

theorem prob_bounds (k n : ℕ) (d : ℝ) : colorProb k n d ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let p := min 1 (max 0 (d/n))
  have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  unfold colorProb
  constructor
  · apply sum_nonneg
    intro s _
    split
    · exact weight_nonneg hp s
    · exact le_rfl
  · refine le_trans ?_ (total_weight n p).le
    apply sum_le_sum
    intro s _
    split
    · exact le_rfl
    · exact weight_nonneg hp s

abbrev UnitInterval := Set.Icc (0:ℝ) 1
abbrev Law := ProbabilityMeasure UnitInterval

def listLaw (P : Law) (j : ℕ) : Measure (Fin j → UnitInterval) :=
  Measure.pi fun _ => P.toMeasure

def inputs {j : ℕ} (u : Fin j → UnitInterval) := List.ofFn fun i => (u i : ℝ)
def poissonMass (d : ℝ) (j : ℕ) := exp (-d) * d^j / j.factorial

def phi (k : ℕ) (d : ℝ) (P : Law) : ℝ :=
  (∑' j : ℕ, poissonMass d j *
    ∫ u, log (Z k (inputs u)) ∂(listLaw P j)) -
    d / 2 * ∫ uv, log (q k uv.1 uv.2) ∂(P.toMeasure.prod P.toMeasure)

def threshold (k : ℕ) := sInf {d : ℝ | 0 < d ∧ ∃ P : Law, phi k d P < 0}

def strictSides (k : ℕ) (t : ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d →
    (d < t → Tendsto (fun n => colorProb k n d) atTop (𝓝 1)) ∧
    (t < d → Tendsto (fun n => colorProb k n d) atTop (𝓝 0))

def largeColourThreshold : Prop :=
  ∀ᶠ k : ℕ in atTop, strictSides k (threshold k)

/-- A comparison with a single negative test law suffices for the upper side.
It need not attain the infimum over laws or densities. -/
theorem lower_le_threshold {k : ℕ} {a : ℝ}
    (hex : ∃ d : ℝ, 0 < d ∧ ∃ P : Law, phi k d P < 0)
    (h : ∀ d : ℝ, 0 < d → d < a → ∀ P : Law, 0 ≤ phi k d P) :
    a ≤ threshold k := by
  have hs : {d : ℝ | 0 < d ∧ ∃ P : Law, phi k d P < 0}.Nonempty := by
    obtain ⟨d, hd, P, hP⟩ := hex
    exact ⟨d, hd, P, hP⟩
  apply le_csInf hs
  rintro d ⟨hd,P,hP⟩
  exact le_of_not_gt fun ha => hP.not_ge (h d hd ha P)

theorem threshold_le {k : ℕ} {b : ℝ} (hb : 0 < b) (P : Law) (h : phi k b P < 0) :
    threshold k ≤ b := by
  apply csInf_le _ (show b ∈ {d : ℝ | 0 < d ∧ ∃ P : Law, phi k d P < 0} from ⟨hb,P,h⟩)
  exact ⟨0, fun d hd => hd.1.le⟩

/-- The root-to-infimum step. The sign equivalence only needs to hold on
the short interval. Outside it we only rule out earlier negative tests. -/
theorem identify {k : ℕ} {a b : ℝ} {S : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hcont : ContinuousOn S (Set.Icc a b)) (hdec : StrictAntiOn S (Set.Icc a b))
    (hl : 0 < S a) (hr : S b < 0)
    (early : ∀ d : ℝ, 0 < d → d < a → ∀ P : Law, 0 ≤ phi k d P)
    (test : ∀ d ∈ Set.Icc a b, (∃ P : Law, phi k d P < 0) ↔ S d < 0) :
    threshold k ∈ Set.Ioo a b ∧ S (threshold k) = 0 ∧
    ∀ x ∈ Set.Icc a b, S x = 0 → x = threshold k := by
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc' hab hcont (show (0:ℝ) ∈ Set.Icc (S b) (S a) from ⟨hr.le,hl.le⟩)
  have hax : a < x := lt_of_le_of_ne hx.1 (by intro he; rw [he,hzero] at hl; exact lt_irrefl _ hl)
  have hxb : x < b := lt_of_le_of_ne hx.2 (by intro he; rw [← he,hzero] at hr; exact lt_irrefl _ hr)
  have eq : threshold k = x := by
    apply le_antisymm
    · by_contra! hh
      obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hxb hh)
      obtain ⟨hyb,hyt⟩ := lt_min_iff.mp hy'
      have hi : y ∈ Set.Icc a b := ⟨(hax.trans hy).le,hyb.le⟩
      obtain ⟨P,hP⟩ := (test y hi).mpr ((hdec hx hi hy).trans_eq hzero)
      exact hyt.not_ge (threshold_le (ha.trans (hax.trans hy)) P hP)
    · apply lower_le_threshold ⟨b,ha.trans_le hab,(test b ⟨hab,le_rfl⟩).mpr hr⟩
      intro d hd hdx P
      by_cases he : d < a
      · exact early d hd he P
      have hi : d ∈ Set.Icc a b := ⟨le_of_not_gt he,(hdx.trans hxb).le⟩
      exact le_of_not_gt fun hn => (hdec hi hx hdx).not_ge (hzero.symm ▸
        ((test d hi).mp ⟨P,hn⟩).le)
  rw [eq]
  exact ⟨⟨hax,hxb⟩,hzero,fun y hy h => hdec.injOn hy hx (h.trans hzero.symm)⟩

end Response.ER
