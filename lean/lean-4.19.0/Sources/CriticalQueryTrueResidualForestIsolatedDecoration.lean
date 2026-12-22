module

public import CriticalQueryTrueResidualForestDecorationFinish
public import CriticalQueryTrueResidualForestIsolationBudget
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestSeenIsolation (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (w : List V) : ℝ :=
  if w.toFinset⊆S ∧ S\w.toFinset⊆residualClosedHole G U w.toFinset then 1 else 0

def forestIsolationReferenceMass (N k z : ℕ) (p : ℝ) : ℝ :=
  (((k.descFactorial z:ℕ):ℝ)/(N.descFactorial z:ℝ))*(1-p)^((k-z)*z)

def forestSampleIsolatedDecoratedCount {n : ℕ} [NeZero n]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V→V→ℝ)
    (par : List V→V) (k : ℕ) (S : Finset V) : ℝ :=
  ∑ g : (Fin n→V),if forestInducedTape G g then forestCyclicTapeWeight A g*
     forestDecoratedFinish A par (forestDecoratedChordBad G par)
       (forestSeenIsolation G univ S) k (List.ofFn g) else 0

omit [Fintype V] in
theorem forest_seen_isolation_mass_sandwich
    (G : SimpleGraph V) [DecidableRel G.Adj] (H T : Finset V) (r : ℕ)
    (hT : T⊆H) (hTr : T.card≤r) (hr : r≤H.card)
    (p E : ℝ) (hp : p<1) :
    let mass := ((residualClosedHole G H T).card.choose (r-T.card):ℝ)/
      ((H.card-T.card).choose (r-T.card):ℝ)
    0<mass →
    |Real.log (mass/(1-p)^((r-T.card)*T.card))|≤E →
    let ref := forestIsolationReferenceMass H.card r T.card p
    let actual := sliceMean H r (fun S=>if T⊆S ∧ S\T⊆residualClosedHole G H T then 1 else 0)
    ref*Real.exp (-E)≤actual ∧ actual≤ref*Real.exp E := by
  classical
  dsimp only
  intro hm hErr
  let a := (1-p)^((r-T.card)*T.card)
  let f := (((r.descFactorial T.card:ℕ):ℝ)/(H.card.descFactorial T.card:ℝ))
  let m := ((residualClosedHole G H T).card.choose (r-T.card):ℝ)/
      ((H.card-T.card).choose (r-T.card):ℝ)
  have ha : 0<a := pow_pos (sub_pos.mpr hp) _
  have hf : 0≤f := by unfold f; positivity
  rw [forest_fixed_sample_isolation_factor G H T r hT hTr hr]
  simp only [mul_div_assoc]
  change f*a*Real.exp (-E)≤f*m ∧ f*m≤f*a*Real.exp E
  have hi := abs_le.mp hErr
  change -E≤Real.log (m/a) ∧ Real.log (m/a)≤E at hi
  have hl := Real.exp_le_exp.mpr hi.1
  have hu := Real.exp_le_exp.mpr hi.2
  rw [Real.exp_log (div_pos hm ha)] at hl hu
  rw [mul_assoc,mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_left ((mul_comm a _).trans_le ((le_div_iff₀ ha).mp hl)) hf
  · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hu |>.trans_eq (mul_comm _ _)) hf

theorem forest_sample_isolated_decoration_sandwich {n : ℕ} [NeZero n]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V→V→ℝ)
    (par : List V→V) (k r : ℕ) (hnr : n+k≤r) (hr : r≤Fintype.card V)
    (p E : ℝ) (hp : p<1)
    (hA : ∀ x y,0≤A x y)
    (hMass : ∀ T : Finset V,T.card=n+k →
      let m := ((residualClosedHole G univ T).card.choose (r-T.card):ℝ)/
        (((Fintype.card V)-T.card).choose (r-T.card):ℝ)
      0<m ∧ |Real.log (m/(1-p)^((r-T.card)*T.card))|≤E) :
    let ref := forestIsolationReferenceMass (Fintype.card V) r (n+k) p
    let full := forestInducedDecoratedCount (n:=n) G A par k
    let actual := sliceMean (univ:Finset V) r (forestSampleIsolatedDecoratedCount (n:=n) G A par k)
    ref*Real.exp (-E)*full≤actual ∧ actual≤ref*Real.exp E*full := by
  classical
  dsimp only
  let ref := forestIsolationReferenceMass (Fintype.card V) r (n+k) p
  let lo := ref*Real.exp (-E)
  let hi := ref*Real.exp E
  let Y := fun w : List V=>sliceMean (univ:Finset V) r (fun S=>forestSeenIsolation G univ S w)
  have hY (w : List V) (hn : w.Nodup) (hw : w.length=n+k) : lo≤Y w ∧ Y w≤hi := by
    have ht : w.toFinset.card=n+k := (List.toFinset_card_of_nodup hn).trans hw
    have hm := hMass w.toFinset ht
    have h := forest_seen_isolation_mass_sandwich G univ w.toFinset r (subset_univ _) (ht.symm ▸ hnr)
      (by simpa only [card_univ] using hr) p E hp
    simp only [card_univ] at h
    have hg := h hm.1 hm.2
    simpa only [ht,lo,hi,ref,Y,forestSeenIsolation] using hg
  have hW (g : Fin n→V) : 0≤forestCyclicTapeWeight A g :=
    prod_nonneg (fun i _=>hA _ _)
  have hC (g : Fin n→V) (hg : forestInducedTape G g) :=
    forest_decorated_finish_nodup_sandwich G A par Y lo hi hA (n+k) k (List.ofFn g)
      (List.nodup_ofFn_ofInjective hg.1) (by rw [List.length_ofFn]) hY
  change lo*forestInducedDecoratedCount (n:=n) G A par k≤_ ∧
    _≤hi*forestInducedDecoratedCount (n:=n) G A par k
  unfold forestSampleIsolatedDecoratedCount forestInducedDecoratedCount
  rw [sliceMean_sum,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro g _
    by_cases hg : forestInducedTape G g
    · simp only [ite_eq_left hg,sliceMean_smul,forest_decorated_finish_slice_linear]
      rw [mul_left_comm lo]
      exact mul_le_mul_of_nonneg_left (hC g hg).1 (hW g)
    · simp only [ite_eq_right hg,mul_zero]
      simp [sliceMean]
  · apply sum_le_sum
    intro g _
    by_cases hg : forestInducedTape G g
    · simp only [ite_eq_left hg,sliceMean_smul,forest_decorated_finish_slice_linear]
      rw [mul_left_comm hi]
      exact mul_le_mul_of_nonneg_left (hC g hg).2 (hW g)
    · simp only [ite_eq_right hg,mul_zero]
      simp [sliceMean]

end
end JSP960.CriticalQuery.FixedSample

