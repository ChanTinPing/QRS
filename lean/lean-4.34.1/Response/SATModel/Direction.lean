module

public import Response.SATModel.Letter
@[expose] public section

/-!
# Change of the true response in a direction

Averaging the probe identities against the law of the added mark
recovers the honest Hilbert vector of the source. The mark has not
been replaced by a finite list of warnings.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open SAT (Input independent Regular)
open SATSign (invValue update_inv_formula)
open scoped RealInnerProductSpace Topology

variable {P Q M : Law} {d t : ℝ}

theorem update_cost (hp' : Alive P) :
    Regular (updateLaw P) ∧ invMoment (updateLaw P) =
      1 + (reciprocal P - 1) * moment P 1 := by
  let ν := independent P P
  let Ψ := fun p : UnitInterval × UnitInterval => (1-(Function.uncurry Response.SAT.report p).val)⁻¹
  let F := fun p : UnitInterval × UnitInterval => 1+(invValue p.1-1)*p.2.val
  have hp : ∀ᵐ p : UnitInterval × UnitInterval ∂ν, 0 < p.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hp'.1
  have hmap : (updateLaw P).toMeasure = ν.map (Function.uncurry Response.SAT.report) := rfl
  have he : Ψ =ᵐ[ν] F := by
    filter_upwards [hp] with p hp
    exact (update_inv_formula hp p.2.property.1 p.2.property.2).2
  have hF' : Integrable (fun p : UnitInterval × UnitInterval => (invValue p.1-1)*p.2.val) ν := by
    exact (hp'.2.sub (integrable_const 1)).mul_prod
      (Response.SAT.compact_int continuous_subtypeVal)
  have hF : Integrable Ψ ν := ((integrable_const 1).add hF').congr he.symm
  have hg : Measurable (fun x : UnitInterval => (1-x.val)⁻¹) := by fun_prop
  constructor
  · constructor
    · rw [hmap, ae_map_iff Response.SAT.report_meas.aemeasurable
        (measurableSet_lt measurable_subtypeVal measurable_const)]
      filter_upwards [hp] with p h
      exact sub_pos.mp (update_inv_formula h p.2.property.1 p.2.property.2).1
    · rw [hmap]
      exact (integrable_map_measure hg.aestronglyMeasurable Response.SAT.report_meas.aemeasurable).2 hF
  unfold invMoment reciprocal moment
  rw [hmap,integral_map Response.SAT.report_meas.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, Ψ p ∂ν) = _
  rw [integral_congr_ae he]
  unfold F
  rw [integral_add (integrable_const _) hF', integral_const, probReal_univ, one_smul]
  unfold ν independent
  rw [integral_prod_mul (fun x : UnitInterval => invValue x-1) (fun x : UnitInterval => x.val),
      integral_sub hp'.2 (integrable_const _), integral_const, probReal_univ, one_smul ]
  simp only [pow_one]

def state (d : ℝ) (P : Law) := vector (updateLaw (arm d P))
def ledger (d : ℝ) (P : Law) := ∫ u,site u ∂fullField d P
def responseForm (d : ℝ) (P : Law) := extend (entry d P)
def movement (P Q : Law) := spectrum Q - spectrum P

theorem state_coord (hp : Alive P) (hd : 0 ≤ d) (n : ℕ) :
    coord (state d P) n = read (fullField d P) id (n+1) := by
  rw [state,vector_coord (update_cost (hp.compound hd)).1,fullField,read_update]

theorem state_test (hp : Alive P) (hd : 0 ≤ d) (p : Probe) :
    ⟪state d P,atom p⟫ = test (fullField d P) p.val := by
  apply (coord_inner _ _).unique
  apply (obs_series (μ := fullField d P) p.property measurable_id).congr_fun
  intro n
  rw [state_coord hp hd,coord_atom,mul_comm]

theorem Alive.blend_all (hp : Alive P) (hq : Alive Q) (r : ℝ) : Alive (blend P Q r) := by
  by_cases h : r ∈ Set.Icc (0:ℝ) 1
  · exact hp.blend_on hq h
  · simpa [blend,h] using hp

theorem receipt (hm : Alive M) (hp : Alive P) (hd : 0 ≤ d) :
    (∫ s,test (fullField d M) s ∂P.toMeasure) = ⟪state d M,spectrum P⟫ := by
  rw [spectrum,inner_int hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with s hs
  rw [letter_pos hs,state_test hm hd]

theorem invoice (hm : Alive M) (hp : Alive P) (hd : 0 ≤ d) (p : Probe) :
    (∫ s,entry d M s p.val ∂P.toMeasure) = responseForm d M (atom p) (spectrum P) := by
  rw [spectrum,← (responseForm d M (atom p)).integral_comp_comm hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with s hs
  rw [letter_pos hs,responseForm,(response_tested hm.1 hd).atom_pair]
  exact entry_symm hm.1 hd hs p.property

theorem ledger_change (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => ledger d (blend P Q r))
      (2*d * ⟪state d (blend P Q t),movement P Q⟫) t := by
  have h := site_deriv hp hq hd ht
  unfold path at h
  rw [receipt (hp.blend_all hq t) hq hd,receipt (hp.blend_all hq t) hp hd] at h
  rw [movement,inner_sub_right]
  exact h

theorem probe_change (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (p : Probe) :
    HasDerivAt (fun r => ⟪state d (blend P Q r),atom p⟫)
      (d * responseForm d (blend P Q t) (atom p) (movement P Q)) t := by
  have h := probe_deriv hp hq hd ht p.property
  have hm := hp.blend_all hq t
  rw [invoice hm hq hd p,invoice hm hp hd p] at h
  rw [movement,map_sub]
  simp_rw [state_test (hp.blend_all hq _) hd]
  exact h

abbrev Whole (f : ℝ → ℝ) := ContinuousOn f (Set.Icc (0:ℝ) 1)

theorem probe_whole (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) (p : Probe) :
    Whole (fun r => ⟪state d (blend P Q r),atom p⟫) := by
  simp_rw [state_test (hp.blend_all hq _) hd]
  exact ((obs_approx p.property).segment hp hq hd).1

theorem ledger_whole (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) :
    Whole (fun r => ledger d (blend P Q r)) :=
  (site_approx.segment hp hq hd).1

#print axioms ledger_change
#print axioms probe_change
end Response.SATModel.Field
