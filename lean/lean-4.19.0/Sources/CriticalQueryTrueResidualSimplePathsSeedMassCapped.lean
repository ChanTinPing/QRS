module

public import CriticalQueryTrueResidualSimplePathsSeedMass
public import CriticalQueryTrueResidualSimplePathsCappedWords
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival
open Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout LongBin
open PreparedWitness PreparedCalibration ConcreteBlocks ContinuousConditioning WitnessMass OffPathEnvelope
open scoped Classical List ENNReal
noncomputable section
universe u
variable {Root : Type u} [Fintype Root] {os : List Offer} {L n : ℕ} {g : Graph}
local instance : DecidableEq Offer := Classical.decEq _

theorem p3_seed_average_word_bucket_capped
    (focus : (Fin n×Fin n)→Root→Finset (HostEdge g))
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (r s : Root)
    (S : Finset (Fin n×Fin n)) (W : Finset (P3SeedWord n os))
    (a b c J : ℕ) (hAB : a+b≤J) (hAC : a+c≤J) (D : ℝ) (hD : 0<D)
    (hSite : ∀ q∈S,∀ X : Layout Root os L,
      X.r=r → X.s=s → (X.stem++X.left).length≤J → (X.stem++X.right).length≤J →
      (∃ get : Address Root g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus q X.r)) t (X.stem++X.left) ∧
        pathConditions get fuel (rootCall X.s (focus q X.s)) t (X.stem++X.right)) →
      SiteCalibrated X (focus q) D fuel)
    (hLen : ∀ k∈W,k.2.1.length=a ∧ k.2.2.1.length=b ∧ k.2.2.2.length=c)
    (hFeasible : ∀ k∈W,∃ X : Layout Root os L,
      X.r=r ∧ X.s=s ∧ p3LayoutWords X=k.2 ∧
      ∃ get : Address Root g os L→ℝ,
        pathConditions get fuel (rootCall X.r (focus k.1 X.r)) t (X.stem++X.left) ∧
        pathConditions get fuel (rootCall X.s (focus k.1 X.s)) t (X.stem++X.right))
    (E : (Fin n×Fin n)→Set (Address Root g os L→ℝ))
    (hCover : ∀ q∈S, E q⊆ ⋃ k : W.filter (fun k=>k.1=q),p3WitnessAtoms focus fuel t r s k.val) :
    let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
    (∑ q∈S,(μ (E q)).toReal)/(S.card:ℝ)≤((W.card:ℝ)/(S.card:ℝ))*
      ((scale D)^3*coeff (2*timeBudget D) a*coeff (2*timeBudget D) b*coeff (2*timeBudget D) c) := by
  classical
  dsimp only
  let μ := Measure.pi (fun _ : Address Root g os L=>clockMeasure)
  let F (q : Fin n×Fin n) := W.filter (fun k=>k.1=q)
  let E0 := p3WitnessAtoms (os:=os) (L:=L) focus fuel t r s
  let H := (scale D)^3*coeff (2*timeBudget D) a*
        coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
  have hH : 0≤H := by
    have h := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD
    unfold H
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (scale_pos hD.le).le _)
      (coeff_nonneg (by positivity) a)) (coeff_nonneg (by positivity) b)) (coeff_nonneg (by positivity) c)
  have hq (q : Fin n×Fin n) (hq : q∈S) : (μ (E q)).toReal≤((F q).card:ℝ)*H := by
    have h0 := degree_measure_cover_real μ (F q) (E q) E0 (hCover q hq)
    refine h0.trans ?_
    have ht (k : P3SeedWord n os) (hk : k∈F q) : (μ (E0 k)).toReal≤H := by
      obtain ⟨hk,hq'⟩:=mem_filter.mp hk
      obtain ⟨X,hr,hs,he,get,hl,hp⟩:=hFeasible k hk
      have hA : X.stem=k.2.1 := congrArg Prod.fst he
      have hB : X.left=k.2.2.1 := congrArg (fun w=>w.2.1) he
      have hC : X.right=k.2.2.2 := congrArg (fun w=>w.2.2) he
      obtain ⟨ha,hb,hc⟩:=hLen k hk
      have hdL : (X.stem++X.left).length≤J := by simpa only [List.length_append,hA,hB,ha,hb] using hAB
      have hdR : (X.stem++X.right).length≤J := by simpa only [List.length_append,hA,hC,ha,hc] using hAC
      have hCanon := p3_two_root_layout_mass X (focus k.1) fuel hFuel t hD
        (hSite k.1 (hq'.symm ▸ hq) X hr hs hdL hdR ⟨get,hl,hp⟩)
        (actual_route _ _ _ _ _ hl) (actual_route _ _ _ _ _ hp)
      simpa only [E0,p3WitnessAtoms,μ,H,hr,hs,hA,hB,hC,ha,hb,hc] using hCanon
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum ht
  have hs (q : Fin n×Fin n) (_ : q∈S) (q' : Fin n×Fin n) (_ : q'∈S) (h : q≠q') : Disjoint (F q) (F q') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  have hCard : (∑ q∈S,(F q).card)≤W.card := by
    rw [←card_biUnion (fun q hq q' hq' h=>hs q hq q' hq' h)]
    exact card_le_card (fun x hx=>by
      obtain ⟨q,_,h⟩:=mem_biUnion.mp hx
      exact (mem_filter.mp h).1)
  have hCR : (∑ q∈S,((F q).card:ℝ))≤W.card := by exact_mod_cast hCard
  have h0 : (∑ q∈S,(μ (E q)).toReal)≤W.card*H := by
    calc
      _ ≤ ∑ q∈S,((F q).card:ℝ)*H := sum_le_sum hq
      _ = (∑ q∈S,((F q).card:ℝ))*H := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hCR hH
  calc
    _ ≤ ((W.card:ℝ)*H)/(S.card:ℝ) := div_le_div_of_nonneg_right h0 (by positivity)
    _ = _ := by ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines

