module

public import CriticalQueryActualLateNativeQueryObservationAtoms
public import CriticalQueryTrueResidualForestAbsenceExponential
@[expose] public section

/-! The support test uses truly present unordered edges, not merely a
global maximum atom bound, which would not give the supercritical slope. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section

def nativeCanvasPositivePairs (k : ℕ) (F : Finset (Fin k×Fin k)) : Finset (Finset (Fin k)) :=
  ((univ : Finset (Fin k)).powersetCard 2).filter
    (fun e=>∃ a b : Fin k,e={a,b} ∧ (a,b)∈F)

def nativeRawERPairs (k : ℕ) (w : Finset (Fin k)→Bool) : Finset (Fin k×Fin k) :=
  literalInducedPairs (referenceRosterGraph (univ : Finset (Fin k)) w) univ

theorem native_raw_er_canvas_positive_exact (k : ℕ) (w : Finset (Fin k)→Bool) :
    nativeCanvasPositivePairs k (nativeRawERPairs k w)=
      ((univ : Finset (Fin k)).powersetCard 2).filter (fun e=>w e=true) := by
  classical
  apply filter_congr
  intro e he
  constructor
  · rintro ⟨a,b,rfl,hab⟩
    have hh : a≠b ∧ w {a,b}=true := by
      simpa [nativeRawERPairs,literalInducedPairs,referenceRosterGraph] using hab
    exact hh.2
  · intro h
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    exact ⟨a,b,rfl,by simp [nativeRawERPairs,literalInducedPairs,referenceRosterGraph,hab,h]⟩

set_option maxHeartbeats 1550000 in
theorem native_reference_many_edge_atom (k L : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (ζ : ℝ) (hζ : 0<ζ)
    (hZ : ζ≤eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin k))))
    (F : Finset (Fin k×Fin k)) (hF : L≤(nativeCanvasPositivePairs k F).card) :
    (nativeERResidualOrdinalLaw k q hq h1).mass F≤q^L/ζ := by
  let R : Finset (Fin k) := univ
  let p := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let S := nativeCanvasPositivePairs k F
  have hPin (w : Finset (Fin k)→Bool) (hw : nativeRawERPairs k w=F) :
      allPresent S w := by
    intro e he
    change e∈nativeCanvasPositivePairs k F at he
    rw [←hw,native_raw_er_canvas_positive_exact] at he
    exact (mem_filter.mp he).2
  have hm : eventProb p (fun w=>erTriangleFree R w ∧ nativeRawERPairs k w∈({F} : Finset _))≤
      q^S.card := by
    rw [←eventProb_all_present (q:=q) (hp:=hq.le) (hq:=h1.le) S]
    exact eventProb_mono _ _ _ (fun y hy=>hPin y (mem_singleton.mp hy.2))
  have hAtom := native_er_residual_ordinal_exact_mass k q hq h1 ({F} : Finset _)
  simp only [sum_singleton] at hAtom
  change _=eventProb p (fun y=>erTriangleFree R y ∧ nativeRawERPairs k y∈({F} : Finset _)) /
    eventProb p (erTriangleFree R) at hAtom
  rw [hAtom]
  exact (div_le_div_of_nonneg_right (hm.trans (pow_le_pow_of_le_one hq.le h1.le hF))
    (hζ.le.trans hZ)).trans (div_le_div_of_nonneg_left (pow_nonneg hq.le _) hζ hZ)

theorem native_reference_triangle_veto_positive_bound (k : ℕ) (q : ℝ)
    (hq : 0≤q) (h1 : q<1) (hh : q≤1/2) :
    Real.exp (-2*((k:ℝ)*q)^3)≤eventProb (bitField (E:=Finset (Fin k)) q hq h1.le)
      (erTriangleFree (univ : Finset (Fin k))) := by
  classical
  let R : Finset (Fin k) := univ
  let S := triangleRoster R
  have hc (t : Finset (Fin k)) (ht : t∈S) : (triangleMask t).card=3 := triangleMask_card ht
  have hJ := (forest_bitfield_relative_janson S triangleMask q hq h1
    (fun t ht=>by rw [hc t ht]; norm_num)).1
  change (∏ t∈S,(1-q^(triangleMask t).card))≤_ at hJ
  have hProd : (∏ t∈S,(1-q^(triangleMask t).card))=∏ _t∈S,(1-q^3) :=
    prod_congr rfl fun t ht=>by rw [hc t ht]
  rw [hProd] at hJ
  have hq3 : q^3≤1/2 := (pow_le_pow_left₀ hq hh 3).trans (by norm_num)
  have hq3n : 0≤q^3 := pow_nonneg hq _
  have hUpper : (q^3)^2/(1-q^3)≤q^3 := by
    apply (div_le_iff₀ (show 0<1-q^3 by linarith only [hq3])).mpr
    nlinarith only [mul_nonneg hq3n (show 0≤1-2*q^3 by linarith only [hq3])]
  have hH := (forest_absence_product_exponential S (fun _=>q^3)
    (fun _ _=>show q^3<1 by linarith only [hq3])).1
  simp only [sum_const,nsmul_eq_mul] at hH
  have hS : (S.card:ℝ)≤(k:ℝ)^3 := by
    have h := Nat.choose_le_pow_div (α:=ℝ) 3 k
    unfold S triangleRoster R
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    norm_num at h
    have h0 : 0≤(k:ℝ)^3 := by positivity
    linarith only [h,h0]
  refine (Real.exp_le_exp.mpr ?_).trans (hH.trans hJ)
  rw [mul_pow]
  have hTerm := mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  have hT := mul_le_mul_of_nonneg_right hS hq3n
  linarith only [hTerm,hT]

#print axioms native_reference_many_edge_atom
#print axioms native_reference_triangle_veto_positive_bound
end
end JSP960.CriticalQuery.FixedSample

