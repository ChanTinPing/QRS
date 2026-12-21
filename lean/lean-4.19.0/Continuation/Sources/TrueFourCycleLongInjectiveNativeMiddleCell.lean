module

public import TrueFourCycleLongInjectiveNativeMiddleAtom
public import TrueFourCycleLongInjectiveRawActualRows
public import TrueFourCycleLongInjectiveMiddleFactorial
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

def longInjectiveMiddleCellAt
    (N d q k a b : ℕ) (G : Graph) (e : Edge) : Finset DegreeGateHostMarkedObject :=
  if q+(k+1+a)+1≤d ∧ q+(k+1+b)+1≤d then
    (degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G).filter
      (fun z=>z.1=e ∧ OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d z)
  else ∅

theorem longInjective_native_sector_unpack (N d l r k : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    let T := liveProposals (physicalCompleteOffers N) G
    (z.2.1.1,z.2.2)∈degreeGateDirectRoster T d z.1 none ∧
      (z.2.1.2,z.2.2)∈degreeGateDirectRoster T d z.1 none ∧
      z.2.1.1.length=l ∧ z.2.1.2.length=r ∧
      ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i ↔ i<k := by
  intro T
  obtain ⟨e,_,hE⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hm,rfl⟩ := mem_image.mp hE
  obtain ⟨hPair,_,hSame,hl,hr,hk⟩ := mem_filter.mp hm
  obtain ⟨hL,hR⟩ := Finset.mem_product.mp hPair
  exact ⟨hL,(Prod.ext rfl hSame : (n.1,m.2)=n) ▸ hR,hl,hr,hk⟩

theorem longInjective_middle_cell_card
    (N d q k a b D : ℕ) (G : Graph) (e : Edge)
    (hR : ∀ f p,(degreeGateFirstOffers (liveProposals (physicalCompleteOffers N) G) f p).card≤D) :
    (longInjectiveMiddleCellAt N d q k a b G e).card≤9*D^3*(3*D)^(k+a+b) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let Z := longInjectiveMiddleCellAt N d q k a b G e
  let P (z : DegreeGateHostMarkedObject) := ((z.2.1.1,z.2.2),(z.2.1.2,z.2.2))
  have hKeys (z : DegreeGateHostMarkedObject) (hz : z∈Z) :
      z.1=e ∧ z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G := by
    unfold Z longInjectiveMiddleCellAt at hz
    split at hz
    · exact ⟨(mem_filter.mp hz).2.1,(mem_filter.mp hz).1⟩
    · exact False.elim (Finset.not_mem_empty z hz)
  refine (Finset.card_le_card_of_injOn P (t:=longInjectiveRawPairCover T e none k a b)
    (fun z hz=>?_ ) ?_).trans (longInjective_rawPairCover_card T D hR e none k a b)
  · obtain ⟨hE,hS⟩ := hKeys z hz
    obtain ⟨hA,hB,hL,hR',hCommon⟩ := longInjective_native_sector_unpack N d _ _ _ G z hS
    exact longInjective_rawPairCover_mem T e none d k a b z.2.1.1 z.2.1.2 z.2.2 z.2.2
      (hE ▸ hA) (hE ▸ hB) hL hR' ((hCommon k).mpr (by omega))
  · intro z hz w hw h
    have h₁ := (hKeys z hz).1.trans (hKeys w hw).1.symm
    exact Prod.ext h₁ (Prod.ext
      (Prod.ext (congrArg (fun x=>x.1.1) h) (congrArg (fun x=>x.2.1) h))
      (congrArg (fun x=>x.1.2) h))

/-- Positive finite middle estimate on a genuine physical root cell.
All actual seed types are counted in the one RawPairCover, not in an
additional multiplication by the size of the actual triangle pool. -/
theorem longInjective_middle_cell_mass
    (N d q k a b D : ℕ) (G : Graph) (e : Edge)
    (dial : ℝ≥0∞) [Fact (dial≤1)] (h δ ρ : ℝ)
    (hh : 1≤h) (hD : (D:ℝ)≤3*h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2)
    (hρ : 0≤ρ) (hρ₁ : 2*ρ≤1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    (∀ f p,(degreeGateFirstOffers T f p).card≤D) →
    (∀ (t : CutFace T) (j : ℕ),j≥q→∀ (f : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ s∈Icc (0:ℝ) 1,
      |(∏ b∈(K.offers f.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock t.1 dial) j f.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (t : CutFace T) (j : ℕ),j≥q→∀ (f : CutEdge G) (b : CutFace T),b∈C.offers f→
      ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock t.1 dial) j f.1 b.1 s).toReal≤ρ) →
    let S := degreeGateNormHorizon h
    let m := k+1+a+b
    (∑ z∈longInjectiveMiddleCellAt N d q k a b G e,
      |degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z|)≤
      (486*Real.exp 1*h^2*degreeGateModelQ h 1)*((a+b).choose a:ℝ)*
        (9*Real.exp 2*S)^m/(m.factorial:ℝ) := by
  intro T hw K C hRows hRow hHit S m
  have hh₀ : 0<h := zero_lt_one.trans_le hh
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh₀).le
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  let W := 2*Real.exp 1*(Real.exp 2)^m*degreeGateModelQ h 1*
      ((a+b).choose a:ℝ)*(S/h)^m/(m.factorial:ℝ)
  have hW : 0≤W := by dsimp [W];positivity
  let Z := longInjectiveMiddleCellAt N d q k a b G e
  have hCard : (Z.card:ℝ)≤9*(D:ℝ)^3*(3*(D:ℝ))^(k+a+b) := by
    exact_mod_cast longInjective_middle_cell_card N d q k a b D G e hRows
  have hFactor : degreeGateForkMass h a b (k+1) 1 =
      ((a+b).choose a:ℝ)*(S/h)^m/(m.factorial:ℝ) := by
    rw [degree_gate_shared_trunk_fork_mass h hh₀ a b (k+1) 1 (by norm_num),
      degree_gate_chain_mass_closed h hh₀ _ 1 (by norm_num)]
    have hPrim : degreeGatePriorityPrimitive h 1=S/h := by
      unfold S degreeGateNormHorizon degreeGatePriorityPrimitive
      ring
    rw [hPrim,show k+1+(a+b)=m by dsimp [m];omega]
    ring
  have hPoint (z : DegreeGateHostMarkedObject) (hz : z∈Z) :
      |degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z|≤W := by
    unfold Z longInjectiveMiddleCellAt at hz
    split at hz
    · rename_i hd
      obtain ⟨hS',_,hClean⟩ := mem_filter.mp hz
      have H := longInjective_native_middle_atom_upper N d q (k+1+a) (k+1+b) (k+1)
        G dial h δ ρ hh₀ hδ₀ hδ₁ hρ hd.1 hd.2 hRow hHit z hS' hClean
      simp only [show k+1+a-(k+1)=a by omega,show k+1+b-(k+1)=b by omega,
        show k+1+a+b=m from rfl,hFactor] at H
      refine H.trans ?_
      calc
        _ = (Real.exp (2*((1+2*m:ℕ):ℝ)*δ)+2*ρ)*
          (degreeGateModelQ h 1 * (((a+b).choose a:ℝ)*(S/h)^m/(m.factorial:ℝ))) := by ring
        _ ≤ (2*Real.exp 1*(Real.exp 2)^m)*
          (degreeGateModelQ h 1*(((a+b).choose a:ℝ)*(S/h)^m/(m.factorial:ℝ))) :=
          mul_le_mul_of_nonneg_right
            (longInjective_positive_coefficient_growth m δ ρ hδ₁ hρ₁) (by positivity)
        _ = W := by unfold W; ring
    · exact False.elim (Finset.not_mem_empty z hz)
  refine (sum_le_sum hPoint).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  exact longInjective_middle_factorial_cell h (D:ℝ) S (degreeGateModelQ h 1) (Z.card:ℝ) W
    hh (by positivity) hD hS hQ (by positivity) hW k a b hCard le_rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
