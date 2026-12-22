module

public import TrueFourCycleLongInjectiveNativeMiddleCell
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Actual original one-orientation records, before multiplying their
curvature by two. Select keeps the independent long injective bin,
without altering the real degreeGatePhysicalRootMarks carrier. -/
def longInjectiveMiddleSelectedAt (N d q J : ℕ) (G : Graph) (e : Edge)
    (Select : DegreeGateHostMarkedObject→Prop) : Finset DegreeGateHostMarkedObject :=
  let T := liveProposals (physicalCompleteOffers N) G
  (T.biUnion (degreeGatePhysicalMiddleMarkObjects N d q J G e)).filter
    (fun z => Select z ∧ OffNativeRawAtomClean T d z ∧ DegreeGateSharedIndex z.2.1.1 z.2.1.2 0)

def longInjectiveMiddleSizes (d J : ℕ) : Finset ℕ :=
  (range (2*d+1)).filter fun m=>J<m

theorem longInjective_middle_selected_into_cells
    (N d q J : ℕ) (G : Graph) (e : Edge)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (Select : DegreeGateHostMarkedObject→Prop) :
    longInjectiveMiddleSelectedAt N d q J G e Select ⊆
      (longInjectiveMiddleSizes d J).biUnion (fun m=>(range m).biUnion fun s=>
        (range (s+1)).biUnion fun a=>longInjectiveMiddleCellAt N d q (m-s-1) a (s-a) G e) := by
  intro z hz
  obtain ⟨hz,_,hClean,hPositive⟩ := mem_filter.mp hz
  obtain ⟨τ,_,hz⟩ := mem_biUnion.mp hz
  obtain ⟨m,hm,k,hk,a,ha,hL,hR,hSector⟩ :=
    degree_gate_middle_mark_object_sector N d q J G e τ he z hz
  have hE := (degree_gate_middle_object_keys N d q J G e τ z hz).1
  obtain ⟨_,_,_,_,hCut⟩ := longInjective_native_sector_unpack N d _ _ _ G z hSector
  have hk₀ : 0<k := (hCut 0).mp hPositive
  have hk₁ : k≤m := Nat.le_of_lt_succ (mem_range.mp hk)
  have ha₁ : a≤m-k := Nat.le_of_lt_succ (mem_range.mp ha)
  let s := m-k
  have hsm : s<m := by dsimp [s];omega
  have ha' : a<s+1 := by dsimp [s];omega
  have hEqL : m-s-1+1+a=k+a := by dsimp [s];omega
  have hEqR : m-s-1+1+(s-a)=m-a := by dsimp [s];omega
  have hEqK : m-s-1+1=k := by dsimp [s];omega
  refine mem_biUnion.mpr ⟨m,hm,mem_biUnion.mpr ⟨s,mem_range.mpr hsm,
    mem_biUnion.mpr ⟨a,mem_range.mpr ha',?_⟩⟩⟩
  unfold longInjectiveMiddleCellAt
  rw [hEqL,hEqR,hEqK,ite_eq_left ⟨hL,hR⟩]
  exact mem_filter.mpr ⟨hSector,hE,hClean⟩

theorem longInjective_middle_root_tail
    (N d q J D : ℕ) (G : Graph) (e : Edge)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (Select : DegreeGateHostMarkedObject→Prop)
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
    (∑ z∈longInjectiveMiddleSelectedAt N d q J G e Select,
      |degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z|)≤
    (486*Real.exp 1*h^2*degreeGateModelQ h 1)*(1/2:ℝ)^J*Real.exp (36*Real.exp 2*S) := by
  intro T hw K C hRows hRow hHit S
  let B := 486*Real.exp 1*h^2*degreeGateModelQ h 1
  let Y := 9*Real.exp 2*S
  let F (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z|
  let M := longInjectiveMiddleSizes d J
  let Cell (m s a : ℕ) := longInjectiveMiddleCellAt N d q (m-s-1) a (s-a) G e
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hB : 0≤B := by unfold B; positivity
  have hY : 0≤Y := by unfold Y; positivity
  have hCover := sum_le_sum_of_subset_of_nonneg
    (longInjective_middle_selected_into_cells N d q J G e he Select)
    (fun z _ _=>abs_nonneg (degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z))
  have hSum : (∑ z∈longInjectiveMiddleSelectedAt N d q J G e Select,F z)≤
      ∑ m∈M,∑ s∈range m,∑ a∈range (s+1),∑ z∈Cell m s a,F z := by
    refine hCover.trans ?_
    refine (degree_gate_sum_biUnion_bound _ _ _ (fun z=>abs_nonneg
      (degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z))).trans ?_
    refine sum_le_sum fun m _=>?_
    refine (degree_gate_sum_biUnion_bound _ _ _ (fun z=>abs_nonneg
      (degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z))).trans ?_
    refine sum_le_sum fun s _=>?_
    exact degree_gate_sum_biUnion_bound _ _ _ (fun z=>abs_nonneg
      (degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z))
  have hCells : (∑ m∈M,∑ s∈range m,∑ a∈range (s+1),∑ z∈Cell m s a,F z)≤
      ∑ m∈M,∑ s∈range m,∑ a∈range (s+1),B*(s.choose a:ℝ)*(Y^m/(m.factorial:ℝ)) := by
    refine sum_le_sum fun m _=>sum_le_sum fun s hs=>sum_le_sum fun a ha=>?_
    have hsm := mem_range.mp hs
    have has : a≤s := Nat.le_of_lt_succ (mem_range.mp ha)
    have H := longInjective_middle_cell_mass N d q (m-s-1) a (s-a) D G e dial h δ ρ
      hh hD hδ₀ hδ₁ hρ hρ₁ hRows hRow hHit
    dsimp only at H
    rw [show a+(s-a)=s by omega,show m-s-1+1+a+(s-a)=m by omega] at H
    refine H.trans_eq ?_
    unfold B Y
    ring
  have hShape (m : ℕ) :
      (∑ s∈range m,∑ a∈range (s+1),B*(s.choose a:ℝ)*(Y^m/(m.factorial:ℝ)))≤
      B*((2*Y)^m/(m.factorial:ℝ)) := by
    have hN : (∑ s∈range m,∑ a∈range (s+1),(s.choose a:ℝ))≤(2:ℝ)^m := by
      exact_mod_cast longInjective_middle_shape_sum m
    calc
      _ = B*(∑ s∈range m,∑ a∈range (s+1),(s.choose a:ℝ))*(Y^m/(m.factorial:ℝ)) := by
        simp only [mul_sum,sum_mul]
      _ ≤ B*(2:ℝ)^m*(Y^m/(m.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hB) (by positivity)
      _ = _ := by rw [mul_pow 2 Y];ring
  refine (hSum.trans (hCells.trans (sum_le_sum fun m _=>hShape m))).trans ?_
  rw [←mul_sum]
  have hTail := degree_gate_two_arm_tail M J (Y/2) (by positivity)
    (fun m hm=>(mem_filter.mp hm).2.le)
  rw [show 4*(Y/2)=2*Y by ring,show 8*(Y/2)=36*Real.exp 2*S by unfold Y;ring] at hTail
  exact (mul_le_mul_of_nonneg_left hTail hB).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
