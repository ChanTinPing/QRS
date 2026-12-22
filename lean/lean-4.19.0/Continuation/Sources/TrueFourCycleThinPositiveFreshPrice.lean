module

public import TrueFourCycleThinRetainedTriangle
public import TrueFourCycleThinFreshAtlas
public import TrueFourCycleThinAtomCleanCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The root-local literal ordered original bank. Here k counts the
common transitions after the first positive common offer. The
selector window only identifies the fresh sole-alias geometry. -/
def offThinPositiveFreshRootRoster (N d J : ℕ) (G : Graph) (base : Offer)
    (e : Edge) (w : OffThinForkLayout) : Finset DegreeGateHostMarkedObject :=
  let k := w.1+1
  let l := k+w.2.1
  let r := k+w.2.2
  let A := degreeGateNativeMarkedSector N d l r k G
  (A.attach.filter (fun z=>z.val.1=e ∧
    offNativeSelectedMarkedSector N d l r k (J+1) G base z=.returnShort)).map
      ⟨Subtype.val,Subtype.val_injective⟩

private theorem off_thin_finite_coeff_sum_relative {X : Type*} (A : Finset X)
    (v : X→ℝ) (c W M η ε : ℝ)
    (hW : 0≤W) (hη : 0≤η) (hc : |c|=W)
    (hCount : |(A.card:ℝ)-M|≤ε*M)
    (hCoef : ∀ x∈A,|v x-c|≤η*W) :
    |(∑ x∈A,v x)-M*c|≤(ε+η*(1+ε))*M*W := by
  have hCard : (A.card:ℝ)≤(1+ε)*M := by
    have H := (le_abs_self ((A.card:ℝ)-M)).trans hCount
    linarith
  have hFinite : |(∑ x∈A,v x)-(A.card:ℝ)*c|≤(A.card:ℝ)*(η*W) := by
    have hConst (u : ℝ) : (∑ _x∈A,u) = (A.card:ℝ)*u := by
      simp [Finset.sum_const,nsmul_eq_mul]
    rw [←hConst c,←Finset.sum_sub_distrib,←hConst (η*W)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hCoef)
  have hLeading : |(A.card:ℝ)*c-M*c|≤ε*M*W := by
    rw [←sub_mul,abs_mul,hc]
    exact mul_le_mul_of_nonneg_right hCount hW
  calc
    _ ≤ |(∑ x∈A,v x)-(A.card:ℝ)*c| + |(A.card:ℝ)*c-M*c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le ((∑ x∈A,v x)-(A.card:ℝ)*c) ((A.card:ℝ)*c-M*c)
    _ ≤ ((1+ε)*M)*(η*W)+ε*M*W := by
      exact add_le_add (hFinite.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg hη hW))) hLeading
    _ = _ := by ring

/-- The local prefix and arm length counts use exactly the same
positive native letter total as the native sign. -/
theorem off_thin_positive_fork_term_native_scale (h : ℝ) (hh : 0<h)
    (w : OffThinForkLayout) :
    offThinForkLayoutTerm (degreeGateNormHorizon h) w=
      h^(offThinForkTotal w+1)*(2:ℝ)^w.1*
        ((-1:ℝ)^(offThinForkTotal w+1)*degreeGateForkMass h w.2.1 w.2.2 (w.1+1) 1) := by
  rcases w with ⟨k,a,b⟩
  have hS : h * degreeGatePriorityPrimitive h 1 = degreeGateNormHorizon h := by
    unfold degreeGatePriorityPrimitive degreeGateNormHorizon
    simp only [mul_one]
    rw [←mul_div_assoc]
    exact (div_eq_div_iff (by positivity) (by norm_num)).mpr (by ring)
  simp only [offThinForkLayoutTerm,offThinSignedForkTerm,offThinForkTotal,offFreshDividedPower]
  rw [degree_gate_shared_trunk_fork_mass h hh a b (k+1) 1 (by norm_num),
    degree_gate_chain_mass_closed h hh _ 1 (by norm_num),
    show k+1+(a+b)=k+a+b+1 by omega,←hS,mul_pow,
    show (-2:ℝ)=2*(-1) by norm_num,mul_pow,pow_add (-1:ℝ) (k+a+b) 1,
    pow_add (-1:ℝ) (k+a) b,pow_add (-1:ℝ) k a,pow_add (-1:ℝ) a b]
  ring

theorem off_thin_positive_fresh_cell_coefficient
    (N i d : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hReady : offThinAtomCleanCoeffReady N i G d)
    (dial : ℝ) (hDial : dial∈Icc (0:ℝ) 1) (w : OffThinForkLayout)
    (hw : offThinForkTotal w+1≤longInjectiveMiddleLogCut N 10)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveFreshRootRoster N d (longInjectiveMiddleLogCut N 10) G base e w) :
    let J := longInjectiveMiddleLogCut N 10
    let h := sharedBFLD N i
    let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
    let M := degreeGateModelQ h 1*degreeGateForkMass h w.2.1 w.2.2 (w.1+1) 1
    |degreeGateNativeMarkedCoefficient N d G 1 dial z-(-1:ℝ)^(offThinForkTotal w+1)*M|≤η*M := by
  rcases w with ⟨k,a,b⟩
  have hTotal : k+a+b+1≤longInjectiveMiddleLogCut N 10 := hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
  have hTag := (Finset.mem_filter.mp hu).2.2
  have hClean := off_thin_native_fresh_return_atom_clean N d (k+1+a) (k+1+b) (k+1)
    (longInjectiveMiddleLogCut N 10+1) G base u.val u.property (Or.inl hTag)
  have h := hReady dial hDial (k+1+a) (k+1+b) (k+1) (by omega) (by omega)
    (by omega) u.val u.property hClean
  simpa only [offThinForkTotal,show k+1+a-(k+1)=a by omega,
    show k+1+b-(k+1)=b by omega,show k+1+a+b=k+a+b+1 by omega] using! h

/-- Signed retained prefix and arm sum at one real root and one dial.
The cardinality estimate is needed for the literal selector. No
relative error is summed with a new sign or a different clock. -/
theorem off_thin_positive_fresh_root_price
    (N i d L : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hReady : offThinAtomCleanCoeffReady N i G d)
    (dial : ℝ) (hDial : dial∈Icc (0:ℝ) 1) (μ ε : ℝ) (hμ : 0≤μ) (hε : 0≤ε)
    (hh : 0<sharedBFLD N i) (hδ : 0≤longInjectiveDelta N i) :
    let J := longInjectiveMiddleLogCut N 10
    let h := sharedBFLD N i
    let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
    let Q := degreeGateModelQ h 1
    let S := degreeGateNormHorizon h
    let R := offThinForkLongRetained J L
    let A := offThinPositiveFreshRootRoster N d J G base e
    (∀ w∈R,
      |((A w).card:ℝ)-μ*h^(offThinForkTotal w+1)*2^w.1|≤
        ε*(μ*h^(offThinForkTotal w+1)*2^w.1)) →
    |(∑ w∈R,∑ z∈A w,degreeGateNativeMarkedCoefficient N d G 1 dial z) -
      Q*μ*(∑ w∈R,offThinForkLayoutTerm S w)|≤
      Q*μ*(ε+η*(1+ε))*(S*Real.exp (2*S)) := by
  intro J h η Q S R A hCount
  have hS : 0≤S := by
    unfold S degreeGateNormHorizon
    exact div_nonneg (Real.log_nonneg (by change 1≤1+2*sharedBFLD N i; linarith)) (by norm_num)
  have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
  have hη : 0≤η := by unfold η; positivity
  have hR : R⊆offThinForkTriangle J := fun _ hw=>(Finset.mem_sdiff.mp hw).1
  let v := degreeGateNativeMarkedCoefficient N d G 1 dial
  have hCell (w : OffThinForkLayout) (hw : w∈R) :
      |(∑ z∈A w,v z)-Q*μ*offThinForkLayoutTerm S w|≤
        (Q*μ*(ε+η*(1+ε)))* |offThinForkLayoutTerm S w| := by
    let E := offThinForkTotal w+1
    let F := degreeGateForkMass h w.2.1 w.2.2 (w.1+1) 1
    let M := μ*h^E*2^w.1
    let c := (-1:ℝ)^E*(Q*F)
    have hF : 0≤F := degree_gate_fork_mass_pos h hh _ _ _
    have hc : |c|=Q*F := by
      unfold c
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (mul_nonneg hQ hF)]
    have hCoeff := off_thin_positive_fresh_cell_coefficient N i d G base e hReady dial hDial w
      ((off_thin_fork_long_retained_mem J L w).mp hw).1
    have hErr := off_thin_finite_coeff_sum_relative (A w) v c (Q*F) M η ε
      (mul_nonneg hQ hF) hη hc (hCount w hw) hCoeff
    have hLead : M*c=Q*μ*offThinForkLayoutTerm S w := by
      rw [off_thin_positive_fork_term_native_scale h hh w]
      unfold M c F E
      ring
    have hAbs : M*(Q*F)=Q*μ* |offThinForkLayoutTerm S w| := by
      have hm : 0≤M := by unfold M; positivity
      have H := congrArg abs hLead
      rw [abs_mul,abs_of_nonneg hm,hc,abs_mul,abs_of_nonneg (mul_nonneg hQ hμ)] at H
      exact H
    rw [hLead] at hErr
    calc
      _ ≤ (ε+η*(1+ε))*M*(Q*F) := hErr
      _ = _ := by rw [mul_assoc,hAbs]; ring
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hCell).trans ?_)
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (off_thin_fork_subset_abs_sum J S hS R hR) (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
