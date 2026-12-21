module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeCavity
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalGenerator
public import BookPrivateCavityEndToEnd
public import BookSingleSurvivalPreparedCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical Topology BigOperators ENNReal Interval
noncomputable section

set_option maxHeartbeats 600000 in
theorem degree_gate_zero_native_mass_equals_private {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (τ : T) (n : ℕ) :
    ∀ (e : E) (p : Option T) (t : ℝ), t∈Set.Icc (0:ℝ) 1→
      (C.gatedMass (degreeGateFixedTypeClock τ 0) n e p t).toReal =
      ((C.privateTapeLaw n e p) {x : C.PrivateTape n e p | C.tapeSurvives n e p t x}).toReal := by
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨zero_le_one⟩
  induction n with
  | zero =>
    intro e p t _
    simp [Catalog.gatedMass,Catalog.gatedSurvives,Catalog.gatedTapeLaw,Catalog.privateTapeLaw,Catalog.tapeSurvives]
  | succ n ih =>
    intro e p t ht
    rw [degree_gate_regular_product_toReal C τ 0,tape_survival_product C (n+1) e p t ht]
    simp only [tsub_zero,ENNReal.toReal_one,ite_self,one_mul]
    rw [ENNReal.toReal_ofReal (prod_nonneg fun q _=>sub_nonneg.mpr ((depthHit_bounds C (n+1) e q t ht).2.trans ht.2))]
    apply prod_congr rfl
    intro q _
    have hCont (i : E) := degree_gate_regular_mass_continuous C τ 0 n i (some q)
    rw [degree_gate_regular_hit_toReal_integral C _ n e q t hCont]
    have hClip : (clipTime t:ℝ)=t := congrArg Subtype.val (clipTime_of_mem ht)
    rw [hClip]
    congr 1
    change _=(∫ x in (0:ℝ)..t,C.omit (C.depthHit n) (C.left e q) q x*C.omit (C.depthHit n) (C.right e q) q x)
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x∈Icc (0:ℝ) 1 := by
      rw [uIcc_of_le ht.1] at hx
      exact ⟨hx.1,hx.2.trans ht.2⟩
    dsimp only
    rw [ih (C.left e q) (some q) x hx',ih (C.right e q) (some q) x hx',
      tape_survival_omit C n _ _ x hx',tape_survival_omit C n _ _ x hx']
    have hPos (i : E) : 0≤C.omit (C.depthHit n) i q x :=
      prod_nonneg fun r _=>sub_nonneg.mpr ((depthHit_bounds C n i r x hx').2.trans hx'.2)
    rw [ENNReal.toReal_ofReal (hPos _),ENNReal.toReal_ofReal (hPos _)]

theorem degree_gate_plain_finite_is_native_private (u v : ℕ) (base : Offer)
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q) (hr : canonicalEdge u v∈g)
    (τ : CutFace T) (n : ℕ) :
    let C := physicalCatalog g T hw
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    degreeGateFiniteRoot (degreeGateCoverStart u v base) T (0,1) (fun _=>true) n =
      ((C.privateTapeLaw n e none) {x | C.tapeSurvives n e none 1 x}).toReal := by
  intro C e
  letI : Fact ((0:ℝ≥0∞)≤1) := ⟨zero_le_one⟩
  rw [←degree_gate_sync_zero_plain (degreeGateCoverStart u v base) T (0,1) (fun _=>true) τ.1 n]
  have hv := degree_gate_sync_pay_eq_native_finite u v base g T hw hr n τ 0
  simp only [ENNReal.toReal_zero] at hv
  rw [hv]
  exact degree_gate_zero_native_mass_equals_private C τ n e none 1 (by norm_num)

theorem degree_gate_canonical_callMass_eq_plain_finite
    {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}
    (u v : ℕ) (base : Offer) (hw : ∀ q∈os.toFinset,Eligible g q) (hr : canonicalEdge u v∈g)
    (τ : CutFace os.toFinset) (tag : Root) (n : ℕ) (hn : n=0 ∨ n-1≤L) :
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    (callMass (rootCall (g:=g) (os:=os) (L:=L) tag {e}) n 1).toReal =
      degreeGateFiniteRoot (degreeGateCoverStart u v base) os.toFinset (0,1) (fun _=>true) n := by
  intro e
  let c : Call Root g os L := rootCall tag {e}
  have hf := physical_eager_probability hw n c
    (by simp [c,supportedFocus,rootCall])
    (by simpa [c,rootCall,History.empty] using hn) 1 (by norm_num)
  rw [physicalTapePass,show c.focus={e} by rfl,Finset.prod_singleton,show c.parent=none by rfl] at hf
  change ((Measure.pi (fun _ : Address Root g os L=>clockMeasure))
    {x | ((callScan c n 1).run x).2=true}).toReal=_
  rw [hf]
  exact (degree_gate_plain_finite_is_native_private u v base g os.toFinset hw hr τ n).symm

end
end JSP960.BookPrivateCavity
