module

public import SATEnergyFrontierUpdates
@[expose] public section

/-! Every physical one-leaf path is a composition of the true local
Mobius maps. Its fixed-shape derivative is a product of those actual
marked slot slopes, for all legal replacement endpoints. -/
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
open MeasureTheory Set Response.ER
namespace Response.SATModel.EnergyBridge

def fixedPhysicalLeafSlope : (n : ℕ) → (s : BareShape n) →
    (ShapeLeaves n s→UnitInterval) → ShapeLeaves n s → ℝ
  | 0,_,_,_ => 1
  | n+1,s,v,l =>
    let y := fixedChildField n s v
    let S := physicalSignedSlot l.1.1 (fixedMarkedEnvironment n s y l.1)
    S.slope (y l.1).val * fixedPhysicalLeafSlope n (slotShape n s l.1)
      (fun i => v ⟨l.1,i⟩) l.2

theorem marked_environment_eval (negative : Bool) {x : UnitInterval} (hx : x.val<1)
    (z : UnitInterval×(UnitInterval×UnitInterval)) (ha : 0<z.2.1.val) (hd : 0<z.2.2.val) :
    (physicalSignedSlot negative z).den x.val≠0 ∧
    (physicalSignedSlot negative z).eval x.val=(physicalMarkedReport negative x z).val := by
  obtain ⟨b,A,D⟩ := z
  have h1 := slopePairAt_den_pos (b:=b) ha hd hx
  have h2 := actual_slot_mobius (b:=b) ha hd hx
  cases negative
  · exact ⟨h1.1.ne',h2.1⟩
  · exact ⟨h1.2.ne',h2.2⟩

theorem actual_fixedLeaf_path (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (l : ShapeLeaves n s) (hv : ∀ i,(v i).val<1) :
    ∃ T : LeafMobius,∀ x : UnitInterval,x.val<1 →
      T.den x.val≠0 ∧
      T.eval x.val=(windowField n (fixedWindow n s (Function.update v l x))).val ∧
      T.slope x.val=fixedPhysicalLeafSlope n s (Function.update v l x) l := by
  induction n with
  | zero =>
    cases l
    exact ⟨LeafMobius.id,fun x _ => by
      simp [LeafMobius.id,LeafMobius.den,LeafMobius.eval,LeafMobius.slope,fixedPhysicalLeafSlope,
        fixedWindow,windowField]⟩
  | succ n ih =>
    let j := l.1
    let a := fixedChildField n s v
    let z := fixedMarkedEnvironment n s a j
    let R := physicalSignedSlot j.1 z
    let ws := slotShape n s j
    let u := fun i : ShapeLeaves n ws => v ⟨j,i⟩
    have hU (i : ShapeLeaves n ws) : (u i).val<1 := hv _
    obtain ⟨T,hT⟩ := ih ws u l.2 hU
    have ha (i : ShapeSlot n s) : (a i).val<1 :=
      fixedWindow_field_ltOne n (slotShape n s i) _ (fun k => hv ⟨i,k⟩)
    have hZ : 0<z.2.1.val ∧ 0<z.2.2.val := fixedMarkedEnvironment_good n s a ha j
    refine ⟨R.comp T,fun x hx => ?_⟩
    let k := windowField n (fixedWindow n ws (Function.update u l.2 x))
    let v' := Function.update v l x
    have hv' : v'= @Function.update (ShapeLeaves (n+1) s) (fun _ => UnitInterval)
        (Classical.decEq _) v l x := congrArg (fun D => @Function.update _ _ D v l x) (Subsingleton.elim _ _)
    have hU' (p : ShapeLeaves n ws) : (Function.update u l.2 x p).val<1 := by
      by_cases he : p=l.2
      · subst p
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne he]
        exact hU p
    have hK : k.val<1 := fixedWindow_field_ltOne n ws _ hU'
    obtain ⟨hDen,hEval,hSlope⟩ := hT x hx
    have hR := marked_environment_eval j.1 hK z hZ.1 hZ.2
    change R.den k.val≠0 ∧ R.eval k.val=(physicalMarkedReport j.1 k z).val at hR
    change T.eval x.val=k.val at hEval
    have hRden : R.den (T.eval x.val)≠0 := by rw [hEval]; exact hR.1
    have hSlots : fixedChildField n s v'=Function.update a j k := fixedChildField_update n s v l x
    have hRoot : windowField (n+1) (fixedWindow (n+1) s v')=physicalMarkedReport j.1 k z := by
      rw [fixedWindow_root,hSlots,fixedSlotRoot_update]
    have hSlot : fixedChildField n s v' j=k := by rw [hSlots,Function.update_self]
    have hEnv : fixedMarkedEnvironment n s (fixedChildField n s v') j=z := by
      rw [hSlots,fixedMarkedEnvironment_update]
    have hSub : (fun i : ShapeLeaves n ws => v' ⟨j,i⟩)=Function.update u l.2 x := by
      funext i
      by_cases he : i=l.2
      · subst i
        change Function.update v l x l = Function.update u l.2 x l.2
        rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne he]
        apply Function.update_of_ne
        intro h
        obtain ⟨p,L⟩ := l
        exact he (by injection h)
    refine ⟨?_,?_,?_⟩
    · rw [LeafMobius.comp_den R T hDen]
      exact mul_ne_zero hRden hDen
    · rw [LeafMobius.comp_eval R T hDen hRden,hEval,hR.2,← hv',hRoot]
    · rw [LeafMobius.comp_slope R T hDen hRden,hEval,hSlope]
      conv_rhs => rw [fixedPhysicalLeafSlope]
      rw [← hv']
      dsimp only [j, ws] at hSlot hEnv hSub
      dsimp only
      rw [hEnv,hSlot,hSub]

#print axioms marked_environment_eval
#print axioms actual_fixedLeaf_path
end Response.SATModel.EnergyBridge
