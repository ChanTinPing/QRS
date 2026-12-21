module

public import SATEnergyShapeFrontier
public import SATEnergyStationarySlotLaw
@[expose] public section

/-! A literal signed slot keeps its sibling and both complementary arm
products fixed under its own resampling. This lemma is deterministic. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def fixedSlotArm (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval) (sign : Bool) :
    Fin (shapeArm d s sign).1 → Response.SAT.Input :=
  fun i => (y ⟨sign,i,false⟩,y ⟨sign,i,true⟩)

def fixedSlotRoot (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval) : UnitInterval :=
  Response.SAT.report (physicalArm (fixedSlotArm d s y false)) (physicalArm (fixedSlotArm d s y true))

def fixedMarkedEnvironment (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (j : ShapeSlot d s) : UnitInterval×(UnitInterval×UnitInterval) :=
  (y ⟨j.1,j.2.1,!j.2.2⟩,physicalArmApart j.2.1 (fixedSlotArm d s y j.1),
    physicalArm (fixedSlotArm d s y (!j.1)))

theorem physicalArmApart_update {k : ℕ} (j : Fin k) (a : Fin k→Response.SAT.Input) (x : Response.SAT.Input) :
    physicalArmApart j (Function.update a j x)=physicalArmApart j a := by
  apply Subtype.ext
  change (∏ i ∈ Finset.univ.erase j,Response.SAT.stay (Function.update a j x i))=
    ∏ i ∈ Finset.univ.erase j,Response.SAT.stay (a i)
  exact Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

theorem fixedSlotArm_update_other (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (j : ShapeSlot d s) (x : UnitInterval) (r : Bool) (hr : r≠j.1) :
    fixedSlotArm d s (Function.update y j x) r = fixedSlotArm d s y r := by
  funext i
  apply Prod.ext
  · exact Function.update_of_ne (fun h => hr (congrArg Sigma.fst h)) _ _
  · exact Function.update_of_ne (fun h => hr (congrArg Sigma.fst h)) _ _

def patchSlotPair (x : UnitInterval) (b : Bool) (a : Response.SAT.Input) : Response.SAT.Input :=
  if b then (a.1,x) else (x,a.2)

theorem fixedSlotArm_update_same (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (r : Bool) (j : Fin (shapeArm d s r).1) (b : Bool) (x : UnitInterval) :
    fixedSlotArm d s (Function.update y ⟨r,j,b⟩ x) r =
      Function.update (fixedSlotArm d s y r) j (patchSlotPair x b (fixedSlotArm d s y r j)) := by
  funext i
  by_cases hi : i=j
  · subst i
    rw [Function.update_self]
    cases b <;> simp [fixedSlotArm,patchSlotPair,Function.update]
  · rw [Function.update_of_ne hi]
    apply Prod.ext
    · exact Function.update_of_ne (fun h => hi (by
        injection h with _ h'
        exact congrArg Sigma.fst h')) _ _
    · exact Function.update_of_ne (fun h => hi (by
        injection h with _ h'
        exact congrArg Sigma.fst h')) _ _

theorem fixedMarkedEnvironment_update (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (j : ShapeSlot d s) (x : UnitInterval) :
    fixedMarkedEnvironment d s (Function.update y j x) j = fixedMarkedEnvironment d s y j := by
  obtain ⟨r,i,b⟩ := j
  unfold fixedMarkedEnvironment
  rw [fixedSlotArm_update_same,physicalArmApart_update,
    fixedSlotArm_update_other d s y ⟨r,i,b⟩ x (!r) (by cases r <;> simp)]
  congr 1
  cases b <;> simp [Function.update]

theorem fixedSlotRoot_update (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (j : ShapeSlot d s) (x : UnitInterval) :
    fixedSlotRoot d s (Function.update y j x) =
      physicalMarkedReport j.1 x (fixedMarkedEnvironment d s y j) := by
  obtain ⟨r,i,b⟩ := j
  have hAB := fixedSlotArm_update_same d s y r i b x
  have hOpp := fixedSlotArm_update_other d s y ⟨r,i,b⟩ x (!r) (by cases r <;> simp)
  cases r
  · change fixedSlotArm d s (Function.update y ⟨false,i,b⟩ x) true =
      fixedSlotArm d s y true at hOpp
    unfold fixedSlotRoot fixedMarkedEnvironment
    change Response.SAT.report (physicalArm (fixedSlotArm d s (Function.update y ⟨false,i,b⟩ x) false))
      (physicalArm (fixedSlotArm d s (Function.update y ⟨false,i,b⟩ x) true))=_
    rw [hAB,hOpp,physicalArmApart_patch]
    apply congrArg (fun a => Response.SAT.report a (physicalArm (fixedSlotArm d s y true)))
    apply Subtype.ext
    cases b
    · rfl
    · change (physicalArmApart i (fixedSlotArm d s y false)).val * (1-(y ⟨false,i,false⟩).val*x.val) =
        (physicalArmApart i (fixedSlotArm d s y false)).val * (1-x.val*(y ⟨false,i,false⟩).val)
      rw [mul_comm (y ⟨false,i,false⟩).val x.val]
  · change fixedSlotArm d s (Function.update y ⟨true,i,b⟩ x) false =
      fixedSlotArm d s y false at hOpp
    unfold fixedSlotRoot fixedMarkedEnvironment
    change Response.SAT.report (physicalArm (fixedSlotArm d s (Function.update y ⟨true,i,b⟩ x) false))
      (physicalArm (fixedSlotArm d s (Function.update y ⟨true,i,b⟩ x) true))=_
    rw [hAB,hOpp,physicalArmApart_patch]
    apply congrArg (Response.SAT.report (physicalArm (fixedSlotArm d s y false)))
    apply Subtype.ext
    cases b
    · rfl
    · change (physicalArmApart i (fixedSlotArm d s y true)).val * (1-(y ⟨true,i,false⟩).val*x.val) =
        (physicalArmApart i (fixedSlotArm d s y true)).val * (1-x.val*(y ⟨true,i,false⟩).val)
      rw [mul_comm (y ⟨true,i,false⟩).val x.val]

theorem physicalArm_pos_ltOne {k : ℕ} (a : Fin k→Response.SAT.Input) (h : ∀ i,(a i).1.val<1) :
    0<(physicalArm a).val := by
  change 0<∏ i,Response.SAT.stay (a i)
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((mul_le_of_le_one_right (a i).1.property.1 (a i).2.property.2).trans_lt (h i))

theorem physicalArmApart_pos_ltOne {k : ℕ} (a : Fin k→Response.SAT.Input) (h : ∀ i,(a i).1.val<1) (j : Fin k) :
    0<(physicalArmApart j a).val := by
  change 0<∏ i ∈ Finset.univ.erase j,Response.SAT.stay (a i)
  apply Finset.prod_pos
  intro i _
  exact sub_pos.mpr ((mul_le_of_le_one_right (a i).1.property.1 (a i).2.property.2).trans_lt (h i))

theorem fixedSlotRoot_ltOne (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (hg : ∀ j,(y j).val<1) :
    (fixedSlotRoot d s y).val<1 :=
  physical_direct_field_lt_one (physicalArm_pos_ltOne _ (fun _ => hg _))
    (physicalArm_pos_ltOne _ (fun _ => hg _))

theorem fixedMarkedEnvironment_good (d : ℕ) (s : BareShape (d+1)) (y : ShapeSlot d s→UnitInterval)
    (hg : ∀ j,(y j).val<1) (j : ShapeSlot d s) :
    0<(fixedMarkedEnvironment d s y j).2.1.val ∧ 0<(fixedMarkedEnvironment d s y j).2.2.val :=
  ⟨physicalArmApart_pos_ltOne _ (fun _ => hg _) _,physicalArm_pos_ltOne _ (fun _ => hg _)⟩

#print axioms fixedMarkedEnvironment_update
#print axioms fixedSlotRoot_update
#print axioms fixedMarkedEnvironment_good
end Response.SATModel.EnergyBridge
