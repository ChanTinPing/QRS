module

public import SATEnergyActualSquaredKernel
public import SATEnergyBareWindowProjective
@[expose] public section

/-! At one true marked slot, the cofactor product omits exactly the
marked clause. Swapping which signed arm is processed gives precisely
the two Mobius maps used by the certified squared derivative kernel. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Set Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def physicalArmApart {k : ℕ} (j : Fin k) (p : Fin k → Response.SAT.Input) : UnitInterval :=
  ⟨∏ i ∈ Finset.univ.erase j, Response.SAT.stay (p i),
    ⟨Finset.prod_nonneg (fun i _ => (Response.SAT.stay_mem (p i)).1),
      Finset.prod_le_one₀ (fun i _ => (Response.SAT.stay_mem (p i)).1)
        (fun i _ => (Response.SAT.stay_mem (p i)).2)⟩⟩

theorem physicalArmApart_measurable {k : ℕ} (j : Fin k) :
    Measurable (physicalArmApart j) := by
  apply Measurable.subtype_mk
  unfold Response.SAT.stay
  change Measurable (fun p : Fin k → Response.SAT.Input => ∏ i ∈ Finset.univ.erase j, (1-(p i).1.val*(p i).2.val))
  fun_prop

theorem physicalArmApart_patch {k : ℕ} (j : Fin k) (p : Fin k → Response.SAT.Input) (x : Response.SAT.Input) :
    physicalArm (Function.update p j x) =
      Response.SAT.mult (physicalArmApart j p) (Response.SAT.avoid x.1 x.2) := by
  apply Subtype.ext
  change (∏ i,Response.SAT.stay (Function.update p j x i)) =
    (∏ i ∈ Finset.univ.erase j,Response.SAT.stay (p i))*Response.SAT.stay x
  rw [← Finset.prod_erase_mul _ _ (a:=j) (Finset.mem_univ _), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem physicalArmApart_remove {k : ℕ} (j : Fin (k+1)) (p : Fin (k+1) → Response.SAT.Input) :
    physicalArmApart j p = physicalArm (Fin.removeNth j p) := by
  apply Subtype.ext
  change (∏ i ∈ Finset.univ.erase j,Response.SAT.stay (p i)) =
    ∏ i : Fin k,Response.SAT.stay (p (j.succAbove i))
  have hS : Finset.map j.succAboveEmb Finset.univ=Finset.univ.erase j := by
    ext i
    simp [Fin.succAboveEmb]
  rw [← hS,Finset.prod_map]
  rfl

def attackedArm (A b x : UnitInterval) : UnitInterval :=
  Response.SAT.mult A (Response.SAT.avoid x b)

theorem attackedArm_good {A b x : UnitInterval} (hA : 0<A.val) (hx : x.val<1) :
    0<(attackedArm A b x).val := by
  change 0<A.val*(1-x.val*b.val)
  exact mul_pos hA (sub_pos.mpr ((mul_le_of_le_one_right x.property.1 b.property.2).trans_lt hx))

theorem physical_direct_field (A D : UnitInterval) :
    (Response.SAT.report A D).val=fieldU A.val D.val := rfl

theorem physical_direct_field_lt_one {A D : UnitInterval} (ha : 0<A.val) (hd : 0<D.val) :
    (Response.SAT.report A D).val<1 :=
  (physical_fieldU_range ⟨ha,A.property.2⟩ ⟨hd,D.property.2⟩).2

theorem slopePairAt_den_pos {b A D x : UnitInterval} (ha : 0<A.val) (hd : 0<D.val) (hx : x.val<1) :
    0<(slopePairAt (b,A,D)).1.den x.val ∧ 0<(slopePairAt (b,A,D)).2.den x.val := by
  have hA : A.val∈Set.Ioc 0 1 := ⟨ha,A.property.2⟩
  have hD : D.val∈Set.Ioc 0 1 := ⟨hd,D.property.2⟩
  have hV : fieldV A.val D.val<1 := by
    have he : fieldV A.val D.val=fieldU D.val A.val := by unfold fieldU fieldV fieldW; congr 1; ring
    rw [he]
    exact (physical_fieldU_range hD hA).2
  have h1 : x.val*b.val*fieldV A.val D.val<1 :=
    (mul_le_of_le_one_right (mul_nonneg x.property.1 b.property.1) hV.le).trans_lt
      ((mul_le_of_le_one_right x.property.1 b.property.2).trans_lt hx)
  change 0 < -(b.val*fieldV A.val D.val)*x.val+1 ∧ 0 < -(b.val*fieldV A.val D.val)*x.val+1
  exact ⟨by linarith only [h1],by linarith only [h1]⟩

theorem actual_slot_mobius {b A D x : UnitInterval} (ha : 0<A.val) (hd : 0<D.val) (hx : x.val<1) :
    (slopePairAt (b,A,D)).1.eval x.val = (Response.SAT.report (attackedArm A b x) D).val ∧
    (slopePairAt (b,A,D)).2.eval x.val = (Response.SAT.report D (attackedArm A b x)).val := by
  have hW := physical_fieldW_pos ⟨ha,A.property.2⟩ ⟨hd,D.property.2⟩
  have hR := (slopePairAt_den_pos (b:=b) ha hd hx).1
  change 0 < -(b.val*fieldV A.val D.val)*x.val+1 at hR
  have hk : 1-x.val*b.val*fieldV A.val D.val ≠ 0 := by
    apply ne_of_gt
    linarith only [hR]
  have he : fieldW (A.val*(1-x.val*b.val)) D.val =
      fieldW A.val D.val*(1-x.val*b.val*fieldV A.val D.val) := by
    unfold fieldV
    field_simp [hW.ne']
    unfold fieldW
    ring
  have he' : fieldW D.val (A.val*(1-x.val*b.val)) = fieldW (A.val*(1-x.val*b.val)) D.val := by
    unfold fieldW
    ring
  constructor
  · change (LeafMobius.positiveSign (fieldU A.val D.val) (fieldV A.val D.val) (fieldC A.val D.val) b.val).eval x.val =
      fieldU (A.val*(1-x.val*b.val)) D.val
    rw [LeafMobius.positiveSign_eval]
    change (fieldU A.val D.val+x.val*b.val*fieldC A.val D.val)/(1-x.val*b.val*fieldV A.val D.val) =
      (1-A.val*(1-x.val*b.val))*D.val/fieldW (A.val*(1-x.val*b.val)) D.val
    rw [he]
    unfold fieldU fieldC
    field_simp [hW.ne',hk]
    ring
  · change (LeafMobius.negativeSign (fieldV A.val D.val) b.val).eval x.val =
      fieldU D.val (A.val*(1-x.val*b.val))
    rw [LeafMobius.negativeSign_eval]
    change (1-x.val*b.val)*fieldV A.val D.val/(1-x.val*b.val*fieldV A.val D.val) =
      (1-D.val)*(A.val*(1-x.val*b.val))/fieldW D.val (A.val*(1-x.val*b.val))
    rw [he',he]
    nth_rw 1 [fieldV]
    field_simp [hW.ne',hk]

#print axioms physicalArmApart_patch
#print axioms physicalArmApart_remove
#print axioms actual_slot_mobius
end Response.SATModel.EnergyBridge
