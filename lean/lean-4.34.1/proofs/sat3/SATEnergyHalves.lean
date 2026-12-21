module

public import SATEnergyOwnerReveal
public import SATEnergyVariableDepthSufficiency
@[expose] public section

noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Reveal
open EnergyBridge CensusReturn
variable {d : ℕ} {Γ : SignedReports d}
set_option maxRecDepth 4000
set_option maxHeartbeats 440000

def Veq (k : Fin (d+1)) (a b : L d) : Prop :=
  a.1 = b.1 ∧ (a.2.1 k).1 = (b.2.1 k).1

def Ceq (k : Fin (d+1)) (a b : L d) : Prop :=
  (a.2.1 k).2 = (b.2.1 k).2

theorem veq_symm (k : Fin (d+1)) (a b : L d) (h : Veq k a b) : Veq k b a :=
  ⟨h.1.symm,h.2.symm⟩

theorem ceq_symm (k : Fin (d+1)) (a b : L d) (h : Ceq k a b) : Ceq k b a :=
  Eq.symm h

theorem active_signs {s : Bool} {t : PublicType} {x : Fin t.1 → L d}
    (h : wordRate d s t x ≠ 0) : publicSigns s ⟨t.1,x⟩ = t.2 := by
  by_contra hn
  exact h (by rw [wordRate,ite_eq_right hn])

theorem first_variable (hb : CountableBayes d Γ) : Knows Γ false (Veq 0) := by
  refine knows_step (R:=fun _ _=>True) hb (fun _ _ _=>trivial) (fun _ _ _=>Eventually.of_forall fun _ _=>trivial) ?_
  intro t i x y hx hy _
  exact ⟨congrFun ((active_signs hx).trans (active_signs hy).symm) i,Subsingleton.elim (α:=Unit) _ _⟩

theorem clause_origin {t : PublicType} {x : Fin t.1 → L d}
    (h : wordRate d true t x ≠ 0) : ∃ v,actualClauseSignedWord d v = ⟨t.1,x⟩ := by
  let _ : MeasurableSingletonClass (CountedReport (L d)) := countedReport_singleton
  by_contra hn
  have he : actualClauseSignedWord d ⁻¹' {⟨t.1,x⟩} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => hn ⟨v,hv⟩
  exact h (by rw [wordRate,ite_eq_left (active_signs h),nativeLiteralWordSides_apply_clause,
    actualClauseSignedWordLaw,_root_.smul_apply,smul_eq_mul,Measure.map_apply
      (actualClauseSignedWord_measurable d) (measurableSet_singleton _),he,measure_empty,mul_zero])

theorem variable_origin {t : PublicType} {x : Fin t.1 → L d}
    (h : wordRate d false t x ≠ 0) : ∃ v,actualVariableSignedWord d v = ⟨t.1,x⟩ := by
  let _ : MeasurableSingletonClass (CountedReport (L d)) := countedReport_singleton
  by_contra hn
  have he : actualVariableSignedWord d ⁻¹' {⟨t.1,x⟩} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => hn ⟨v,hv⟩
  exact h (by rw [wordRate,ite_eq_left (active_signs h),nativeLiteralWordSides_apply_variable,
    actualVariableSignedWordLaw,Measure.map_apply
      (actualVariableSignedWord_measurable d) (measurableSet_singleton _),he,measure_empty])

theorem clause_step (k : Fin (d+1)) : Step true (Veq k) (Ceq k) := by
  rintro ⟨n,t⟩ i x y hx hy H
  obtain ⟨v,hv⟩ := clause_origin hx
  obtain ⟨w,hw⟩ := clause_origin hy
  have hn : 3=n := congrArg Sigma.fst hv
  subst n
  have hv' : (actualClauseSignedWord d v).2 = x := sigma_mk_injective hv
  have hw' : (actualClauseSignedWord d w).2 = y := sigma_mk_injective hw
  clear hx hy hv hw
  subst x y
  change Fin 3 at i
  fin_cases i
  · exact Prod.ext (H ⟨1,show (1:Fin 3) ≠ 0 from by decide⟩).2 (H ⟨2,show (2:Fin 3) ≠ 0 from by decide⟩).2
  · exact Prod.ext (H ⟨0,show (0:Fin 3) ≠ 1 from by decide⟩).2 (H ⟨2,show (2:Fin 3) ≠ 1 from by decide⟩).2
  · exact Prod.ext (H ⟨0,show (0:Fin 3) ≠ 2 from by decide⟩).2 (H ⟨1,show (1:Fin 3) ≠ 2 from by decide⟩).2

#print axioms first_variable
#print axioms clause_step
end Response.SATModel.ReverseReport.Reveal
end

noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Reveal
open EnergyBridge CensusReturn
variable {d : ℕ} {Γ : SignedReports d}
set_option maxRecDepth 4000
set_option maxHeartbeats 440000

theorem keep_full {n : ℕ} (k : ℕ) (x y : Fin n → WholeClauseHalf)
    (h : ∀ j, bareChildShape k (x j) = bareChildShape k (y j)) :
    rawRead (bareChildShape k) ⟨n,x⟩ = rawRead (bareChildShape k) ⟨n,y⟩ :=
  congrArg (Sigma.mk n) (funext h)

theorem keep_except {n : ℕ} (k : ℕ) (x y : Fin n → WholeClauseHalf)
    (i : Fin n) (h : ∀ j, j ≠ i → bareChildShape k (x j) = bareChildShape k (y j)) :
    rawRead (bareChildShape k) (removeClausePort i.val ⟨n,x⟩) =
      rawRead (bareChildShape k) (removeClausePort i.val ⟨n,y⟩) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [removeClausePort,removeClausePort,dite_eq_left i.isLt,dite_eq_left i.isLt]
    exact keep_full k _ _ fun j => h _ (i.succAbove_ne j)

theorem raw_j {n : ℕ} (x : Fin n → WholeClauseHalf) (j : Fin n) :
    rawClauseAt j.val ⟨n,x⟩ = x j := by
  simp only [rawClauseAt,pickCounted,dite_eq_left j.isLt,Bool.false_eq_true,ite_false,ite_true]

abbrev vw {p n : ℕ} (d : ℕ) (a : Fin p → WholeClauseHalf) (b : Fin n → WholeClauseHalf)
    (z : MarkedPath) : Fin (n+p) → L d := (actualVariableSignedWord d ((⟨p,a⟩,⟨n,b⟩),z)).2

theorem vel {p n : ℕ} (d : ℕ) (a : Fin p → WholeClauseHalf) (b : Fin n → WholeClauseHalf)
    (z : MarkedPath) (j : Fin n) :
    vw d a b z (Fin.castAdd p j) =
      variablePortSymbol d false j.val ((⟨p,a⟩,⟨n,b⟩),z) :=
  by
    let w : RootVariableWorld := ((⟨p,a⟩,⟨n,b⟩),z)
    change Fin.addCases (motive:=fun _ => L d)
      (fun t : Fin n => variablePortSymbol d false t.val w)
      (fun t : Fin p => variablePortSymbol d true t.val w)
      (Fin.castAdd p j) = _
    rw [Fin.addCases_left]

theorem ver {p n : ℕ} (d : ℕ) (a : Fin p → WholeClauseHalf) (b : Fin n → WholeClauseHalf)
    (z : MarkedPath) (j : Fin p) :
    vw d a b z (Fin.natAdd n j) =
      variablePortSymbol d true j.val ((⟨p,a⟩,⟨n,b⟩),z) :=
  by
    let w : RootVariableWorld := ((⟨p,a⟩,⟨n,b⟩),z)
    change Fin.addCases (motive:=fun _ => L d)
      (fun t : Fin n => variablePortSymbol d false t.val w)
      (fun t : Fin p => variablePortSymbol d true t.val w)
      (Fin.natAdd n j) = _
    rw [Fin.addCases_right]

theorem aligned {p n : ℕ} (k : Fin d) (a a' : Fin p → WholeClauseHalf) (b b' : Fin n → WholeClauseHalf)
    (z z' : MarkedPath) (i : Fin (n + p))
    (H : ∀ t : OtherSlots i, Ceq k.castSucc (vw d a b z t.val) (vw d a' b' z' t.val)) :
    Veq k.succ (vw d a b z i) (vw d a' b' z' i) := by
  have hl (j : Fin n) (hj : Fin.castAdd p j ≠ i) :
      bareChildShape k.val (b j) = bareChildShape k.val (b' j) := by
    have hv := H ⟨_,hj⟩
    simp only [vel] at hv
    change bareChildShape k.val (rawClauseAt j.val ⟨n,b⟩) =
      bareChildShape k.val (rawClauseAt j.val ⟨n,b'⟩) at hv
    rwa [raw_j b j, raw_j b' j] at hv
  have hr (j : Fin p) (hj : Fin.natAdd n j ≠ i) :
      bareChildShape k.val (a j) = bareChildShape k.val (a' j) := by
    have hv := H ⟨_,hj⟩
    simp only [ver] at hv
    change bareChildShape k.val (rawClauseAt j.val ⟨p,a⟩) =
      bareChildShape k.val (rawClauseAt j.val ⟨p,a'⟩) at hv
    rwa [raw_j a j, raw_j a' j] at hv
  induction i using Fin.addCases with
  | left j =>
    rw [vel,vel]
    refine ⟨rfl,?_⟩
    exact Prod.ext (keep_full k.val a a' (fun l => hr l (by simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]; omega)))
      (keep_except k.val b b' j (fun l h => hl l (fun e => h (Fin.castAdd_inj.mp e))))
  | right j =>
    rw [ver,ver]
    refine ⟨rfl,?_⟩
    exact Prod.ext (keep_full k.val b b' (fun l => hl l (by simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd]; omega)))
      (keep_except k.val a a' j (fun l h => hr l (by simp only [ne_eq,Fin.ext_iff,Fin.val_natAdd]; omega)))

#print axioms aligned
end Response.SATModel.ReverseReport.Reveal
end

noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Reveal
open EnergyBridge CensusReturn
variable {d : ℕ} {Γ : SignedReports d}
set_option maxRecDepth 4000
set_option maxHeartbeats 440000

theorem variable_counts {t : PublicType} {x : Fin t.1 → L d}
    (h : wordRate d false t x ≠ 0) {w : RootVariableWorld}
    (hw : actualVariableSignedWord d w = ⟨t.1,x⟩) (s : Bool) :
    (originalSignArm w.1 s).1 = (Finset.univ.filter (fun i => t.2 i = s)).card := by
  have he : signedProfile Prod.fst (actualVariableSignedWord d w) s =
      (originalSignArm w.1 s).1 := by
    rw [actualVariableSignedWord,signedProfile_join]
    cases s <;> rfl
  rw [←he,hw,←active_signs h]
  rfl

theorem variable_step (k : Fin d) : Step false (Ceq k.castSucc) (Veq k.succ) := by
  rintro ⟨m,t⟩ i x y hx hy H
  obtain ⟨v,hv⟩ := variable_origin hx
  obtain ⟨w,hw⟩ := variable_origin hy
  have ht := (variable_counts hx hv true).trans (variable_counts hy hw true).symm
  have hf := (variable_counts hx hv false).trans (variable_counts hy hw false).symm
  rcases v with ⟨⟨⟨p,a⟩,⟨n,b⟩⟩,z⟩
  rcases w with ⟨⟨⟨p',a'⟩,⟨n',b'⟩⟩,z'⟩
  change p = p' at ht
  change n = n' at hf
  subst p' n'
  have hn : n+p=m := congrArg Sigma.fst hv
  subst m
  have hv' : vw d a b z = x := sigma_mk_injective hv
  have hw' : vw d a' b' z' = y := sigma_mk_injective hw
  clear hx hy hv hw
  subst x y
  exact aligned k a a' b b' z z' i H

theorem knows_halves (hb : CountableBayes d Γ) (k : Fin (d+1)) :
    Knows Γ false (Veq k) ∧ Knows Γ true (Ceq k) := by
  suffices hv : Knows Γ false (Veq k) from
    ⟨hv,knows_step hb (veq_symm k) hv (clause_step k)⟩
  induction k using Fin.induction with
  | zero => exact first_variable hb
  | succ k ih =>
    exact knows_step hb (ceq_symm k.castSucc)
      (knows_step hb (veq_symm k.castSucc) ih (clause_step k.castSucc)) (variable_step k)

#print axioms knows_halves
end Response.SATModel.ReverseReport.Reveal
end

