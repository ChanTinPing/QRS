module

public import TrueFourCycleNativeLeftNamedConeChain
public import TrueFourCycleNativeEffectiveCorePortDecompose
@[expose] public section

/-! Pre-stabilization truncation: a change outside the first d named
gates can only propagate back through the d consecutive original
named clocks in strict order. The private scans here still use
their true shrinking local depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem named_step_failed_at_parent_of_disagreement
    (f h : ℕ→ℝ→Bool) (u : ℕ→ℝ) (d : ℕ) (s : ℝ)
    (hStep : ∀ i<d,∀ t,f i t≠h i t → u i<t ∧ f (i+1) (u i)≠h (i+1) (u i))
    (hMismatch : f 0 s≠h 0 s) :
    ∀ i<d,u i < (if i=0 then s else u (i-1)) := by
  let C := fun i : ℕ=>if i=0 then s else u (i-1)
  have hC : ∀ i≤d,f i (C i)≠h i (C i) := by
    intro i
    induction i with
    | zero => intro _; simpa [C] using hMismatch
    | succ i ih =>
      intro hi
      have h := (hStep i (by omega) (C i) (ih (by omega))).2
      simpa [C] using h
  intro i hi
  exact (hStep i hi (C i) (hC i hi.le)).1

theorem same_private_port_clock_same_routed_bit
    (ban : Finset Offer) (x y : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (k : ℕ) (t : ℝ)
    (hE : ∀ a,x (.inr (e,a))=y (.inr (e,a))) :
    routedOutsideBit ban x k e t=routedOutsideBit ban y k e t := by
  unfold routedOutsideBit
  rw [funext hE]

set_option maxHeartbeats 12500000 in
theorem actual_left_cone_shallow_named_difference_forces_ordered_prefix
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (x y : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (q d : ℕ) (hDL : d≤L) (hDQ : d≤q) (s : ℝ)
    (hMark : ∀ j : Fin L,j.val<d→x (.inl (τ j))=y (.inl (τ j)))
    (hOutside : ∀ i<d,∀ e∈(leftNamedConeCall r τ i).focus,
      ∀ a,x (.inr (e,a))=y (.inr (e,a))) :
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    (timed (x∘key) cat nxt q (.inl r) s).2≠(timed (y∘key) cat nxt q (.inl r) s).2 →
    ∀ i : Fin d, x (.inl (τ ⟨i.val,i.isLt.trans_le hDL⟩)) <
      (if i.val=0 then s else
        x (.inl (τ ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) (i.isLt.trans_le hDL)⟩))) := by
  classical
  intro key cat nxt hDiff
  let c := leftNamedConeCall r τ
  let u (i : ℕ) := if hi : i<L then x (.inl (τ ⟨i,hi⟩)) else 2
  let run (get : EffectiveScopedBase g os B ban→ℝ) (i : ℕ) (t : ℝ) :=
    (timed (get∘key) cat nxt (q-i) (.inl (c i)) t).2
  have hPorts := (left_named_cone_call_port_and_admission hinit v xs hV τ hτ r hF hP hSup).1
  have hNamed := left_named_cone_all_actual_named_entries hinit v xs hV τ hτ r hF hP hSup
  have hStep (i : ℕ) (hi : i<d) (t : ℝ) (hm : run x i t≠run y i t) :
      u i<t ∧ run x (i+1) (u i)≠run y (i+1) (u i) := by
    let j : Fin L := ⟨i,hi.trans_le hDL⟩
    let k := q-i-1
    have hK : k+1=q-i := by dsimp [k]; omega
    have hPar (T : OfferType os) (ha : (c i).parent=some T) : T.val∈ban := by
      by_cases hZ : i=0
      · rw [hZ] at ha
        change r.parent=some T at ha
        rw [hP] at ha
        cases ha
      · let a : Fin L := ⟨i-1,by dsimp [j] at *; omega⟩
        have hV' : a.val+1=i := by dsimp [a]; omega
        have hStepA : c (a.val+1)=nextCall (c a.val,τ a) :=
          left_named_cone_call_succ r τ a
        rw [←hV',hStepA] at ha
        have ha' : τ a=T := Option.some.inj ha
        exact (hBan T.val (List.mem_toFinset.mp T.property)).mpr ⟨a,congrArg Subtype.val ha'⟩
    have hStepJ : c (i+1)=nextCall (c i,τ j) := left_named_cone_call_succ r τ j
    have hFuel : q-(i+1)=k := by dsimp [k]; omega
    have hCommon (get : EffectiveScopedBase g os B ban→ℝ) :
        run get i t=true ↔ (∀ e∈(c i).focus,routedOutsideBit ban get (k+1) e t=true) ∧
          (get (.inl (τ j)) < t → run get (i+1) (get (.inl (τ j)))=false) := by
      change (timed (get∘key) cat nxt (q-i) (.inl (c i)) t).2=true ↔ _
      have hLoc := routed_core_bit_eq_named_and_outside_children hinit ban get (c i)
        (hPorts j.castSucc).2 hPar k t
      dsimp only at hLoc
      rw [←hK,hLoc]
      apply and_congr_right
      intro _
      constructor
      · intro hh ht
        have hAdm := (hNamed j.castSucc j).mpr rfl
        have hh' := hh (τ j) hAdm
          ((hBan _ (List.mem_toFinset.mp (τ j).property)).mpr ⟨j,rfl⟩) ht
        change (timed (get∘key) cat nxt (q-(i+1)) (.inl (c (i+1))) (get (.inl (τ j)))).2=false
        rw [hFuel,hStepJ]
        exact hh'
      · intro hh U hU hN ht
        obtain ⟨a,ha⟩ := (hBan U.val (List.mem_toFinset.mp U.property)).mp hN
        have eq : τ a=U := Subtype.ext ha
        subst U
        have hj := Fin.castSucc_inj.mp ((hNamed j.castSucc a).mp hU)
        subst a
        have hh' := hh ht
        change (timed (get∘key) cat nxt (q-(i+1)) (.inl (c (i+1))) (get (.inl (τ j)))).2=false at hh'
        rw [hFuel,hStepJ] at hh'
        exact hh'
    have hUx : u i=x (.inl (τ j)) := by simp [u,j.isLt,j]
    have hUy : u i=y (.inl (τ j)) := hUx.trans (hMark j hi)
    have hOut : (∀ e∈(c i).focus,routedOutsideBit ban x (k+1) e t=true) ↔
        (∀ e∈(c i).focus,routedOutsideBit ban y (k+1) e t=true) := by
      apply forall_congr'
      intro e
      apply imp_congr_right
      intro he
      rw [same_private_port_clock_same_routed_bit ban x y e (k+1) t (hOutside i hi e he)]
    by_contra! hn
    apply hm
    apply Bool.eq_iff_iff.mpr
    rw [hCommon x,hCommon y,←hUx,←hUy,hOut]
    by_cases ht : u i<t
    · simp only [ht,true_implies]
      rw [hn ht]
    · simp [ht]
  have hResult := named_step_failed_at_parent_of_disagreement (run x) (run y) u d s hStep hDiff
  intro i
  have hu : i.val<L := i.isLt.trans_le hDL
  have hu' : i.val-1<L := (Nat.sub_le _ _).trans_lt hu
  have hV₀ : u i.val=x (.inl (τ ⟨i.val,hu⟩)) := by unfold u; rw [dite_eq_left hu]
  have hV₁ : u (i.val-1)=x (.inl (τ ⟨i.val-1,hu'⟩)) := by unfold u; rw [dite_eq_left hu']
  have hRes := hResult i.val i.isLt
  rw [hV₀] at hRes
  by_cases h : i.val=0
  · simpa only [ite_eq_left h] using hRes
  · simpa only [ite_eq_right h,hV₁] using hRes

end
end JSP960.TrueFourCycle
