module

public import TrueFourCycleNativeLeftNamedConeChain
public import TrueFourCycleNativeEffectivePortLife
public import TrueFourCycleNativeFinitePathRecursion
@[expose] public section

/-! Instantiate the finite named recurrence with the literal routed
left-cone call sequence. Depth and no-tie assumptions are only on
the actual finite horizon set and reached physical edge banks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 25000000 in
theorem actual_left_routed_cone_equals_separated_path
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (sp : Fin (L+1)→HostEdge g) (ri : Fin L→HostEdge g)
    (hSp : ∀ i,(sp i).val=coneSpoke v xs i) (hRi : ∀ i,(ri i).val=coneRim xs i)
    (d q : ℕ) (hDepth : d+1+L≤q)
    (H : Set ℝ) (hTime : ∀ s∈H,s<2) (hMark : ∀ j,get (.inl (τ j))∈H)
    (hRaw : ∀ e,
      (∃ i : Fin (L+1),e=sp i) ∨ (∃ i : Fin L,e=ri i) →
      ¬RawReach (effectivePortClock ban get e) catalog nextCall (d+1) (outsideSingleCall ban B e) 2)
    (hNoTie : ∀ e,
      (∃ i : Fin (L+1),e=sp i) ∨ (∃ i : Fin L,e=ri i) →
      ∀ t∈H, ∀ a∈catalog (outsideSingleCall ban B e),effectivePortClock ban get e a≠t) :
    let C : SeparatedEffectivePath L :=
      ⟨fun i=>effectivePortLife ban get (sp i) d,fun j=>get (.inl (τ j)),
        fun j=>effectivePortLife ban get (ri j) d⟩
    ∀ t∈H,
      (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl r) t).2=effectivePathEndpoint (C.spokeDeaths 0) C.leftSteps t := by
  classical
  intro C
  let path := C.leftSteps
  let c := leftNamedConeCall r τ
  have hStepC (j : Fin L) : c (j.val+1)=nextCall (c j.val,τ j) :=
    left_named_cone_call_succ r τ j
  let P := actualPresentation Root g os B hinit
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let f (i : ℕ) (t : ℝ) := (timed (get∘key) cat nxt (q-i) (.inl (c i)) t).2
  let a (i : ℕ) (t : ℝ) : Bool :=
    decide (∀ e∈(c i).focus,t<effectivePortLife ban get e d)
  have hLen : path.length=L := by simp [path,SeparatedEffectivePath.leftSteps]
  have hG (i : Fin L) : path.get (Fin.cast hLen.symm i)=
      ⟨C.factorMarks i,C.spokeDeaths i.succ,C.sideDeaths i⟩ := by
    simp [path,SeparatedEffectivePath.leftSteps]
    exact ⟨rfl,rfl,rfl⟩
  have hPort := (left_named_cone_call_port_and_admission hinit v xs hV τ hτ r hF hP hSup).1
  have hNamed (i : Fin (L+1)) (j : Fin L) := left_named_cone_all_actual_named_entries hinit v xs
    hV τ hτ r hF hP hSup i j
  have hParent (i : ℕ) (T : OfferType os) (hp : (c i).parent=some T) : T.val∈ban := by
    by_cases hi : i=0
    · rw [hi] at hp
      change r.parent=some T at hp
      rw [hP] at hp
      cases hp
    · by_cases hI : i≤L
      · let j : Fin L := ⟨i-1,by omega⟩
        have hj : j.val+1=i := by dsimp [j]; omega
        have hC := (congrArg c hj).symm.trans (hStepC j)
        rw [hC] at hp
        have hT : (τ j).val=T.val := congrArg Subtype.val (Option.some.inj hp)
        exact (hBan T.val (List.mem_toFinset.mp T.property)).mpr ⟨j,hT⟩
      · have hFreeze (j : ℕ) (hj : L ≤ j) : c j=c L := by
          induction j, hj using Nat.le_induction with
          | base => rfl
          | succ j hj ih =>
            change leftNamedConeCall r τ (j+1)=c L
            rw [leftNamedConeCall,dite_eq_right (by omega)]
            exact ih
        rw [hFreeze i (by omega)] at hp
        by_cases hL : L=0
        · rw [hL] at hp
          change r.parent=some T at hp
          rw [hP] at hp
          cases hp
        · let j : Fin L := ⟨L-1,by omega⟩
          have hj : j.val+1=L := by dsimp [j]; omega
          have hC := (congrArg c hj).symm.trans (hStepC j)
          rw [hC] at hp
          have hT : (τ j).val=T.val := congrArg Subtype.val (Option.some.inj hp)
          exact (hBan T.val (List.mem_toFinset.mp T.property)).mpr ⟨j,hT⟩
  have hF0 : (c 0).focus={sp 0} := by
    ext e
    rw [←physicalFocus_mem_iff]
    change e.val∈(physicalCall r).focus ↔ _
    rw [hF,←hSp 0,Finset.mem_singleton,Finset.mem_singleton]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  have hFS (j : Fin L) : (c (j.val+1)).focus={sp j.succ,ri j} := by
    have hFront := routed_cone_port_focus_eq_frontier P true v xs (fun j=>(τ j).val) (hPort j.succ).1
    have hQ : (physicalCall (c (j.val+1))).focus={coneSpoke v xs j.succ,coneRim xs j} := by
      change (physicalCall (c (j.val+1))).focus=directionalFrontier true v xs j.succ at hFront
      rw [hFront]
      simp only [directionalFrontier,ite_true,coneForwardReach,Fin.val_succ]
      have hI : (Finset.univ.filter (fun k : Fin L=>k.val+1=j.val+1))={j} := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.add_right_cancel_iff]
        exact Fin.ext_iff.symm
      rw [hI,Finset.image_singleton]
      ext w
      simp
    ext e
    rw [←physicalFocus_mem_iff]
    change e.val∈(physicalCall (c (j.val+1))).focus ↔ _
    rw [hQ,←hSp j.succ,←hRi j]
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff]
  have hBank (i : Fin (L+1)) (e : HostEdge g) (he : e∈(c i.val).focus) :
      (∃ j : Fin (L+1),e=sp j)∨(∃ j : Fin L,e=ri j) := by
    by_cases hi : i.val=0
    · rw [hi,hF0,Finset.mem_singleton] at he
      exact .inl ⟨0,he⟩
    · let j : Fin L := ⟨i.val-1,by have := i.isLt; omega⟩
      have hj : j.val+1=i.val := by dsimp [j]; omega
      rw [←hj,hFS j,Finset.mem_insert,Finset.mem_singleton] at he
      exact he.elim (fun hf=>.inl ⟨j.succ,hf⟩) (fun hf=>.inr ⟨j,hf⟩)
  have hRec (i : Fin (L+1)) (t : ℝ) (ht : t∈H) :
      f i.val t=true ↔ a i.val t=true ∧
        ∀ j : Fin L,i=j.castSucc→C.factorMarks j<t→f (j.val+1) (C.factorMarks j)=false := by
    let k := q-i.val-1
    have hk : k+1=q-i.val := by dsimp [k]; have := i.isLt; omega
    change (timed (get∘key) cat nxt (q-i.val) (.inl (c i.val)) t).2=true ↔ _
    rw [←hk]
    have hLoc := routed_core_bit_eq_named_and_outside_children hinit ban get (c i.val) (hPort i).2
      (hParent i.val) k t
    dsimp only at hLoc
    rw [hLoc]
    simp only [a,decide_eq_true_eq]
    constructor
    · rintro ⟨ho,hm⟩
      refine ⟨fun e he=>?_,?_⟩
      · apply (effective_port_life_stable_on_real_private_raw_cut ban get e d (k+1) (by omega)
          (hRaw e (hBank i e he)) t (hTime t ht) (hNoTie e (hBank i e he) t ht)).mp
        exact ho e he
      · intro j hj ht'
        have hA := hm (τ j) ((hNamed i j).mpr hj) ((hBan _ (List.mem_toFinset.mp (τ j).property)).mpr ⟨j,rfl⟩) ht'
        have hi : i.val=j.val := congrArg Fin.val hj
        have hK : q-(j.val+1)=k := by dsimp [k]; omega
        change (timed (get∘key) cat nxt (q-(j.val+1)) (.inl (c (j.val+1))) (C.factorMarks j)).2=false
        rw [hK,hStepC j,←hi]
        exact hA
    · rintro ⟨ho,hm⟩
      refine ⟨fun e he=>?_,?_⟩
      · apply (effective_port_life_stable_on_real_private_raw_cut ban get e d (k+1) (by omega)
          (hRaw e (hBank i e he)) t (hTime t ht) (hNoTie e (hBank i e he) t ht)).mpr
        exact ho e he
      · intro T hT hB ht'
        obtain ⟨j,hj⟩ := (hBan T.val (List.mem_toFinset.mp T.property)).mp hB
        have eq : τ j=T := Subtype.ext hj
        subst T
        have hIj := (hNamed i j).mp hT
        have hi : i.val=j.val := congrArg Fin.val hIj
        have hK : q-(j.val+1)=k := by dsimp [k]; omega
        have hA := hm j hIj ht'
        change (timed (get∘key) cat nxt (q-(j.val+1)) (.inl (c (j.val+1))) (C.factorMarks j)).2=false at hA
        rw [hK,hStepC j,←hi] at hA
        exact hA
  have hLast (t : ℝ) (ht : t∈H) : f path.length t=a path.length t := by
    rw [hLen]
    apply Bool.eq_iff_iff.mpr
    have hRec' : f L t=true ↔ _ := hRec (Fin.last L) t ht
    rw [hRec']
    simp only [Fin.val_last,and_iff_left_iff_imp]
    intro _ j hj
    exfalso
    have hp : L=j.val := congrArg Fin.val hj
    have hjlt : j.val<L := j.isLt
    omega
  have hStep (i : Fin path.length) (t : ℝ) (ht : t∈H) :
      f i.val t=(a i.val t && !(decide ((path.get i).mark<t) && f (i.val+1) (path.get i).mark)) := by
    let j := Fin.cast hLen i
    have hData : path.get i=⟨C.factorMarks j,C.spokeDeaths j.succ,C.sideDeaths j⟩ :=
      (congrArg (fun k=>path.get k) (show i=Fin.cast hLen.symm j from Fin.ext rfl)).trans (hG j)
    rw [hData]
    change f j.val t=(a j.val t && !(decide (C.factorMarks j<t) && f (j.val+1) (C.factorMarks j)))
    apply Bool.eq_iff_iff.mpr
    have hRec' : f j.val t=true ↔ _ := hRec j.castSucc t ht
    rw [hRec']
    simp only [Fin.val_castSucc,Bool.and_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff,decide_eq_false_iff_not]
    apply and_congr_right
    intro _
    constructor
    · intro h
      by_cases hq : C.factorMarks j<t
      · exact .inr (h j rfl hq)
      · exact .inl hq
    · intro h z hz hz'
      have he : z=j := (Fin.castSucc_inj.mp hz.symm)
      subst z
      exact h.elim (fun hn=>(hn hz').elim) id
  have hNext (i : Fin path.length) (t : ℝ) (_ : t∈H) :
      a (i.val+1) t=decide (t<(path.get i).nextDeath ∧ t<(path.get i).sideDeath) := by
    let j := Fin.cast hLen i
    have hData : path.get i=⟨C.factorMarks j,C.spokeDeaths j.succ,C.sideDeaths j⟩ :=
      (congrArg (fun k=>path.get k) (show i=Fin.cast hLen.symm j from Fin.ext rfl)).trans (hG j)
    rw [hData]
    change decide (∀ e∈(c (j.val+1)).focus,t<effectivePortLife ban get e d)=_
    rw [hFS j]
    simp [C]
  have hMark' (i : Fin path.length) : (path.get i).mark∈H := by
    let j := Fin.cast hLen i
    have hData : path.get i=⟨C.factorMarks j,C.spokeDeaths j.succ,C.sideDeaths j⟩ :=
      (congrArg (fun k=>path.get k) (show i=Fin.cast hLen.symm j from Fin.ext rfl)).trans (hG j)
    rw [hData]
    exact hMark j
  have hStart (t : ℝ) (_ : t∈H) : a 0 t=decide (t<C.spokeDeaths 0) := by
    unfold a
    rw [hF0]
    simp [C]
  intro t ht
  have hResult := finite_named_port_recursion_equals_effective_path path H f a (C.spokeDeaths 0)
    hLast hMark' hStep hNext hStart t ht
  exact hResult

end
end JSP960.TrueFourCycle
