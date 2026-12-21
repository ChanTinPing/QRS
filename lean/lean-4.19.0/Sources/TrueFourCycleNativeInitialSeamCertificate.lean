module

public import TrueFourCycleNativeInitialLegExtraction
@[expose] public section

/-! For the two witnessed endpoint legs, construct the actual
named seam portfolio used by both chart-membership theorems.
All selected tag pairs are the prescribed directional physical
charges, and no label outside the required core can be picked. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 5200000 in
theorem actual_initial_endpoint_seam_certificate
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (target : EffectiveScopedBase g os B ban)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x target)
    (hF : ∀ b,(physicalCall (leg b).root).focus={coneSpoke v vs (if b then 0 else Fin.last L)}) :
    ∃ (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B)
      (tag : S×Bool↪HostEdge g),
      (Finset.univ \ S).card≤2 ∧
      (∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧
        (.inl (τ j.val) : EffectiveScopedBase g os B ban)≠target) ∧
      (∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)}) ∧
      ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val := by
  classical
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let x₁ (b : Bool) (z : RealRoutedEffectiveAddress Root g os ban B) :=
    x (key z,(leg b).sx (key z))
  let x₂ (b : Bool) (z : RealRoutedEffectiveAddress Root g os ban B) :=
    x (key z,(leg b).sy (key z))
  have hF₀ : (physicalCall (leg true).root).focus={coneSpoke v vs 0} := hF true
  have hF₁ : (physicalCall (leg false).root).focus={coneSpoke v vs (Fin.last L)} := hF false
  obtain ⟨S,dir,o,hSkip,hPaths,hDis⟩ :=
    opposite_routed_legs_choose_disjoint_nonpivot_named_arrivals hinit ban v vs hv τ hτ hBan
      (leg true).root (leg false).root (leg true).focus (leg false).focus hF₀ hF₁
      (leg true).depth (leg false).depth (leg true).cutoff (leg false).cutoff
      (x₁ true) (x₂ true) (x₁ false) (x₂ false) target (leg true).path (leg false).path
      (leg true).route (leg false).route
  have hP (j : S) : Sum.inl (o j)∈(leg (dir j)).path := by
    have h := (hPaths j).1
    cases hd : dir j <;> simpa [hd] using h
  have hPick (j : S) : ∃ e f : HostEdge g,e≠f ∧ (nextCall (o j)).focus={e,f} := by
    let Z := leg (dir j)
    have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
    have hA := routed_pivotal_named_member_has_actual_supported_caller hw ban Z.depth Z.root Z.focus
      Z.cutoff (x₁ (dir j)) (x₂ (dir j)) target Z.path Z.route (o j) (hP j)
    obtain ⟨e,f,hN,hF,_,_,_⟩ := actual_physical_child_pair_from_supported_row hw (o j).1
      hA.2.1 (o j) hA.1
    exact ⟨e,f,hN,hF⟩
  choose e f hNe hF' using hPick
  let tag (z : S×Bool) : HostEdge g := if z.2 then f z.1 else e z.1
  have hTag (j : S) : (nextCall (o j)).focus={tag (j,false),tag (j,true)} := hF' j
  have hInj : Function.Injective tag := by
    rintro ⟨i,b⟩ ⟨j,c⟩ heq
    have hr (z : S×Bool) : (tag z).val∈(physicalCall (nextCall (o z.1))).focus := by
      apply (physicalFocus_mem_iff _ _).mpr
      rw [hTag]
      rcases z with ⟨z,b⟩
      cases b <;> simp [tag]
    have hIj : i=j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hDis i j hn) (hr (i,b))
        ((congrArg Subtype.val heq).symm ▸ hr (j,c))
    subst j
    exact Prod.ext rfl (by cases b <;> cases c <;> simp [tag,hNe i,(hNe i).symm] at heq ⊢)
  refine ⟨S,dir,o,⟨tag,hInj⟩,hSkip,?_,hTag,?_⟩
  · intro j
    rw [←(hPaths j).2.1]
    exact ⟨hP j,rfl,(hPaths j).2.2⟩
  · intro j
    let Z := leg (dir j)
    have hExact := every_routed_named_gate_uses_its_actual_directional_resource_pair hinit ban
      v vs hv (dir j) τ hτ (fun T hT=>by
        obtain ⟨i,hi⟩ := (hBan _ (List.mem_toFinset.mp T.property)).mp hT
        exact ⟨i,Subtype.ext hi.symm⟩) Z.depth Z.root Z.port Z.geometry Z.focus
      (x₁ (dir j)) (x₂ (dir j)) Z.cutoff target Z.path Z.route
      (o j) j.val (hP j) (hPaths j).2.1
    change (physicalCall (nextCall (o j))).focus=_ at hExact
    unfold physicalCall at hExact
    rw [hTag,physicalFocus,Finset.map_insert,Finset.map_singleton] at hExact
    exact hExact

end
end JSP960.TrueFourCycle

