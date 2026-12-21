module

public import TrueFourCycleNativeInitialClosureIsolation
@[expose] public section

/-! On the named-pivot sector the effective scanners never
enter any retained private spine. The paid marked word consists
only of the selected named gates; the pivot itself remains
unexposed, not a conditional slot in the clock density. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 3300000 in
theorem actual_initial_named_pivot_chart_membership
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (hx : Function.Injective x) (hUnit : ∀ p,x p∈Icc (0:ℝ) 1)
    (y : OfferType os)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x (.inl y))
    (q : ℕ) (hDep : ∀ b,(leg b).depth≤q+1) (hCap : q≤B)
    (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B)
    (hO : ∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧ (τ j.val)≠y)
    (tag : S×Bool↪HostEdge g)
    (hTag : ∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)}) :
    let cl (j : S×Bool) : Call (HostEdge g) g (trimOffers os ban) B := rootCall (tag j) {tag j}
    let r (j : S) : EffectiveScopedBase g os B ban := .inl (τ j.val)
    let rPin (j : S) : Rep := (leg (dir j)).sx (r j)
    let rSide (j : S×Bool) (a : Address (HostEdge g) g (trimOffers os ban) B) : Rep :=
      (leg (dir j.1)).sx (.inr (a.1.root,unitAddressOfTagged a))
    let mark (j : S) := x (r j,rPin j)
    let bank (j : S×Bool) (a : Address (HostEdge g) g (trimOffers os ban) B) :=
      x (taggedAttachmentScopeEmbedding ban (a,rSide j a))
    let rank (j : S) := L-routedNamedRank (dir j) j.val
    (∀ b,routedPrivateMembers ban (leg b).path=[]) ∧
    (∀ j,(cl j).history.back.length+q≤B) ∧
    (∀ i j,(cl i).root=(cl j).root → i=j) ∧
    Function.Injective r ∧
    Function.Injective mark ∧ (∀ j,mark j∈Icc (0:ℝ) 1) ∧
    (∀ i j,dir i=dir j → mark i<mark j → rank i<rank j) ∧
    ∀ j,privateRowPass (retainedSideCatalog {[]} (cl j)) q (mark j.1) (bank j) := by
  classical
  intro cl r rPin rSide mark bank rank
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hNamed := fixed_initial_named_original_rows_and_order hinit ban v vs hv τ hτ hBan
    x (.inl y) leg q hDep hCap (fun _=>[]) (fun _ _ h=>by cases h) S dir o
    (fun j=>⟨(hO j).1,(hO j).2.1,fun he=>(hO j).2.2 (Sum.inl.inj he)⟩) tag hTag
  have hInj : Function.Injective r := fun _ _ h=>Subtype.ext
    (named_cone_offers_distinct v vs hv τ hτ (Sum.inl.inj h))
  refine ⟨?_,?_,fun _ _ h=>tag.injective h,hInj,?_,fun _=>hUnit _,?_,fun j=>hNamed.1 j.1 j.2⟩
  · intro b
    let Z := leg b
    exact routed_named_pivot_has_no_private_members hw ban Z.depth Z.root Z.focus Z.cutoff _ _ y Z.path Z.route
  · intro j
    simpa [cl,rootCall,History.empty] using hCap
  · intro i j h
    exact hInj (congrArg Prod.fst (hx h))
  · intro i j hd ht
    have hD := hNamed.2 i j hd ht
    have hBound : routedNamedRank (dir i) i.val≤L := by
      unfold routedNamedRank
      split <;> omega
    change L-routedNamedRank (dir i) i.val<L-routedNamedRank (dir j) j.val
    rw [←hd]
    omega

end
end JSP960.TrueFourCycle

