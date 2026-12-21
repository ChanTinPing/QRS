module

public import TrueFourCycleNativeInitialThreeColor
@[expose] public section

/-! The two routed active legs on their one literal scoped tape.
All selected fresh named rows belong simultaneously to their
fixed hybrid; the associated time order is forced by the
directional rank on that same side. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

structure InitialActiveLinkLeg
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (τ : Fin L→OfferType os) (dir : Bool)
    (x : ScopeKeys g os B ban Rep→ℝ) (pivot : EffectiveScopedBase g os B ban) where
  sx : EffectiveScopedBase g os B ban→Rep
  sy : EffectiveScopedBase g os B ban→Rep
  agree : ∀ a,a≠pivot → sx a=sy a
  depth : ℕ
  root : Call Root g os B
  port : Fin (L+1)
  geometry : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) root port
  focus : supportedFocus root
  cutoff : ℝ
  path : List (RealRoutedEffectiveAddress Root g os ban B)
  raw₁ : ¬RawReach (fun a=>x (realRoutedEffectiveKey ban a,sx (realRoutedEffectiveKey ban a)))
    (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) depth (.inl root) cutoff
  raw₂ : ¬RawReach (fun a=>x (realRoutedEffectiveKey ban a,sy (realRoutedEffectiveKey ban a)))
    (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) depth (.inl root) cutoff
  route : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
    (realRoutedEffectiveKey ban) pivot depth
    (fun a=>x (realRoutedEffectiveKey ban a,sx (realRoutedEffectiveKey ban a)))
    (fun a=>x (realRoutedEffectiveKey ban a,sy (realRoutedEffectiveKey ban a))) cutoff
      (realRoutedEffectiveCatalogue ban (.inl root)) path

theorem fixed_initial_named_original_rows_and_order
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (x : ScopeKeys g os B ban Rep→ℝ) (pivot : EffectiveScopedBase g os B ban)
    (leg : ∀ b : Bool,InitialActiveLinkLeg (Root:=Root) hinit ban v vs τ b x pivot)
    (q : ℕ) (hDepth : ∀ b,(leg b).depth≤q+1) (hCap : q≤B)
    (ter : HostEdge g→List (OfferType (trimOffers os ban)))
    (hPin : ∀ e a,pivot=.inr (e,a) → List.IsPrefix (addressGateWord a) (ter e))
    (S : Finset (Fin L)) (dir : S→Bool) (o : S→Address Root g os B)
    (hO : ∀ j,Sum.inl (o j)∈(leg (dir j)).path ∧ (o j).2=τ j.val ∧
      (.inl (τ j.val) : EffectiveScopedBase g os B ban)≠pivot)
    (tag : S×Bool→HostEdge g)
    (hTag : ∀ j,(nextCall (o j)).focus={tag (j,false),tag (j,true)}) :
    let mark (j : S) := x (.inl (τ j.val),(leg (dir j)).sx (.inl (τ j.val)))
    (∀ j b,privateRowPass (retainedSideCatalog {ter (tag (j,b))} (rootCall (L:=B) (tag (j,b)) {tag (j,b)}))
      q (mark j)
      (fun r=>x (taggedAttachmentScopeEmbedding ban
        (r,(leg (dir j)).sx (.inr (r.1.root,unitAddressOfTagged r)))))) ∧
    ∀ i j,dir i=dir j → mark i<mark j → routedNamedRank (dir i) j.val<routedNamedRank (dir i) i.val := by
  classical
  intro mark
  let hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  constructor
  · intro j b
    let Z := leg (dir j)
    have hN : (.inl (o j).2 : EffectiveScopedBase g os B ban)≠pivot := by rw [(hO j).2.1]; exact (hO j).2.2
    have hAff : tag (j,b)∈({tag (j,false),tag (j,true)} : Finset (HostEdge g)) := by cases b <;> simp
    have h := actual_named_mark_fixed_direction_two_tagged_rows ban hw x Z.sx Z.sy pivot Z.agree
      ter hPin q Z.depth (hDepth _) hCap Z.root Z.focus Z.cutoff Z.path (o j) (hO j).1 hN
      (tag (j,false)) (tag (j,true)) (hTag j) Z.raw₁ Z.raw₂ Z.route (tag (j,b)) hAff
    simpa [Z,mark,(hO j).2.1] using h
  · intro i j hc ht
    let Z := leg (dir i)
    let X : EffectiveScopedBase g os B ban→ℝ := fun z=>x (z,Z.sx z)
    let Y : EffectiveScopedBase g os B ban→ℝ := fun z=>x (z,Z.sy z)
    have hJ : Sum.inl (o j)∈Z.path := by
      change Sum.inl (o j)∈(leg (dir i)).path
      rw [hc]
      exact (hO j).1
    exact actual_paid_named_clock_order_reverses_named_ordinal hinit ban v vs hv (dir i) τ hτ hBan
      Z.depth Z.root Z.port Z.geometry Z.focus Z.cutoff X Y pivot Z.path Z.route
      (o i) (o j) i.val j.val (hO i).1 hJ (hO i).2.1 (hO j).2.1 (hO i).2.2 (hO j).2.2
      (by
        change x (.inl (τ i.val),(leg (dir i)).sx (.inl (τ i.val))) <
          x (.inl (τ j.val),(leg (dir i)).sx (.inl (τ j.val)))
        rw [hc]
        change x (.inl (τ i.val),(leg (dir i)).sx (.inl (τ i.val))) <
          x (.inl (τ j.val),(leg (dir j)).sx (.inl (τ j.val))) at ht
        rwa [hc] at ht)

end
end JSP960.TrueFourCycle

