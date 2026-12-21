module

public import TrueFourCycleNativeEffectivePaidMarkers
public import TrueFourCycleNativeLateRawProjection
@[expose] public section

/-! Induced-core marked ancestry for the actual routed effective
score: both clock copies and every paid older child stay tied
to the same one physical-address marker. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3400000 in
theorem routed_effective_flip_has_priced_declared_marker
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (seen : Finset ℕ) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (pivot : EffectiveScopedBase g os B ban) (depth fuel : ℕ) (hf : depth≤fuel)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (hAgree : ∀ a,a≠pivot→l a=r a)
    (t : ℝ) (c : Call Root g os B)
    (hFocus : (physicalCall c).focus⊆seed) (hStart : c.history.back=[])
    (hDepth : depth≤B) (hSup : supportedFocus c) :
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind := logicalMarkerOf (Root:=Root) seed ban
    let L := l∘kind
    let R := r∘kind
    let rcat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let rnext := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let rkey := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ¬RawReach (l∘rkey) rcat rnext depth (.inl c) t →
    ¬RawReach (r∘rkey) rcat rnext depth (.inl c) t →
    (timed (l∘rkey) rcat rnext depth (.inl c) t).2 ≠
      (timed (r∘rkey) rcat rnext depth (.inl c) t).2 →
    ∃ (M : DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed depth)
      (s : List (Address Root g os B)) (u v : ℝ) (swap : Bool),
      let left := if swap then R else L
      let right := if swap then L else R
      M.start=c ∧ M.actions=pivotalActions nextCall c s ∧
      pivotalLast nextCall c left right t s=some (M.last,M.pivot,u,v) ∧
      kind M.pivot=pivot ∧ M.pivot.2=rawMarkerOf ban pivot ∧ v<u ∧
      (∀ m∈pivotalPaidSteps nextCall c left right t s,
        Action.invoke m.1 m.2.1∈M.actions ∧
        kind m.2.1≠pivot ∧ m.2.2.2<m.2.2.1 ∧
        L m.2.1=R m.2.1 ∧ m.2.2.2=L m.2.1 ∧
        ((timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=true ∧
         (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=false ∨
         (timed L cat nextCall fuel (nextCall m.2.1) (L m.2.1)).2=false ∧
         (timed R cat nextCall fuel (nextCall m.2.1) (R m.2.1)).2=true)) := by
  intro cat kind L R rcat rnext rkey hLeft hRight hFlip
  have hW : ordinaryPrivateTail ban c.history.back=[] := by rw [hStart]; rfl
  have hCap : depth+c.history.back.length≤B := by simpa [hStart] using hDepth
  have hNo (get : EffectiveScopedBase g os B ban→ℝ)
      (hNo : ¬RawReach (get∘rkey) rcat rnext depth (.inl c) t) :
      ¬RawReach (get∘kind) cat nextCall depth c t := fun h=>
    hNo (induced_logical_core_raw_reach_routes_true_tag hinit seed seen ban hAll hBan get depth c t
      hSup hFocus hW hCap h)
  have hl := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    l depth c t hSup hFocus hW hCap
  have hr := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    r depth c t hSup hFocus hW hCap
  exact effective_flip_has_priced_declared_marker hinit seed ban pivot depth fuel hf l r hAgree t c
    hFocus hStart (hNo l hLeft) (hNo r hRight) (fun h=>hFlip (hl.symm.trans (h.trans hr)))

end
end JSP960.TrueFourCycle
