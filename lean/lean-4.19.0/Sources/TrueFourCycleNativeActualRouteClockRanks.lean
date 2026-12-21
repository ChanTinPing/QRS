module

public import TrueFourCycleNativeInitialPaidChart
@[expose] public section

/-! A paid selector inherits the true order on its own leg.
Comparing two names by their clocks reverses catalogue depth;
both named directional ranks and private address depths use
this same fact. No comparisons between distinct hybrid banks
are assumed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section

theorem paid_route_rank_reverses_mark_clock
    {O Key R : Type*} {child : O→List O} {key : O→Key} {pivot : Key}
    {m : ℕ} {X Y : Key→ℝ} {t : ℝ} {row path : List O}
    (h : PairedPivotPath child key pivot m (X∘key) (Y∘key) t row path)
    (φ : O→Option R) (depth : R→ℕ)
    (hRank : (path.filterMap φ).Pairwise (fun a b=>depth a<depth b))
    {a b : O} (ha : a∈path) (hb : b∈path)
    (hAp : key a≠pivot) (hBp : key b≠pivot)
    {i j : R} (hφa : φ a=some i) (hφb : φ b=some j) (hClk : X (key a)<X (key b)) :
    depth j<depth i := by
  let word := markedRouteClocks (X∘key) (Y∘key) path
  have hPr := marked_route_clocks_project (X∘key) (Y∘key) path
  have hOrd := marked_route_clocks_decrease child key pivot m (X∘key) (Y∘key) t row path h
  have hMem (q : O) (hq : q∈path) (hP : key q≠pivot) : (q,X (key q))∈word := by
    have h' : q∈word.map Prod.fst := hPr.symm ▸ hq
    obtain ⟨w,hw,hW⟩ := List.mem_map.mp h'
    have hA := (hOrd.2.2.2 w hw (fun hh=>hP (hW ▸ hh))).1
    change w.2=X (key w.1) at hA
    have hEq : w=(q,X (key q)) := Prod.ext hW (hA.trans (congrArg (X∘key) hW))
    exact hEq ▸ hw
  obtain ⟨a₀,ha₀,hA⟩ := List.mem_iff_getElem.mp (hMem a ha hAp)
  obtain ⟨b₀,hb₀,hB⟩ := List.mem_iff_getElem.mp (hMem b hb hBp)
  have hb₁ : b₀<a₀ := by
    have ht := List.pairwise_iff_getElem.mp (show word.Pairwise (fun u v=>v.2<u.2) from hOrd.2.1)
    rcases lt_trichotomy a₀ b₀ with hh|hh|hh
    · have h' := ht a₀ b₀ ha₀ hb₀ hh
      rw [hA,hB] at h'
      exact (lt_asymm hClk h').elim
    · subst b₀
      have he := hA.symm.trans hB
      exact ((ne_of_lt hClk) (congrArg Prod.snd he)).elim
    · exact hh
  have hR : word.Pairwise (fun u v=>∀ i∈φ u.1,∀ j∈φ v.1,depth i<depth j) := by
    have hMapped : (word.map Prod.fst).Pairwise
        (fun u v=>∀ i∈φ u,∀ j∈φ v,depth i<depth j) := by
      rw [hPr]
      exact List.pairwise_filterMap.mp hRank
    exact List.pairwise_map.mp hMapped
  have hZ := List.pairwise_iff_getElem.mp hR b₀ a₀ hb₀ ha₀ hb₁
  rw [hB,hA] at hZ
  exact hZ j (by simp [hφb]) i (by simp [hφa])

variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_paid_named_clock_order_reverses_named_ordinal
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (k : ℕ) (c : Call Root g os B) (p : Fin (L+1))
    (hc : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c) (t : ℝ)
    (X Y : EffectiveScopedBase g os B ban→ℝ) (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k (X∘realRoutedEffectiveKey ban) (Y∘realRoutedEffectiveKey ban)
        t (realRoutedEffectiveCatalogue ban (.inl c)) path)
    (a b : Address Root g os B) (i j : Fin L)
    (ha : Sum.inl a∈path) (hb : Sum.inl b∈path)
    (hA : a.2=τ i) (hB : b.2=τ j)
    (hAp : (.inl (τ i) : EffectiveScopedBase g os B ban)≠target)
    (hBp : (.inl (τ j) : EffectiveScopedBase g os B ban)≠target)
    (hClk : X (.inl (τ i))<X (.inl (τ j))) :
    routedNamedRank dir j<routedNamedRank dir i := by
  classical
  let φ : RealRoutedEffectiveAddress Root g os ban B→Option (Fin L) := fun a=>match a with
    | .inl a => if h : ∃ j,a.2=τ j then some h.choose else none
    | .inr _ => none
  have hφ (q : Address Root g os B) (z : Fin L) (he : q.2=τ z) : φ (.inl q)=some z := by
    have hM : ∃ i,q.2=τ i := ⟨z,he⟩
    have hE : hM.choose=z := named_cone_offers_distinct v vs hv τ hτ (hM.choose_spec.symm.trans he)
    simp [φ,hM,hE]
  have hR := (named_ordinals_actually_rise_along_direction hinit ban v vs hv dir τ hτ hBan
    k c p hc hSup _ _ t target path h).2
  have hNZ (o : Address Root g os B) (z : Fin L) (he : o.2=τ z)
      (hn : (.inl (τ z) : EffectiveScopedBase g os B ban)≠target) :
      realRoutedEffectiveKey ban (.inl o)≠target := by simpa [realRoutedEffectiveKey,he] using hn
  exact paid_route_rank_reverses_mark_clock h φ (routedNamedRank dir) hR ha hb
    (hNZ a i hA hAp) (hNZ b j hB hBp) (hφ a i hA) (hφ b j hB)
    (by simpa [realRoutedEffectiveKey,hA,hB] using hClk)

theorem actual_paid_private_clock_order_reverses_literal_address_depth
    (hw : ∀ T∈os.toFinset,Eligible g T) (ban : Finset Offer)
    (k : ℕ) (hK : k≤B) (c : Call Root g os B) (hSup : supportedFocus c) (t : ℝ)
    (X Y : EffectiveScopedBase g os B ban→ℝ)
    (e : HostEdge g) (y : Address Unit g (trimOffers os ban) B)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) (.inr (e,y)) k
      (X∘realRoutedEffectiveKey ban) (Y∘realRoutedEffectiveKey ban) t
      (realRoutedEffectiveCatalogue ban (.inl c)) path)
    (a b : Address Unit g (trimOffers os ban) B)
    (ha : Sum.inr (e,a)∈path) (hb : Sum.inr (e,b)∈path)
    (hA : a≠y) (hB : b≠y) (hClk : X (.inr (e,a))<X (.inr (e,b))) :
    (callStem b.1).length<(callStem a.1).length := by
  let φ : RealRoutedEffectiveAddress Root g os ban B→Option (PrivateMember g (trimOffers os ban) B) :=
    fun a=>match a with | .inl _=>none | .inr z=>some z
  have hR := private_stem_chain_lengths_pairwise e [] _ (named_start_private_suffix_has_full_stem_chain
    hw ban k hK c hSup t _ _ e y path h)
  have hN (u : Address Unit g (trimOffers os ban) B) (hn : u≠y) :
      realRoutedEffectiveKey ban (.inr (e,u) : RealRoutedEffectiveAddress Root g os ban B)≠.inr (e,y) :=
    fun hv=>hn (congrArg Prod.snd (Sum.inr.inj hv))
  exact paid_route_rank_reverses_mark_clock h φ (fun z=>(callStem z.2.1).length) hR ha hb
    (hN a hA) (hN b hB) rfl rfl hClk

end
end JSP960.TrueFourCycle

