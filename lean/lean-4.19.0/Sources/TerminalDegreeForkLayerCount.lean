module

public import TerminalDegreeForkWordPrefix
public import TerminalDegreeFrozenForkPins
public import TerminalDegreeLateForkWordCount
@[expose] public section

/-! Count a complete class of fork witnesses at any retained lengths.
The same early prefix indexes one deterministic boundary roster; only
the fixed late length enters the rooted-chart constant. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition LongBin SeedAndAncestors PathLayout RareCover
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

abbrev DegreeForkWords (os : List Offer) :=
  List (OfferType os)×List (OfferType os)×List (OfferType os)

def degreeForkClip (k : ℕ) (x : DegreeForkWords os) : DegreeForkWords os :=
  (x.1.take k,x.2.1.take (k-x.1.length),x.2.2.take (k-x.1.length-x.2.1.length))

def degreeForkConcat (x : DegreeForkWords os) : List (OfferType os) :=
  x.1++x.2.1++x.2.2

def degreeFixedForkPins (c : Call R g os L) (U : Finset ℕ) (v : DegreeForkWords os) : Finset ℕ :=
  degreeFocusVertices (follow c (v.1++v.2.1))∪degreeFocusVertices (follow c (v.1++v.2.2))∪U

def DegreeLateForkChart (g : Graph) (n ell : ℕ) (U : Finset ℕ) (p : List Offer) : Prop :=
  ∃ (ts : List (ℕ×ℕ×ℕ)) (z y : ℕ),
    ts.length=ell ∧ p.map faceVerts=ts.map (fun q=>{q.1,q.2.1,q.2.2}) ∧
    degreeDagTriples U ts ∧ (∀ v∈ts.map Prod.fst,v<n) ∧
    (∀ v∈ts,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset) ∧
    z∈U.toList++ts.map Prod.fst ∧ y∈U.toList++ts.map Prod.fst ∧
    z≠y ∧ edge z y∈g.toFinset ∧
    (∀ v∈ts,¬(z∈({v.1,v.2.1,v.2.2}:Finset ℕ)∧y∈({v.1,v.2.1,v.2.2}:Finset ℕ))) ∧
    (∀ v∈ts.map Prod.fst,∃ t,(t=z∨t=y)∧ReflTransGen (degreeTripleParent ts) t v)

theorem degree_fork_concat_inj_at_lengths (a b : ℕ) (x y : DegreeForkWords os)
    (hx : x.1.length=a ∧ x.2.1.length=b) (hy : y.1.length=a ∧ y.2.1.length=b)
    (he : degreeForkConcat x=degreeForkConcat y) : x=y := by
  obtain ⟨p,q,s⟩:=x
  obtain ⟨p',q',s'⟩:=y
  simp only [degreeForkConcat] at he
  have h1 := congrArg (List.take a) he
  rw [List.take_append_eq_append_take,List.take_append_eq_append_take,
    List.take_append_eq_append_take,List.take_append_eq_append_take,
    List.length_append,List.length_append,hx.1,hx.2,hy.1,hy.2] at h1
  have h0 : a-(a+b)=0 := by omega
  simp only [Nat.sub_self,h0,List.take_zero,List.append_nil] at h1
  rw [List.take_of_length_le (show p.length≤a from hx.1.le),
    List.take_of_length_le (show p'.length≤a from hy.1.le)] at h1
  subst p'
  simp only [List.append_assoc,List.append_cancel_left_eq] at he
  have h2 := congrArg (List.take b) he
  rw [List.take_append_eq_append_take,List.take_append_eq_append_take,hx.2,hy.2,Nat.sub_self,
    List.take_zero,List.take_zero,List.append_nil,List.append_nil,
    List.take_of_length_le (show q.length≤b from hx.2.le),
    List.take_of_length_le (show q'.length≤b from hy.2.le)] at h2
  subst q'
  have h3 : s=s' := List.append_cancel_left he
  subst s'
  rfl

theorem degree_take_min_length {X : Type*} (p : List X) (k : ℕ) :
    p.take (min k p.length)=p.take k := by
  rw [←List.take_take,List.take_length]

theorem degree_late_fork_layer_count
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (c : Call R g os L) (hc : Regular (physicalCall c))
    (M : ℕ) (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (K n a b e ell : ℕ) {σ D : ℝ}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hn : 0<(n:ℝ)) (hp : 0<t4CutP n)
    (hp1 : t4CutP n≤1) (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^ell*t4CutP n≤1)
    (hL : ell≤a+b+e) (hK : 10+ell≤K) (w : Fin n)
    (U : Finset ℕ) (hU : U.card≤2) (hU' : ∀ v∈U,v<n)
    (hg : ∀ q∈g.toFinset,q.1<n ∧ q.2<n)
    (W : Finset (DegreeForkWords os))
    (hW : ∀ v∈W,v.1∈routes c a ∧ v.2.1∈routes (follow c v.1) b ∧ v.2.2∈routes (follow c v.1) e)
    (hChart : ∀ v∈W,
      DegreeLateForkChart g n ell (degreeFixedForkPins c U (degreeForkClip (a+b+e-ell) v))
        (((degreeForkConcat v).drop (a+b+e-ell)).map Subtype.val)) :
    (W.card:ℝ)≤(2*(M:ℝ))^(a+b+e-ell)*(10+ell:ℝ)^(3*ell+2)*(n:ℝ)^σ := by
  classical
  let k := a+b+e-ell
  let C := degreeForkPrefixes c (min k a) (min (k-a) b) (min (k-a-b) e)
  let clip := degreeForkClip (os:=os) k
  let S (v : DegreeForkWords os) := W.filter (fun x=>clip x=v)
  let f (v : DegreeForkWords os) := ((degreeForkConcat v).drop k).map Subtype.val
  have hLen (v : DegreeForkWords os) (hv : v∈W) : v.1.length=a ∧ v.2.1.length=b ∧ v.2.2.length=e :=
    ⟨route_length _ _ _ (hW _ hv).1,route_length _ _ _ (hW _ hv).2.1,route_length _ _ _ (hW _ hv).2.2⟩
  have hClip (v : DegreeForkWords os) (hv : v∈W) :
      clip v∈C ∧ (degreeForkConcat v).take k=degreeForkConcat (clip v) := by
    obtain ⟨ha,hb,he⟩:=hLen v hv
    obtain ⟨h1,_,_,h2,_⟩:=degree_fork_clipped_prefix c v.1 v.2.1 v.2.2
      (ha.symm ▸ (hW _ hv).1) (hb.symm ▸ (hW _ hv).2.1) (he.symm ▸ (hW _ hv).2.2) k
    simp only [degree_take_min_length] at h1 h2
    refine ⟨?_,?_⟩
    · simpa only [clip,C,degreeForkClip,ha,hb,he,degree_take_min_length] using h1
    · simpa only [clip,degreeForkClip,degreeForkConcat,degree_take_min_length] using h2
  have hSplit : W⊆C.biUnion S := by
    intro v hv
    exact mem_biUnion.mpr ⟨clip v,(hClip v hv).1,mem_filter.mpr ⟨hv,rfl⟩⟩
  have hCount (v : DegreeForkWords os) (hv : v∈C) :
      ((S v).card:ℝ)≤(10+ell:ℝ)^(3*ell+2)*(n:ℝ)^σ := by
    let B := degreeFixedForkPins c U v
    have hB : ∀ x∈B,x<n := by
      intro x hx
      rcases mem_union.mp hx with hh|hh
      · exact (mem_union.mp hh).elim
          (fun h=>degree_focus_vertices_live_bounded _ n hg x h)
          (fun h=>degree_focus_vertices_live_bounded _ n hg x h)
      · exact hU' x hh
    have hSize : B.card≤10 := by
      obtain ⟨hv0,hv1,hv2⟩:=(degree_mem_fork_prefixes ..).mp hv
      have hh (T : Offer) (hT : T∈os) := hw T (List.mem_toFinset.mpr hT)
      have h₀ := degree_regular_on_route hh c hc _ _ hv0
      have h₁ := degree_regular_on_route hh (follow c v.1) h₀ _ _ hv1
      have h₂ := degree_regular_on_route hh (follow c v.1) h₀ _ _ hv2
      rw [←degree_follow_respects_append] at h₁ h₂
      have hd₁ := degree_focus_vertices_at_most_four _ h₁
      have hd₂ := degree_focus_vertices_at_most_four _ h₂
      let V₁ := degreeFocusVertices (follow c (v.1++v.2.1))
      let V₂ := degreeFocusVertices (follow c (v.1++v.2.2))
      have hu₁ := card_union_le V₁ V₂
      have hu₂ := card_union_le (V₁∪V₂) U
      change (V₁∪V₂∪U).card≤10
      change V₁.card≤4 at hd₁
      change V₂.card≤4 at hd₂
      omega
    have hInject : Set.InjOn f ↑(S v) := by
      intro x hx y hy heq
      obtain ⟨hx,hxv⟩:=mem_filter.mp (show x∈S v from hx)
      obtain ⟨hy,hyv⟩:=mem_filter.mp (show y∈S v from hy)
      have h1 := (hClip x hx).2
      have h2 := (hClip y hy).2
      rw [hxv] at h1
      rw [hyv] at h2
      have hDrop : (degreeForkConcat x).drop k=(degreeForkConcat y).drop k :=
        List.map_injective_iff.mpr Subtype.val_injective heq
      apply degree_fork_concat_inj_at_lengths a b x y ⟨(hLen _ hx).1,(hLen _ hx).2.1⟩
        ⟨(hLen _ hy).1,(hLen _ hy).2.1⟩
      rw [←List.take_append_drop k (degreeForkConcat x),←List.take_append_drop k (degreeForkConcat y),
        h1,h2,hDrop]
    have h' := degree_late_fork_word_count hCut hn hp hp1 hD hD1 hSmall B
      (by omega : B.card+ell≤K) hB w ((S v).image f) (by
        intro p hP
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hP
        obtain ⟨hx,hxv⟩:=mem_filter.mp hx
        have h' : DegreeLateForkChart g n ell (degreeFixedForkPins c U (clip x)) (f x) :=
          hChart x hx
        rw [hxv] at h'
        exact h' )
    rw [card_image_of_injOn hInject] at h'
    refine h'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast Nat.add_le_add_right hSize ell
  have hC := degree_fork_prefixes_card hw c hc M hM (min k a) (min (k-a) b) (min (k-a-b) e)
  have hA : min k a+min (k-a) b+min (k-a-b) e=k := by
    dsimp only [k] at *
    omega
  rw [hA] at hC
  calc
    _≤((C.biUnion S).card:ℝ) := by exact_mod_cast card_le_card hSplit
    _≤∑ v∈C,((S v).card:ℝ) := by
      rw [←Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _≤(C.card:ℝ)*((10+ell:ℝ)^(3*ell+2)*(n:ℝ)^σ) := by
      simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hCount)
    _≤_ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,k] using
        (show (C.card:ℝ)≤(((2*M)^k:ℕ):ℝ) by exact_mod_cast hC)

#print axioms degree_late_fork_layer_count
end
end JSP960.TerminalDegreeAdaptive
