module

public import BookJointSurvivalSeedRun
@[expose] public section

/-! The real completed positive and first cap-crossing permits are
identified with bounded finite code spaces uniformly in the prefix. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly
open PhysicalInvocation
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

abbrev NormalID (n r a D : ℕ) :=
  Σ j : Fin r, Σ b : Fin ((4*a+24)*(j.val+1)*D+1),
    NumericShapeCode n r b.val (j.val+1) (2*a+12)

abbrev CappedID (n r a D q : ℕ) :=
  Σ j : Fin q, Σ b : Fin (2*((2*a+15)*q)*D+1),
    CappedShapeCode n r b.val j.val (q-j.val) ((2*a+15)*q)

noncomputable def normalRead {n a D : ℕ} (F : Finset Edge)
    (c : NormalID n F.card a D) : Option PhysicalDecoded := do
  let (G,X,M) ← decodeNumericShape F (extraSupport F) c.2.2
  pure (G,M,G.decodedScaffold F X)

noncomputable def cappedRead {n a D q : ℕ} (F : Finset Edge)
    (c : CappedID n F.card a D q) : Option PhysicalDecoded :=
  decodeCappedShape F (extraSupport F) c.2.2

def normalSize {n r a D : ℕ} (c : NormalID n r a D) : ℕ :=
  r+(c.1.val+1)+2*c.2.1.val

def cappedSize {n r a D q : ℕ} (c : CappedID n r a D q) : ℕ :=
  r+q+2*(c.2.1.val+1)

noncomputable def normalPrice {n r a D : ℕ} (d eta : ℝ)
    (c : NormalID n r a D) : ℝ :=
  ((1+eta)*benchmark d 1)^(r-(2*a+12)*(c.1.val+1)) * (1+2*d)^((8*a+48)*(c.1.val+1)) *
    ((((4*a+24)*(c.1.val+1) : ℕ) : ℝ)*((1+eta)^2*timeBudget d))^c.2.1.val /
      (c.2.1.val.factorial : ℝ)

noncomputable def cappedPrice {n r a D q : ℕ} (d eta : ℝ)
    (c : CappedID n r a D q) : ℝ :=
  (1+2*d)^(4*((2*a+15)*q)) * ((↑(2*((2*a+15)*q)) : ℝ)*((1+eta)^2*timeBudget d))^c.2.1.val /
      (c.2.1.val.factorial : ℝ)

theorem timeBudget_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ timeBudget d := by
  unfold timeBudget
  exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)

theorem normalPrice_nonneg {n r a D : ℕ} {d eta : ℝ} (hd : 0 < d) (he : 0 ≤ eta)
    (c : NormalID n r a D) : 0 ≤ normalPrice d eta c := by
  have hb := (benchmark_pos hd.le (by norm_num : (0:ℝ) ≤ 1)).le
  have ht := timeBudget_nonneg hd
  unfold normalPrice
  positivity

theorem cappedPrice_nonneg {n r a D q : ℕ} {d eta : ℝ} (hd : 0 < d) (_he : 0 ≤ eta)
    (c : CappedID n r a D q) : 0 ≤ cappedPrice d eta c := by
  have ht := timeBudget_nonneg hd
  unfold cappedPrice
  positivity

theorem labels_in_range {m n : ℕ} (V : BirthLog m)
    (hBound : ∀ e ∈ V.host, e.2 < n) (i : Fin m) : V.label i < n := by
  have hh := (Finset.mem_filter.mp (V.ordinaryWithin (V.bornEdge_ordinary i false))).1
  have hn := hBound _ hh
  change (edge (V.label i) (V.parent i false)).2 < n at hn
  obtain h | h := le_total (V.label i) (V.parent i false)
  · rw [edge_of_le h] at hn
    exact lt_of_le_of_lt h hn
  · rwa [edge_comm,edge_of_le h] at hn

private def castNormal {n r b c j j' : ℕ}
    (h : j=j') (z : NumericShapeCode n r b j c) : NumericShapeCode n r b j' c := h ▸ z

private theorem decodeNormal_index_cast {n r b c j j' : ℕ}
    (F : Finset Edge) (h : j=j') (z : NumericShapeCode n r b j c) :
    decodeNumericShape F (extraSupport F) (castNormal h z) =
      decodeNumericShape F (extraSupport F) z := by subst j'; rfl

private def castCap {n r b j k k' C : ℕ}
    (h : k=k') (z : CappedShapeCode n r b j k C) : CappedShapeCode n r b j k' C := h ▸ z

private theorem decodeCap_index_cast {n r b j k k' C : ℕ}
    (F : Finset Edge) (h : k=k') (z : CappedShapeCode n r b j k C) :
    decodeCappedShape F (extraSupport F) (castCap h z) =
      decodeCappedShape F (extraSupport F) z := by subst k'; rfl

private theorem packageNormal {n a D b j B : ℕ} {g : Graph} {os : List Offer}
    (F : Finset Edge) (x : OfferType os → ℝ) (d eta : ℝ)
    (hj₀ : 0 < j) (hj₁ : j ≤ F.card) (hb : b ≤ (4*a+24)*j*D)
    (G : LabelledPlane PhysicalShapeNode) (X M : Finset Edge)
    (code : NumericShapeCode n F.card b j (2*a+12))
    (hCode : decodeNumericShape F (extraSupport F) code = some (G,X,M))
    (hK : (G.decodedScaffold F X).card = F.card+j+2*b)
    (hI : G.decodedScaffold F X ⊆ g.toFinset)
    (hT : x ∈ physicalDecodedEvent g os F D B G M)
    (hMass : (offerClock os (physicalDecodedEvent g os F D B G M)).toReal ≤
      ((1+eta)*benchmark d 1)^(F.card-(2*a+12)*j) * (1+2*d)^((8*a+48)*j) *
        ((((4*a+24)*j : ℕ) : ℝ)*((1+eta)^2*timeBudget d))^b/(b.factorial : ℝ)) :
    ∃ (c : NormalID n F.card a D) (G : LabelledPlane PhysicalShapeNode) (M E : Finset Edge),
      normalRead F c = some (G,M,E) ∧ E.card = normalSize c ∧ E ⊆ g.toFinset ∧
      x ∈ physicalDecodedEvent g os F D B G M ∧
      (offerClock os (physicalDecodedEvent g os F D B G M)).toReal ≤ normalPrice d eta c := by
  let j' : Fin F.card := ⟨j-1,by omega⟩
  have hj : j'.val+1 = j := by dsimp [j']; omega
  let b' : Fin ((4*a+24)*(j'.val+1)*D+1) := ⟨b,by rw [hj]; exact Nat.lt_succ_of_le hb⟩
  let k := castNormal hj.symm code
  let c : NormalID n F.card a D := ⟨j',b',k⟩
  refine ⟨c,G,M,G.decodedScaffold F X,?_ ,?_ ,hI,hT,?_⟩
  · change (decodeNumericShape F (extraSupport F) k >>= _) = _
    rw [decodeNormal_index_cast F hj.symm code,hCode]
    rfl
  · simpa only [normalSize,c,hj] using hK
  · simpa only [normalPrice,c,hj] using hMass

private theorem packageCap {n a D b j k q B : ℕ} {g : Graph} {os : List Offer}
    (F : Finset Edge) (x : OfferType os → ℝ) (d eta : ℝ)
    (hJ : j < q) (hJK : j+k = q) (hB : b ≤ 2*((2*a+15)*q)*D)
    (G : LabelledPlane PhysicalShapeNode) (M E : Finset Edge)
    (code : CappedShapeCode n F.card b j k ((2*a+15)*q))
    (hC : decodeCappedShape F (extraSupport F) code = some (G,M,E))
    (hE : E.card = F.card+q+2*(b+1)) (hI : E ⊆ g.toFinset)
    (hT : x ∈ physicalDecodedEvent g os ∅ D B G M)
    (hMass : (offerClock os (physicalDecodedEvent g os ∅ D B G M)).toReal ≤
      (1+2*d)^(4*((2*a+15)*q))*((↑(2*((2*a+15)*q)) : ℝ)*((1+eta)^2*timeBudget d))^b/(b.factorial : ℝ)) :
    ∃ (c : CappedID n F.card a D q) (G : LabelledPlane PhysicalShapeNode) (M E : Finset Edge),
      cappedRead F c = some (G,M,E) ∧ E.card = cappedSize c ∧ E ⊆ g.toFinset ∧
      x ∈ physicalDecodedEvent g os ∅ D B G M ∧
      (offerClock os (physicalDecodedEvent g os ∅ D B G M)).toReal ≤ cappedPrice d eta c := by
  let j' : Fin q := ⟨j,hJ⟩
  let b' : Fin (2*((2*a+15)*q)*D+1) := ⟨b,Nat.lt_succ_of_le hB⟩
  have hk : k = q-j'.val := by dsimp [j']; omega
  let k' := castCap hk code
  let c : CappedID n F.card a D q := ⟨j',b',k'⟩
  refine ⟨c,G,M,E,?_ ,hE,hI,hT,hMass⟩
  change decodeCappedShape F (extraSupport F) k' = _
  exact (decodeCap_index_cast F hk code).trans hC

section Physical
variable {g : Graph} {os : List Offer} {B n : ℕ}
variable (F : Finset Edge) (hF : F ⊆ g.toFinset)
variable (hinit : ∀ T ∈ os, Eligible g T) (hEnabled : ∀ T ∈ os, enabled F T = true)
variable (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hBound : ∀ e ∈ g.toFinset, e.2 < n)
variable (a : ℕ) (hSparse : ∀ U, (within U F).card ≤ a*U.card)
variable (D : ℕ) (hDepth : D ≤ B+1)
variable (x : OfferType os → ℝ) (hx : Function.Injective x)
variable (hNo : ¬rawOfferWalkWithin os.toFinset (physicalTapeExtend os x) D)
variable {d eta : ℝ} (hd : 0 < d) (he : 0 ≤ eta)
include hEnabled hCanon hBound hSparse hDepth hx hNo hd he

set_option maxHeartbeats 500000 in
theorem normalActual_cover
    (hPass : (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).2 = true)
    (hPos : 0 < (seedExtra hinit hF (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).1).card)
    (hUp : (seedExtra hinit hF (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).1).card ≤ F.card)
    (hLocal : BannedPrivateUpper g os B D d eta (2+(4*a+24)*F.card)) :
    ∃ (c : NormalID n F.card a D) (G : LabelledPlane PhysicalShapeNode) (M E : Finset Edge),
      normalRead F c = some (G,M,E) ∧ E.card = normalSize c ∧ E ⊆ g.toFinset ∧
      x ∈ physicalDecodedEvent g os F D B G M ∧
      (offerClock os (physicalDecodedEvent g os F D B G M)).toReal ≤ normalPrice d eta c := by
  classical
  let cs := seedCalls os B hF
  have hRoot := seed_calls_focus (os := os) (B := B) hF
  let P := actualPresentation (SeedTag F) g os B hinit
  let xs := (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).1
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  let H : Chronology P (extraSupport F) xs :=
    timedBook_safe P _ D 1 cs _ (seed_calls_cover hF)
  let V := H.birthLog P hHost hCanon (seed_within hF)
  have hJ : seedExtra hinit hF xs = V.extra :=
    H.extraSnapshot_eq P hHost hCanon (seed_within hF)
  rw [show (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).1 = xs from rfl,hJ] at hPos hUp
  have hx' : Function.Injective (fun t : OfferType os => physicalTapeExtend os x t.val) := by
    simpa only [physicalTapeExtend_apply] using hx
  have hLabels (i) := labels_in_range V hBound i
  obtain ⟨code,G,hCode,hK,hE,hT,hB,hMass⟩ :=
    canonical_completed_priced_certificate hinit (physicalTapeExtend os x) hx' D
      cs F (extraSupport F) hCanon (seed_within hF) hEnabled (seed_calls_cover hF)
      (seed_calls_focus_subset hF) (fun c hc => (hRoot c hc).2.1) (seed_calls_complete hF)
      (seed_calls_nodup hF) (seed_calls_depth hF D hDepth) hNo hPass os.toFinset
      (fun _ => List.mem_toFinset.mpr) a hSparse (extraSupport_card_le F) hd he hLocal hLabels hPos hUp
  exact packageNormal F x d eta hPos hUp hB G _ _ code hCode hK hE hT hMass

set_option maxHeartbeats 500000 in
theorem cappedActual_cover (hPos : 0 < F.card) (q : ℕ) (hq : 0 < q)
    (hStart : (seedExtra (B := B) hinit hF []).card < q)
    (hFull : q ≤ (seedExtra hinit hF (seedTrace (os := os) (B := B) hF (physicalTapeExtend os x) D).1).card)
    (hLocal : BannedPrivateUpper g os B D d eta (2+2*((2*a+15)*q))) :
    ∃ (c : CappedID n F.card a D q) (G : LabelledPlane PhysicalShapeNode) (M E : Finset Edge),
      cappedRead F c = some (G,M,E) ∧ E.card = cappedSize c ∧ E ⊆ g.toFinset ∧
      x ∈ physicalDecodedEvent g os ∅ D B G M ∧
      (offerClock os (physicalDecodedEvent g os ∅ D B G M)).toReal ≤ cappedPrice d eta c := by
  classical
  let cs := seedCalls os B hF
  have hRoot := seed_calls_focus (os := os) (B := B) hF
  have hx' : Function.Injective (fun t : OfferType os => physicalTapeExtend os x t.val) := by
    simpa only [physicalTapeExtend_apply] using hx
  obtain ⟨b,j,k,code,G,M,E,hJ,hJK,_,hC,hE,hI,hT,hB,hMass⟩ :=
    canonical_capped_priced_certificate hinit (physicalTapeExtend os x) hx' D cs F (extraSupport F)
      hCanon hBound (seed_within hF) hPos hEnabled (seed_calls_cover hF)
      (seed_calls_focus_subset hF) (fun c hc => (hRoot c hc).2.1) (seed_calls_nodup hF)
      (seed_calls_depth hF D hDepth) hNo os.toFinset (fun _ => List.mem_toFinset.mpr)
      a hSparse (extraSupport_card_le F) q hq hd he hLocal hStart hFull
  exact packageCap F x d eta hJ hJK hB G M E code hC hE hI hT hMass

end Physical
end JSP960.BookJointSurvival.Timeline

