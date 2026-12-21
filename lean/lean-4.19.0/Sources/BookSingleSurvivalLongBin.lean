module

public import BookSingleSurvivalAnnealFixed
@[expose] public section

/-! # A deep occurrence is paid for by one calibrated private path -/
namespace JSP960.BookSingleSurvival.LongBin
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open Catalog Visits Eager Replay PriorCompetition SeedAndAncestors RareCover
open PathLayout LayoutDegrees PreparedWitness PreparedCalibration
open BlockAssembly ConcreteBlocks FirstKeep ContinuousConditioning WitnessTilt FixedCodeMass
open OffPathTiming OffPathEnvelope WitnessMass AnnealedBudget
open scoped List ENNReal BigOperators

universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

theorem candidate_count (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hR : Regular (physicalCall c))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B) :
    (Catalog.catalog c).toFinset.card ≤ 2*B := by
  classical
  let F := c.focus.biUnion (hostPrivateOffers hw c)
  have hSub : (Catalog.catalog c).toFinset ⊆ F.image (fun a => (c,a)) := by
    intro o ho
    have hc := (catalog_mem.mp (List.mem_toFinset.mp ho)).1
    obtain ⟨d,a⟩ := o
    change d = c at hc
    subst d
    obtain ⟨e,he,ha⟩ := (candidate_exact_union hw c a).mp (List.mem_toFinset.mp ho)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_biUnion.mpr ⟨e,he,ha⟩,rfl⟩
  have hc : c.focus.card ≤ 2 := by
    rcases hR with ⟨_,h⟩ | ⟨p,_,_,h⟩
    · simpa [physicalCall,physicalFocus] using (show (physicalCall c).focus.card ≤ 2 by omega)
    · simpa [physicalCall,physicalFocus] using h.le
  calc
    _ ≤ F.card := (Finset.card_le_card hSub).trans Finset.card_image_le
    _ ≤ ∑ e ∈ c.focus, (hostPrivateOffers hw c e).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ c.focus, B := by
      apply Finset.sum_le_sum
      intro e he
      cases h : c.parent with
      | none => simpa [hostPrivateOffers,h] using hB e
      | some p => simpa [hostPrivateOffers,h] using Finset.card_erase_le.trans (hB e)
    _ = c.focus.card*B := by simp
    _ ≤ 2*B := Nat.mul_le_mul_right _ hc

/-- All legal actual ancestry words of a given retained length.
Reused physical triangles are *not* forbidden in this enumeration:
the long-path ledger is paid without a fresh-label assumption. -/
def routes (c : Call Root g os L) : Nat → Finset (List (OfferType os))
  | 0 => {[]}
  | d+1 => (Catalog.catalog c).toFinset.biUnion fun o =>
      (routes (nextCall o) d).image (List.cons o.2)

theorem route_length (c : Call Root g os L) (d : Nat) (p : List (OfferType os))
    (hp : p ∈ routes c d) : p.length = d := by
  induction d generalizing c p with
  | zero => simpa [routes] using hp
  | succ d ih =>
    obtain ⟨o,_,hq⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
    simp [ih (nextCall o) q hq']

theorem actual_route (get : Address Root g os L → ℝ)
    (fuel : Nat) (c : Call Root g os L) (t : ℝ)
    (p : List (OfferType os)) (h : pathConditions get fuel c t p) :
    p ∈ routes c p.length := by
  induction p generalizing fuel c t with
  | nil => exact Finset.mem_singleton_self _
  | cons a p ih =>
    cases fuel with
    | zero => exact h.elim
    | succ j =>
      exact Finset.mem_biUnion.mpr ⟨(c,a),List.mem_toFinset.mpr h.1.1,
        Finset.mem_image.mpr ⟨p,ih j (nextCall (c,a)) (get (c,a)) h.2,rfl⟩⟩

theorem route_count
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (hR : Regular (physicalCall c))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (d : Nat) : (routes c d).card ≤ (2*B)^d := by
  induction d generalizing c with
  | zero => simp [routes]
  | succ d ih =>
    calc
      _ ≤ ∑ o ∈ (Catalog.catalog c).toFinset,
        ((routes (nextCall o) d).image (List.cons o.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (Catalog.catalog c).toFinset, (2*B)^d := by
        apply Finset.sum_le_sum
        intro o ho
        exact Finset.card_image_le.trans
          (ih (nextCall o) (next_regular (fun T ht => hw T (List.mem_toFinset.mpr ht))
            hR (List.mem_toFinset.mp ho)))
      _ = (Catalog.catalog c).toFinset.card * (2*B)^d := by simp
      _ ≤ _ := by
        rw [pow_succ,mul_comm ((2*B)^d)]
        exact Nat.mul_le_mul_right _ (candidate_count hw c hR B hB)

theorem routes_slot_legal
    (c : Call Root g os L) (d : Nat) (p : List (OfferType os)) (hp : p ∈ routes c d) :
    ∀ o ∈ ancestryAddresses c p, o ∈ Catalog.catalog o.1 := by
  induction d generalizing c p with
  | zero =>
    have he : p = [] := by simpa [routes] using hp
    subst p
    simp [ancestryAddresses]
  | succ d ih =>
    obtain ⟨o,ho,hTail⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hTail
    have he := (catalog_mem.mp (List.mem_toFinset.mp ho)).1
    obtain ⟨owner,a⟩ := o
    change owner = c at he
    subst owner
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact List.mem_toFinset.mp ho
    · exact ih _ q hq p hh

def singleLayout (r : Root) (p : List (OfferType os)) (hp : p.length ≤ L+1) :
    Layout Root os L :=
  ⟨r,r,[],p,[],fun h => (h rfl).elim,fun _ _ _ h => h,hp,by simp⟩

theorem single_layout_legal
    (r : Root) (focus : Root → Finset (HostEdge g)) (d : Nat)
    (p : List (OfferType os)) (hp : p.length ≤ L+1)
    (h : p ∈ routes (rootCall (L:=L) r (focus r)) d)
    (i : Ind (singleLayout r p hp)) :
    let X := singleLayout r p hp
    X.clock focus i ∈ Catalog.catalog (X.clock focus i).1 := by
  let X := singleLayout (L:=L) r p hp
  change X.clock focus i ∈ Catalog.catalog (X.clock focus i).1
  rcases Layout.clock_on_path X focus i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]
    exact routes_slot_legal (rootCall r (focus r)) d p h _ (LayoutCharge.addressAt_mem _ _ j)
  · exact (Nat.not_lt_zero _ j.2).elim

section Measure

variable [Fintype Root] [DecidableEq Root]
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

def deepEvent (r : Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (d : ℕ) :
    Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) :=
  {x | (∀ o : Address Root g os L, flatten firstBlock x o ∈ Icc (0:ℝ) 1) ∧
    ∃ o, .enter o ∈ (canonicalVisits (rootCall r (focus r)) fuel t (flatten firstBlock x)).1 ∧
      d ≤ o.1.history.back.length+1}

/-- The actual deep-entry event, conditional on all prescribed
positives, is covered by one ideal spine for each legal length-d
word. Calibration still uses the real remaining depth of the
untruncated scanner. -/
theorem deep_event_mass
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (r : Root) (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (d : ℕ) (hd : d ≤ L+1)
    (hR : Regular (physicalCall (rootCall (L:=L) (os:=os) r (focus r))))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ (p : List (OfferType os)) (hp : p ∈ routes (rootCall (L:=L) r (focus r)) d),
      SiteCalibrated (singleLayout r p ((route_length _ _ _ hp).trans_le hd)) focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      (deepEvent r focus fuel t d) ≤
      ((2*B)^d : ℕ) * (timingBound D (localK D d) 0 d 0 /
        (ENNReal.ofReal ((3:ℝ)/4))^2) := by
  classical
  let P := routes (rootCall (L:=L) (os:=os) r (focus r)) d
  let K := blockKeep (os:=os) (L:=L) tags focus (fuel-1) cutoff
  let ν := afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) K
  let X (p : {p // p ∈ P}) : Layout Root os L :=
    singleLayout r p.1 ((route_length _ _ _ p.2).trans_le hd)
  let E (p : {p // p ∈ P}) : Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) :=
    (Shape.conditioningWitness (prepared (X p) focus fuel hCap)).event
  let F := timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2
  have hF (p : {p // p ∈ P}) : ν (E p) ≤ F := by
    have hcal := hCal p.1 p.2
    have hLegal := single_layout_legal r focus d p.1 ((route_length _ _ _ p.2).trans_le hd) p.2
    have he := positive_prepared_code_mass (X p) focus tags fuel hCap cutoff hD hLegal hcal hKeep
    have hL := route_length (rootCall (L:=L) r (focus r)) d p.1 p.2
    change ν (E p) ≤ F
    simpa [X,singleLayout,Layout.lenStem,Layout.lenLeft,Layout.lenRight,hL,F,ν,E,K] using he
  have hCover : deepEvent (L:=L) r focus fuel t d ⊆ ⋃ p, E p := by
    intro x hx
    obtain ⟨hUnit,o,hEntry,hDeep⟩ := hx
    obtain ⟨p,hLen,hCond⟩ := actual_long_path_of_deep_entry r (focus r) fuel hCap t
      (flatten firstBlock x) d o hEntry hDeep
    have hp : p ∈ P := by
      have h := actual_route _ _ _ _ _ hCond
      rw [hLen] at h
      exact h
    let p' : {p // p ∈ P} := ⟨p,hp⟩
    refine Set.mem_iUnion.mpr ⟨p',?_⟩
    change x ∈ (Shape.conditioningWitness (prepared (X p') focus fuel hCap)).event
    rw [Shape.witness_eq]
    change flatten firstBlock x ∈ Shape.needs (prepared (X p') focus fuel hCap)
    apply paths_imply_prepared_needs (X p') focus fuel hCap _ t t hCond
    · change pathConditions _ fuel (rootCall (L:=L) r (focus r)) t []
      cases fuel <;> trivial
    · exact fun _ => hUnit _
  change ν (deepEvent (L:=L) r focus fuel t d) ≤ ((2*B)^d : ℕ)*F
  calc
    _ ≤ ν (⋃ p, E p) := measure_mono hCover
    _ ≤ ∑' p, ν (E p) := measure_iUnion_le E
    _ = ∑ p : {p // p ∈ P}, ν (E p) := tsum_fintype _
    _ ≤ ∑ _ : {p // p ∈ P}, F := Finset.sum_le_sum (fun p _ => hF p)
    _ = (P.card:ℝ≥0∞)*F := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left
      (by exact_mod_cast route_count hw _ hR B hB d) F

def unitTapes : Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) :=
  {x | ∀ o : Address Root g os L, flatten firstBlock x o ∈ Icc (0:ℝ) 1}

theorem flat_unit_conull :
    let μ := Measure.pi (fun i : Owner Root os => law (g:=g) (L:=L) i)
    μ (unitTapes (Root:=Root) (g:=g) (os:=os) (L:=L))ᶜ = 0 := by
  classical
  let μ := Measure.pi (fun i : Owner Root os => law (g:=g) (L:=L) i)
  let U1 : Set (Address Root g os L → ℝ) := Set.univ.pi (fun _ => Icc (0:ℝ) 1)
  let U := unitTapes (Root:=Root) (g:=g) (os:=os) (L:=L)
  let f := flatten (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L))
  have hMf := flatten_preserves clockMeasure (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L))
  have h1 : MeasurableSet U1 := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hU : U = f ⁻¹' U1 := by
    ext x
    simp only [U,U1,f,unitTapes,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_univ_pi]
  have hM : MeasurableSet U := hU ▸ (h1.preimage hMf.measurable)
  have hInt : clockMeasure (Icc (0:ℝ) 1) = 1 := by
    have ht : clockMeasure (Ioc (0:ℝ) 1) = 1 := by
      simp [clockMeasure,Measure.restrict_apply measurableSet_Ioc,Real.volume_Ioc]
    exact le_antisymm prob_le_one (ht ▸ measure_mono Ioc_subset_Icc_self)
  change μ Uᶜ = 0
  have hu : μ U = 1 := by
    rw [hU,hMf.measure_preimage h1.nullMeasurableSet,Measure.pi_pi]
    simp [hInt]
  rw [measure_compl hM (measure_ne_top _ _),hu,measure_univ,tsub_self]

theorem unit_conull_afterAll (keep : ∀ i : Owner Root os, Set (TapeAt (g:=g) (L:=L) i)) :
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) keep
      (unitTapes (Root:=Root) (g:=g) (os:=os) (L:=L))ᶜ = 0 := by
  classical
  unfold afterAll
  rw [smul_apply]
  have h := Measure.restrict_le_self (μ := Measure.pi (fun i : Owner Root os => law (g:=g) (L:=L) i))
    (s := allKeep keep) ((unitTapes (Root:=Root) (g:=g) (os:=os) (L:=L))ᶜ)
  rw [flat_unit_conull] at h
  rw [nonpos_iff_eq_zero.mp h,smul_zero]

def deepUnrestricted (r : Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (d : ℕ) :
    Set (∀ i : Owner Root os, TapeAt (g:=g) (L:=L) i) :=
  {x | ∃ o, .enter o ∈ (canonicalVisits (rootCall r (focus r)) fuel t (flatten firstBlock x)).1 ∧
      d ≤ o.1.history.back.length+1}

theorem deep_filter_eq (r : Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (d : ℕ)
    (keep : ∀ i : Owner Root os, Set (TapeAt (g:=g) (L:=L) i)) :
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) keep
      (deepUnrestricted r focus fuel t d) =
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) keep
      (deepEvent r focus fuel t d) := by
  let ν := afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i) keep
  change ν _ = ν (unitTapes ∩ deepUnrestricted (L:=L) r focus fuel t d)
  rw [Set.inter_comm]
  exact (measure_inter_conull (unit_conull_afterAll keep)).symm

theorem deep_unrestricted_mass_real
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (r : Root) (tags : List Root) (focus : Root → Finset (HostEdge g))
    (fuel : ℕ) (hCap : fuel ≤ L+1) (t cutoff : ℝ) {D : ℝ} (hD : 0 < D)
    (d : ℕ) (hd : d ≤ L+1)
    (hR : Regular (physicalCall (rootCall (L:=L) (os:=os) r (focus r))))
    (B : ℕ) (hB : ∀ e : HostEdge g, ((physicalCatalog g os.toFinset hw).offers e).card ≤ B)
    (hCal : ∀ (p : List (OfferType os)) (hp : p ∈ routes (rootCall (L:=L) r (focus r)) d),
      SiteCalibrated (singleLayout r p ((route_length _ _ _ hp).trans_le hd)) focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    (afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff) (deepUnrestricted r focus fuel t d)).toReal ≤
        ((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d := by
  have hNZ : ENNReal.ofReal ((3:ℝ)/4)^2 ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hF (i : ℕ) : (i.factorial:ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast Nat.factorial_ne_zero i
  have hTop : timingBound D (localK D d) 0 d 0 / (ENNReal.ofReal ((3:ℝ)/4))^2 ≠ ⊤ := by
    unfold timingBound localK
    rw [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hNZ)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hF 0) (hF d)) (hF 0)))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hTop)
    (deep_event_mass hw r tags focus fuel hCap t cutoff hD d hd hR B hB hCal hKeep)
  rw [deep_filter_eq]
  refine h.trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have hh := timing_toReal hD 0 d 0
  simp only [Nat.zero_add,Nat.add_zero] at hh
  rw [hh]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    Nat.factorial_zero,Nat.cast_one,one_mul,mul_one,coeff]
  rw [show 4*(B:ℝ)*timeBudget D = (2*(B:ℝ))*(2*timeBudget D) by ring,mul_pow]
  ring_nf
  rw [pow_mul]
  norm_num
  exact Or.inl (by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num)

end Measure

end
end JSP960.BookSingleSurvival.LongBin

