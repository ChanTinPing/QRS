module

public import TrueFourCycleNativeTerminalLowPairMass
public import TrueFourCycleOriginalForwardIntegral
@[expose] public section

/-! Physical terminal discrepancies lift to actual old-host edges.
On the full raw pair law, only good ordered terminal pairs pay their
low/high witness event masses. Diagonal and coherent pairs cost the
deterministic squared incidence bound. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeHostTerminalFaces {d : ℕ} {os : List Offer} (g : Graph)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) : Finset (HostEdge g) :=
  Finset.univ.filter (nativeTerminalDiscrepant label i r)

theorem native_repivot_le_terminal_faces
    {g : Graph} {d : ℕ} {os : List Offer} (hCanon : Canonical g)
    (n : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) :
    c4PhaseRepivot n d g (fun j => (label j).val) i (nativeForwardClock label r) ≤
      (nativeHostTerminalFaces g label i r).card := by
  classical
  let lab := fun j => (label j).val
  let x := nativeForwardClock label r
  let A := (scan g (c4PhaseOrder lab (hybrid x d))).1
  let B := (scan g (c4PhaseOrder lab (hybrid (pointSwap i x) d))).1
  let F := c4PhaseHost n A
  let G := c4PhaseHost n B
  let M := (F\G)∪(G\F)
  let R := nativeHostTerminalFaces g label i r
  let val : HostEdge g ↪ Edge := ⟨Subtype.val,Subtype.val_injective⟩
  have hA : Canonical A := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  have hB : Canonical B := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  have hSub : Set.MapsTo (rawPhysicalFinEdge n) ↑M ↑(R.map val) := by
    intro q hQ
    change q ∈ M at hQ
    have hQ' : (rawPhysicalFinEdge n q∈A ∧ rawPhysicalFinEdge n q∉B) ∨
        (rawPhysicalFinEdge n q∈B ∧ rawPhysicalFinEdge n q∉A) := by
      simpa only [M,F,G,Finset.mem_union,Finset.mem_sdiff,
        mem_c4_phase_host_physical_iff n A hA,mem_c4_phase_host_physical_iff n B hB,List.mem_toFinset] using hQ
    let e : HostEdge g := ⟨rawPhysicalFinEdge n q,List.mem_toFinset.mpr
      (hQ'.elim (fun h => mem_of_mem_scan _ _ h.1) (fun h => mem_of_mem_scan _ _ h.1))⟩
    exact Finset.mem_map.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ'⟩,rfl⟩
  have hC := Finset.card_le_card_of_injOn (rawPhysicalFinEdge n) hSub
    (rawPhysicalFinEdge_injective n).injOn
  have hDis : Disjoint (F\G) (G\F) := by
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  rw [Finset.card_map,show M.card=(F\G).card+(G\F).card from Finset.card_union_of_disjoint hDis] at hC
  change (((F\G).card+(G\F).card:ℕ):ℝ) ≤ (R.card:ℝ)
  exact_mod_cast hC

theorem native_terminal_good_pairs_bound
    {g : Graph} (os : List Offer) (R : Finset (HostEdge g)) (row : ℕ)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) :
    (R.card:ℝ)^2 ≤
      2*((((R×ˢR).filter (fun q => q.2.val∉forwardBadPartner os.toFinset q.1.val)).card:ℕ):ℝ)+
        ((1+2*row:ℕ):ℝ)^2 := by
  classical
  let v : HostEdge g ↪ Edge := ⟨Subtype.val,Subtype.val_injective⟩
  let p : HostEdge g×HostEdge g ↪ Edge×Edge :=
    ⟨fun a => (v a.1,v a.2),fun a b h =>
      Prod.ext (v.injective (congrArg Prod.fst h)) (v.injective (congrArg Prod.snd h))⟩
  have hMap : (R.map v)×ˢ(R.map v) = (R×ˢR).map p := by
    ext q
    constructor
    · intro h
      obtain ⟨hA,hB⟩ := Finset.mem_product.mp h
      obtain ⟨a,ha,ha'⟩ := Finset.mem_map.mp hA
      obtain ⟨b,hb,hb'⟩ := Finset.mem_map.mp hB
      exact Finset.mem_map.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,Prod.ext ha' hb'⟩
    · intro h
      obtain ⟨⟨a,b⟩,hAB,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hAB
      exact Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨a,ha,rfl⟩,Finset.mem_map.mpr ⟨b,hb,rfl⟩⟩
  have h := forward_good_pairs_control_square os.toFinset row hRows (R.map v)
  rw [Finset.card_map,hMap,Finset.filter_map,Finset.card_map] at h
  exact h

theorem integrate_square_via_two_pair_covers
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (ν : Measure X) [IsProbabilityMeasure ν] (bad : Set X)
    (R : X→Finset I) (ok : I×I→Prop) (L H : I×I→Set X)
    (f : X→ℝ) (hf : Measurable f) (K M : ℝ)
    (hGlobal : ∀ x,|f x|≤M)
    (hLocal : ∀ x∉bad,(f x)^2≤K^2+2*(((R x×ˢ R x).filter ok).card:ℝ))
    (hCover : ∀ x∉bad,∀ p∈(R x×ˢ R x).filter ok,x∈L p ∨ x∈H p) :
    (∫ x,(f x)^2 ∂ν) ≤
      K^2+2*((∑ p,(ν (L p)).toReal)+(∑ p,(ν (H p)).toReal))+M^2*(ν bad).toReal := by
  classical
  let C (E : I×I→Set X) (p : I×I) := (toMeasurable ν (E p)).indicator (fun _ => (1:ℝ))
  let Z := (toMeasurable ν bad).indicator (fun _ => M^2)
  have hZ : ∀ x,0≤Z x := Set.indicator_nonneg (fun _ _ => sq_nonneg M)
  have hNN (E : I×I→Set X) (p : I×I) : ∀ x,0≤C E p x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one)
  have hPoint (x : X) : (f x)^2≤K^2+2*((∑ p,C L p x)+(∑ p,C H p x))+Z x := by
    by_cases hx : x∈bad
    · rw [show Z x=M^2 from Set.indicator_of_mem (subset_toMeasurable ν _ hx) _]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hGlobal x) 2
      rw [sq_abs] at h
      have hL : 0≤∑ p,C L p x := Finset.sum_nonneg (fun p _ => hNN L p x)
      have hH : 0≤∑ p,C H p x := Finset.sum_nonneg (fun p _ => hNN H p x)
      linarith [sq_nonneg K]
    · let P := (R x×ˢ R x).filter ok
      have hOne (p : I×I) (hp : p∈P) : 1≤C L p x+C H p x := by
        rcases hCover x hx p hp with h|h
        · rw [show C L p x=1 from Set.indicator_of_mem (subset_toMeasurable ν _ h) _]
          linarith [hNN H p x]
        · rw [show C H p x=1 from Set.indicator_of_mem (subset_toMeasurable ν _ h) _]
          linarith [hNN L p x]
      have hCard : (P.card:ℝ)≤(∑ p,C L p x)+(∑ p,C H p x) := by
        rw [←Finset.sum_add_distrib]
        calc
          _ = ∑ p∈P,(1:ℝ) := by simp
          _ ≤ ∑ p∈P,(C L p x+C H p x) := Finset.sum_le_sum (fun p hp => hOne p hp)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ =>
            add_nonneg (hNN L p x) (hNN H p x))
      linarith [hLocal x hx,hZ x]
  have hfI := integrate_bounded_real ν (hf.pow_const 2) (M^2)
    (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGlobal x) 2)
  have hCI (E : I×I→Set X) (p : I×I) : Integrable (C E p) ν :=
    (integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable _ _)
  have hZI : Integrable Z ν := (integrable_const (M^2)).indicator (measurableSet_toMeasurable _ _)
  have hZ' : (∫ x,Z x ∂ν)=M^2*(ν bad).toReal := by
    dsimp only [Z]
    rw [integral_indicator (measurableSet_toMeasurable _ _)]
    simp [measure_toMeasurable,Measure.real,mul_comm]
  have hC' (E : I×I→Set X) (p : I×I) : (∫ x,C E p x ∂ν)=(ν (E p)).toReal := by
    dsimp only [C]
    rw [integral_indicator (measurableSet_toMeasurable _ _)]
    simp [measure_toMeasurable,Measure.real]
  have hSI (E : I×I→Set X) : Integrable (fun x => ∑ p,C E p x) ν :=
    integrable_finset_sum _ (fun p _ => hCI E p)
  have hS' (E : I×I→Set X) : (∫ x,∑ p,C E p x ∂ν)=∑ p,(ν (E p)).toReal := by
    rw [integral_finset_sum _ (fun p _ => hCI E p)]
    exact Finset.sum_congr rfl (fun p _ => hC' E p)
  have h2I : Integrable (fun x => 2*((∑ p,C L p x)+(∑ p,C H p x))) ν :=
    ((hSI L).add (hSI H)).const_mul _
  refine (integral_mono hfI (((integrable_const (K^2)).add h2I).add hZI) hPoint).trans_eq ?_
  change (∫ x,K^2+2*((∑ p,C L p x)+(∑ p,C H p x))+Z x ∂ν)=_
  calc
    _ = (∫ _ : X,K^2 ∂ν)+(∫ x,2*((∑ p,C L p x)+(∑ p,C H p x)) ∂ν)+(∫ x,Z x ∂ν) := by
      have hA := integral_add ((integrable_const (K^2)).add h2I) hZI
      have hB := integral_add (integrable_const (K^2)) h2I
      exact hA.trans (congrArg (fun t => t+(∫ x,Z x ∂ν)) hB)
    _ = _ := by
      rw [integral_const,integral_const_mul,integral_add (hSI L) (hSI H),hS',hS',hZ']
      simp

theorem native_terminal_repivot_integral
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hCanon : Canonical g) (n : ℕ)
    (label : Fin d ≃ OfferType os) (i : Fin d) (B k ξ row : ℕ)
    (hRows : ∀ e,(incidence os.toFinset e).card≤row) :
    let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure clockMeasure
    (((∫ x,(c4PhaseRepivot n d g (fun j => (label j).val) i x)^2 ∂μ) : ℝ)) ≤
      ((1+2*row:ℕ):ℝ)^2 + 2*((∑ p,(ν (nativeTerminalLowPairEvent hinit label i B k ξ p)).toReal)+
        (∑ p,(ν (nativeTerminalHighPairEvent hinit label i B k ξ p)).toReal))+
          (g.toFinset.card:ℝ)^2 * (ν {r | ¬nativeTerminalClockGate k r}).toReal := by
  classical
  intro ν μ
  let lab := fun j => (label j).val
  let R := nativeHostTerminalFaces g label i
  let f := c4PhaseRepivot n d g lab i ∘ nativeForwardClock label
  let L := nativeTerminalLowPairEvent hinit label i B k ξ
  let H := nativeTerminalHighPairEvent hinit label i B k ξ
  let ok (p : HostEdge g×HostEdge g) := p.2.val∉forwardBadPartner os.toFinset p.1.val
  have hPost : MeasurePreserving (nativeForwardClock label) ν μ :=
    clock_marginal_embedding clockMeasure
      ⟨fun uv => (label uv.1,uv.2),fun u v h =>
        Prod.ext (label.injective (congrArg (fun z : OfferType os×Bool => z.1) h))
          (congrArg (fun z : OfferType os×Bool => z.2) h)⟩
  have hMeas := c4_phase_repivot_measurable n d g lab i
  have hInt := integral_map (μ:=ν) hPost.measurable.aemeasurable (hMeas.pow_const 2).aestronglyMeasurable
  rw [hPost.map_eq] at hInt
  rw [hInt]
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  apply integrate_square_via_two_pair_covers ν {r | ¬nativeTerminalClockGate k r} R ok L H f
    (hMeas.comp hPost.measurable)
  · intro r
    have hF : 0≤f r := Nat.cast_nonneg _
    rw [abs_of_nonneg hF]
    apply (native_repivot_le_terminal_faces hCanon n label i r).trans
    have hC := (R r).card_le_univ
    change (R r).card ≤ Fintype.card {e // e∈g.toFinset} at hC
    rw [Fintype.card_coe] at hC
    exact_mod_cast hC
  · intro r _
    have hF : 0≤f r := Nat.cast_nonneg _
    have h := (pow_le_pow_left₀ hF (native_repivot_le_terminal_faces hCanon n label i r) 2).trans
      (native_terminal_good_pairs_bound os (R r) row hRows)
    apply h.trans_eq
    rw [add_comm]
    apply congrArg (fun u : ℕ => ((1+2*row:ℕ):ℝ)^2+2*(u:ℝ))
    apply congrArg Finset.card
    ext q
    simp only [Finset.mem_filter,ok]
  · intro r hr p hp
    have hG : nativeTerminalClockGate k r := by simpa only [Set.mem_setOf_eq,not_not] using hr
    obtain ⟨hm,hOk⟩ : p∈R r×ˢR r ∧ ok p := by simpa only [Finset.mem_filter] using hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hm
    have hA := (Finset.mem_filter.mp h₁).2
    have hB := (Finset.mem_filter.mp h₂).2
    by_cases h : ξ+2≤nativeTerminalFourExtra hinit label i B k p.1 p.2 r
    · exact Or.inr ⟨hG,hOk,hA,hB,h⟩
    · exact Or.inl ⟨hG,hOk,hA,hB,by omega⟩

end
end JSP960.TrueFourCycle

