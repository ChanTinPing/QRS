module

public import CriticalQueryTrueTimestamp
public import CriticalQueryCertificateBudget
@[expose] public section

/-!
# The complete actual FIFO collision ledger for one hidden center
Repeated charges are prevented by recording the true parent in the
first coordinate. The first two coordinates have consecutive-range
birth times even if their processing-order positions are far apart.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def neighborPops (w : V) : Finset ℕ := C.popIndices.filter (fun i=>G.Adj w (C.parent w i))

def centerCertificates (w : V) : Finset (V×V×V) :=
  (C.neighborPops w).biUnion fun i=>
    physicalActiveCharges G w (C.parent w i) (C.liveTail i) (C.state i).processed

theorem pop_charge_le (hS : S⊆P) (w : V) :
    (∑ i∈C.neighborPops w,
      (hitsNat G (C.liveTail i) w * hitsNat G (C.state i).processed w +
        (hitsNat G (C.liveTail i) w).choose 2)) ≤ (C.centerCertificates w).card := by
  unfold centerCertificates
  rw [card_biUnion]
  · apply sum_le_sum
    intro i hi
    obtain ⟨hpop,ha⟩ := mem_filter.mp hi
    have hK := mem_range.mp (mem_filter.mp hpop).1
    have hInv := C.invariant hS i hK.le
    exact physicalActiveCharges_payment G w _ _ _ (disjoint_of_subset_left
      (fun x hx=>List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
      hInv.2.2.2.1)
  · intro i hi j hj hne
    have hi' := (mem_filter.mp (show i∈C.neighborPops w from hi)).1
    have hj' := (mem_filter.mp (show j∈C.neighborPops w from hj)).1
    exact physicalActiveCharges_disjoint G w _ _ _ _ _ _
      (fun h => hne (C.parent_inj hS w hi' hj' h))

theorem all_certificates_physical (hS : S⊆P) (w : V) :
    C.centerCertificates w⊆physicalTriple (hostHits G w (knownRetained (C.state K))) := by
  intro v hv
  obtain ⟨i,hi,hcharge⟩ := mem_biUnion.mp hv
  obtain ⟨hpop,ha⟩ := mem_filter.mp hi
  have hK := mem_range.mp (mem_filter.mp hpop).1
  have hInv := C.invariant hS i hK.le
  have hLabel : C.parent w i∈oldActive (C.state i) := List.mem_toFinset.mpr (C.parent_live w i hpop)
  have hTail : C.liveTail i⊆oldActive (C.state i) :=
    fun x hx=>List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
  have hInc := C.known_mono hS hK.le le_rfl
  have hDist : Disjoint (C.liveTail i) (C.state i).processed :=
    disjoint_of_subset_left hTail hInv.2.2.2.1
  have hParent : C.parent w i∈knownRetained (C.state K) := hInc (mem_union_right _ hLabel)
  have hP : C.parent w i∉(C.state i).processed :=
    fun hx=>disjoint_left.mp hInv.2.2.2.1 hLabel hx
  exact physicalActiveCharges_subset G w _ _ _ _ hParent ha
    (fun x hx=>hInc (mem_union_right _ (hTail hx)))
    (fun x hx=>hInc (mem_union_left _ hx)) (C.parent_notin_tail hS w i hpop) hP hDist hcharge

theorem all_certificates_close (hS : S⊆P) (hK : 0<K) (W : ℕ)
    (hW : ∀ j ≤ K,(active (C.state j).queue).length≤W) (w : V) :
    Set.MapsTo (orderedTimeMap (C.birthColor hK)) ↑(C.centerCertificates w) ↑(orderedNearTimes K W) := by
  intro v hv
  obtain ⟨i,hi,hcharge⟩ := mem_biUnion.mp (show v∈C.centerCertificates w from hv)
  have hpop := (mem_filter.mp hi).1
  have hiK := mem_range.mp (mem_filter.mp hpop).1
  obtain ⟨hX,hY⟩ := physicalActiveCharges_live G w _ _ _ v hcharge
  obtain ⟨tx,htx,ty,hty,hxb,hyb,hBand₁,hBand₂⟩ := C.true_live_pair_birth_times hS i W hiK.le
    (fun j hj=>hW j (hj.trans hiK.le)) v.1 v.2.1 (by rw [hX]; exact C.parent_live w i hpop)
    (List.mem_of_mem_tail (List.mem_toFinset.mp hY))
  have hxT := C.birthColor_spec hS hK (⟨tx,htx.trans hiK⟩:Fin K) v.1 hxb
  have hyT := C.birthColor_spec hS hK (⟨ty,hty.trans hiK⟩:Fin K) v.2.1 hyb
  apply (orderedNearTimes_mem K W _).mpr
  simp only [orderedTimeMap,hxT,hyT]
  exact ⟨htx.trans hiK,hty.trans hiK,(C.birthColor hK v.2.2).isLt,hBand₁,hBand₂⟩

theorem actual_center_certificate_bound (hS : S⊆P) (hK : 0<K) (W : ℕ)
    (hW : ∀ j ≤ K,(active (C.state j).queue).length≤W) (w : V) :
    (C.centerCertificates w).card≤27*(∑ u∈orderedNearTimes K W, ∏ j : Fin K,
      ((hostHits G w (C.births j.val)).card.choose (tripleMultiplicity u.1 u.2.1 u.2.2 j.val))) := by
  have h := physical_close_certificate_bound K W (hostHits G w (knownRetained (C.state K)))
    (C.birthColor hK) (C.centerCertificates w) (C.all_certificates_physical hS w)
    (C.all_certificates_close hS hK W hW w)
  simpa only [C.birthColorClass hS hK] using h

#print axioms all_certificates_close
#print axioms actual_center_certificate_bound
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
