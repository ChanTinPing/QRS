module

public import BookPrivateCavitySameMReservoirAugment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

def conflictAround (A : Finset K) (C : K→Finset E) (x : E) : Finset E :=
  (A.filter (fun k => x∈C k)).biUnion C

theorem conflictAround_card (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C) (x : E) (hx : x∈L) :
    (conflictAround A C x).card≤3*Δ := by
  unfold conflictAround
  calc
    _ ≤ ∑ k∈A.filter (fun k => x∈C k),(C k).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈A.filter (fun k => x∈C k),3 :=
      Finset.sum_le_sum fun k hk => (h.1 k (Finset.mem_filter.mp hk).1).2.2
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      simpa [Nat.mul_comm, incidence] using Nat.mul_le_mul_right 3 (h.2 x hx)

def rejectedAugments (L : Finset E) (A : Finset K) (C : K→Finset E) (I : Finset E) : Finset E :=
  (L\I).filter (fun e => ¬Compatible A C (insert e I))

theorem rejectedAugments_cover (L : Finset E) (A : Finset K) (C : K→Finset E)
    (I : Finset E) (hI : Compatible A C I) (hBare : ∀ k∈A,2≤(C k).card) :
    rejectedAugments L A C I⊆I.biUnion (conflictAround A C) := by
  intro e he
  have hFail := (Finset.mem_filter.mp he).2
  simp only [Compatible,not_forall,not_not] at hFail
  obtain ⟨k,hk,hsub⟩ := hFail
  have heC : e∈C k := by
    by_contra hne
    apply hI k hk
    intro x hx
    rcases Finset.mem_insert.mp (hsub hx) with hx'|hx'
    · exact (hne (hx' ▸ hx)).elim
    · exact hx'
  obtain ⟨x,hxC,hne⟩ := Finset.exists_mem_ne (show 1<(C k).card from hBare k hk) e
  have hxI : x∈I := by
    rcases Finset.mem_insert.mp (hsub hxC) with he|hh
    · exact (hne he).elim
    · exact hh
  exact Finset.mem_biUnion.mpr ⟨x,hxI,Finset.mem_biUnion.mpr
    ⟨k,Finset.mem_filter.mpr ⟨hk,hxC⟩,heC⟩⟩

theorem rejectedAugments_card (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C)
    (I : Finset E) (hsub : I⊆L) (hI : Compatible A C I) (hBare : ∀ k∈A,2≤(C k).card) :
    (rejectedAugments L A C I).card≤I.card*(3*Δ) := by
  calc
    _ ≤ (I.biUnion (conflictAround A C)).card :=
      Finset.card_le_card (rejectedAugments_cover L A C I hI hBare)
    _ ≤ ∑ x∈I,(conflictAround A C x).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈I,(3*Δ) := Finset.sum_le_sum fun x hx => conflictAround_card L A C Δ h x (hsub hx)
    _ = _ := by simp

theorem addableSites_lower (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C)
    (I : Finset E) (hsub : I⊆L) (hI : Compatible A C I) (hBare : ∀ k∈A,2≤(C k).card) :
    L.card≤(addableSites L A C I).card+I.card*(1+3*Δ) := by
  have hcount := Finset.card_filter_add_card_filter_not
    (s:=L\I) (fun e => Compatible A C (insert e I))
  have hI' := Finset.card_sdiff_add_card_eq_card hsub
  have hbad := rejectedAugments_card L A C Δ h I hsub hI hBare
  change (addableSites L A C I).card+(rejectedAugments L A C I).card=(L\I).card at hcount
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem exactRoster_ratio_two_sided (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C) (hBare : ∀ k∈A,2≤(C k).card) (k : ℕ) :
    (L.card-k*(1+3*Δ))*(exactRoster L A C k).card ≤ (k+1)*(exactRoster L A C (k+1)).card ∧
      (k+1)*(exactRoster L A C (k+1)).card≤(L.card-k)*(exactRoster L A C k).card := by
  rw [←exactRoster_augmentation L A C k]
  constructor
  · have he : (∑ _∈exactRoster L A C k,(L.card-k*(1+3*Δ))) =
        (L.card-k*(1+3*Δ))*(exactRoster L A C k).card := by simp [Nat.mul_comm]
    rw [←he]
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨hS,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hI
    have hh := addableSites_lower L A C Δ h I hS hC hBare
    rw [hc] at hh
    omega
  · have he : (∑ _∈exactRoster L A C k,(L.card-k)) =
        (L.card-k)*(exactRoster L A C k).card := by simp [Nat.mul_comm]
    rw [←he]
    refine Finset.sum_le_sum fun I hI => ?_
    obtain ⟨hS,_,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hI
    have hh := Finset.card_sdiff_add_card_eq_card hS
    have hB := Finset.card_filter_le (L\I) (fun e => Compatible A C (insert e I))
    change (addableSites L A C I).card≤(L\I).card at hB
    omega

end JSP960.BookPrivateCavity.SameM.Reservoir
