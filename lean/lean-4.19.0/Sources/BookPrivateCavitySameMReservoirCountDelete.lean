module

public import BookPrivateCavitySameMReservoirCountRatios
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

def containsSiteRoster (L : Finset E) (A : Finset K) (C : K→Finset E) (t : ℕ) (v : E) : Finset (Finset E) :=
  (exactRoster L A C t).filter (fun I => v∈I)

theorem containsSiteRoster_card_le (L : Finset E) (A : Finset K) (C : K→Finset E) (k : ℕ) (v : E) :
    (containsSiteRoster L A C (k+1) v).card ≤ (exactRoster L A C k).card := by
  apply Finset.card_le_card_of_injOn (fun I => I.erase v)
  · intro I hI
    obtain ⟨hS,hv⟩ := Finset.mem_filter.mp hI
    obtain ⟨hL,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hS
    apply (exactRoster_mem _ _ _ _ _).mpr
    refine ⟨(Finset.erase_subset _ _).trans hL,
      compatible_mono A C _ _ hC (Finset.erase_subset _ _),?_⟩
    rw [Finset.card_erase_of_mem hv,hc]
    exact Nat.add_sub_cancel _ _
  · intro I hI J hJ he
    have hi := (Finset.mem_filter.mp hI).2
    have hj := (Finset.mem_filter.mp hJ).2
    change I.erase v=J.erase v at he
    rw [←Finset.insert_erase hi,←Finset.insert_erase hj,he]

theorem exactRoster_remove_split (L : Finset E) (A : Finset K) (C : K→Finset E) (k : ℕ) (v : E) :
    (containsSiteRoster L A C k v).card+(exactRoster (L.erase v) (zeroConstraints A C v) C k).card =
       (exactRoster L A C k).card := by
  have hEq : ((exactRoster L A C k).filter (fun I => v∉I))=
      exactRoster (L.erase v) (zeroConstraints A C v) C k := by
    ext I
    constructor
    · intro h
      obtain ⟨hI,hv⟩ := Finset.mem_filter.mp h
      obtain ⟨hL,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp hI
      exact (exactRoster_mem _ _ _ _ _).mpr
        ⟨fun e he => Finset.mem_erase.mpr ⟨fun he' => hv (he' ▸ he),hL he⟩,
          (compatible_zero A C I v hv).mp hC,hc⟩
    · intro h
      obtain ⟨hI,hC,hc⟩ := (exactRoster_mem _ _ _ _ _).mp h
      have hv : v∉I := fun hp => Finset.not_mem_erase _ _ (hI hp)
      exact Finset.mem_filter.mpr
        ⟨(exactRoster_mem _ _ _ _ _).mpr ⟨hI.trans (Finset.erase_subset _ _),
          (compatible_zero A C I v hv).mpr hC,hc⟩,hv⟩
  rw [←hEq]
  exact Finset.filter_card_add_filter_neg_card_eq_card (fun I => v∈I)

theorem exactRoster_one_remove_ratio (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C) (hBare : ∀ k∈A,2≤(C k).card) (k : ℕ) (v : E)
    (hpositive : 0<L.card-k*(1+3*Δ)) :
    (1-((k+1:ℕ):ℝ)/((L.card-k*(1+3*Δ):ℕ):ℝ))*((exactRoster L A C (k+1)).card:ℝ) ≤
      ((exactRoster (L.erase v) (zeroConstraints A C v) C (k+1)).card:ℝ) := by
  have hsplit : ((containsSiteRoster L A C (k+1) v).card:ℝ) +
       ((exactRoster (L.erase v) (zeroConstraints A C v) C (k+1)).card:ℝ) =
         ((exactRoster L A C (k+1)).card:ℝ) := by
    exact_mod_cast exactRoster_remove_split L A C (k+1) v
  have hpin : ((containsSiteRoster L A C (k+1) v).card:ℝ) ≤ ((exactRoster L A C k).card:ℝ) := by
    exact_mod_cast containsSiteRoster_card_le L A C k v
  have hA : ((L.card-k*(1+3*Δ):ℕ):ℝ)*((exactRoster L A C k).card:ℝ) ≤
      ((k+1:ℕ):ℝ)*((exactRoster L A C (k+1)).card:ℝ) := by
    exact_mod_cast (exactRoster_ratio_two_sided L A C Δ h hBare k).1
  have hp : (0:ℝ)<((L.card-k*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast hpositive
  have hr : ((exactRoster L A C k).card:ℝ) ≤
      (((k+1:ℕ):ℝ)*((exactRoster L A C (k+1)).card:ℝ))/((L.card-k*(1+3*Δ):ℕ):ℝ) :=
    (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hA)
  have hr' : ((exactRoster L A C k).card:ℝ)≤
      ((k+1:ℕ):ℝ)/((L.card-k*(1+3*Δ):ℕ):ℝ)*((exactRoster L A C (k+1)).card:ℝ) := by
    simpa [div_mul_eq_mul_div,mul_comm] using hr
  rw [sub_mul,one_mul]
  linarith only [hsplit,hpin,hr']

end JSP960.BookPrivateCavity.SameM.Reservoir
