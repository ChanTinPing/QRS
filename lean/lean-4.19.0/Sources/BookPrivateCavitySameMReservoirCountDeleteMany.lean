module

public import BookPrivateCavitySameMReservoirCountDelete
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

def restrictConstraints (A : Finset K) (C : K→Finset E) (S : Finset E) : Finset K :=
  A.filter (fun k => C k⊆S)

theorem admissible_restrict {Δ : ℕ} {L S : Finset E} {A : Finset K} {C : K→Finset E}
    (h : Admissible Δ L A C) (hSL : S⊆L) : Admissible Δ S (restrictConstraints A C S) C := by
  refine ⟨fun k hk => ?_,fun v hv => ?_⟩
  · obtain ⟨hA,hS⟩ := Finset.mem_filter.mp hk
    exact ⟨(h.1 k hA).1,hS,(h.1 k hA).2.2⟩
  · exact (incidence_subset _ _ C (Finset.filter_subset _ _) v).trans (h.2 v (hSL hv))

theorem restrictConstraints_erase (A : Finset K) (C : K→Finset E) (S : Finset E) (v : E) :
    zeroConstraints (restrictConstraints A C S) C v = restrictConstraints A C (S.erase v) := by
  ext j
  simp only [zeroConstraints,restrictConstraints,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA,hs⟩,hV⟩
    exact ⟨hA,fun x hx => Finset.mem_erase.mpr ⟨fun he => hV (he ▸ hx),hs hx⟩⟩
  · rintro ⟨hA,hs⟩
    exact ⟨⟨hA,hs.trans (Finset.erase_subset _ _)⟩,fun h => Finset.not_mem_erase _ _ (hs h)⟩

theorem restrictConstraints_all {Δ : ℕ} {L : Finset E} {A : Finset K} {C : K→Finset E}
    (h : Admissible Δ L A C) : restrictConstraints A C L=A := by
  ext j
  simp only [restrictConstraints,Finset.mem_filter]
  exact ⟨And.left,fun hA => ⟨hA,(h.1 j hA).2.1⟩⟩

theorem exactRoster_many_remove_ratio (L : Finset E) (A : Finset K) (C : K→Finset E)
    (Δ : ℕ) (h : Admissible Δ L A C) (hBare : ∀ k∈A,2≤(C k).card) (k : ℕ) (r : ℝ)
    (R₀ : ℕ) (hR : 0<R₀-k*(1+3*Δ))
    (hr : ((k+1:ℕ):ℝ)/((R₀-k*(1+3*Δ):ℕ):ℝ)≤r) (hr' : r≤1)
    (D : Finset E) (hD : D⊆L) (hMin : R₀≤(L\D).card) :
    (1-r)^D.card*((exactRoster L A C (k+1)).card:ℝ) ≤
      ((exactRoster (L\D) (restrictConstraints A C (L\D)) C (k+1)).card:ℝ) := by
  induction D using Finset.induction_on with
  | empty => simp [restrictConstraints_all h]
  | @insert v D hv ih =>
      let S := L\D
      let S' := L\insert v D
      let A₁ := restrictConstraints A C S
      have hErase : S.erase v=S' := by
        ext x
        simp [S,S',Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert,not_or,and_assoc,and_left_comm,and_comm]
      have hD' : D⊆L := (Finset.subset_insert v D).trans hD
      have hS' : S'⊆S := by
        rw [←hErase]
        exact Finset.erase_subset _ _
      have hR' : R₀≤S.card := hMin.trans (Finset.card_le_card hS')
      have hOld := ih hD' hR'
      have hA' := admissible_restrict h (Finset.sdiff_subset : S⊆L)
      have hp : 0<S.card-k*(1+3*Δ) := by omega
      have hSingle := exactRoster_one_remove_ratio S A₁ C Δ hA'
        (fun k hk => hBare k (Finset.mem_filter.mp hk).1) k v hp
      rw [restrictConstraints_erase A C S v,hErase] at hSingle
      have hDeno : ((R₀-k*(1+3*Δ):ℕ):ℝ)≤((S.card-k*(1+3*Δ):ℕ):ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hR' (k*(1+3*Δ))
      have hr₀ : ((k+1:ℕ):ℝ)/((S.card-k*(1+3*Δ):ℕ):ℝ)≤r := by
        have hPos : (0:ℝ)<((R₀-k*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast hR
        exact (div_le_div_of_nonneg_left (by positivity) hPos hDeno).trans hr
      have hMono : (1-r)*((exactRoster S A₁ C (k+1)).card:ℝ) ≤
          (1-((k+1:ℕ):ℝ)/((S.card-k*(1+3*Δ):ℕ):ℝ))*((exactRoster S A₁ C (k+1)).card:ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hr₀ 1) (by positivity)
      have hStep := hMono.trans hSingle
      rw [Finset.card_insert_of_not_mem hv,pow_succ]
      refine le_trans ?_ hStep
      have he := mul_le_mul_of_nonneg_left hOld (sub_nonneg.mpr hr')
      simpa [S,A₁,mul_comm,mul_left_comm,mul_assoc] using he

end JSP960.BookPrivateCavity.SameM.Reservoir
