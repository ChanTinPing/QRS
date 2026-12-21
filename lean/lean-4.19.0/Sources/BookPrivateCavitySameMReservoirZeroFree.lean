module

public import BookPrivateCavitySameMReservoirSite
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E] [DecidableEq K]

theorem zero_branch_ratio_near
    {Δ n : ℕ} {a : ℝ} {z : E→ℂ} (ha : 0≤a) (hsmall : a*(1+(Δ:ℝ))≤1/16)
    (hPrev : SiteReady (K:=K) Δ n z (2*a))
    (L : Finset E) (A : Finset K) (C : K→Finset E) (v : E) (hcut : (L.erase v).card≤n)
    (hA : Admissible Δ L A C) (hv : v∈L) (hvFeas : Compatible A C {v}) :
    ‖partition (L.erase v) A (oneConstraints C v) z /
      partition (L.erase v) (zeroConstraints A C v) C z-1‖≤4*a*(Δ:ℝ) := by
  let B := zeroConstraints A C v
  let J := A.filter (fun k => v∈C k)
  let C' := oneConstraints C v
  let L' := L.erase v
  have hJo : B∪J=A := by
    ext k
    simp [B,J,zeroConstraints]
    tauto
  have hB : ∀ k∈B,C k=C' k := fun k hk => (Finset.erase_eq_of_not_mem (Finset.mem_filter.mp hk).2).symm
  have hz : partition L' B C z=partition L' B C' z := partition_congr_constraints L' B C C' z hB
  have hA' : Admissible Δ L' A C' := admissible_one hA v hvFeas
  have hadd (J' : Finset K) (hJ' : J'⊆J) : Admissible Δ L' (B∪J') C' :=
    admissible_subset hA' (fun k hk => hJo ▸
      Finset.mem_union.mpr ((Finset.mem_union.mp hk).imp id (fun hh => hJ' hh)))
  have hJcard : J.card≤Δ := hA.2 v hv
  have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
  have hsize : (J.card:ℝ)*(2*a)≤1/2 := by
    have hJC : (J.card:ℝ)≤Δ := by exact_mod_cast hJcard
    nlinarith [mul_le_mul_of_nonneg_right hJC ha]
  have hZ (J':Finset K) (hJ':J'⊆J) := (hPrev L' (B∪J') C' hcut (hadd _ hJ')).1
  have hP (J':Finset K) (hJ':J'⊆J) (k : K) (hk : k∈J) :
      ‖pinnedPartition L' (B∪J') C' (C' k) z / partition L' (B∪J') C' z‖≤2*a := by
    have hka : k∈A := (Finset.mem_filter.mp hk).1
    exact siteReady_pinned_bound hPrev (by positivity) (by linarith) L' (B∪J') C' (C' k)
      hcut (hadd _ hJ') ((hA'.1 _ hka).1)
  have hr := constraint_ratio_small L' B J C' z (2*a) (by positivity) hsize hZ hP
  rw [hJo,←hz] at hr
  apply hr.trans
  have hJC : (J.card:ℝ)≤Δ := by exact_mod_cast hJcard
  nlinarith only [mul_le_mul_of_nonneg_right hJC ha]

theorem one_step_nonzero_small_site
    {Δ n : ℕ} {a : ℝ} {z : E→ℂ} (ha : 0≤a) (hsmall : a*(1+(Δ:ℝ))≤1/16)
    (hz : ∀ x,‖z x‖≤a) (hPrev : SiteReady (K:=K) Δ n z (2*a))
    (L : Finset E) (A : Finset K) (C : K→Finset E) (v : E) (hcut : (L.erase v).card≤n)
    (hA : Admissible Δ L A C) (hv : v∈L) :
    partition L A C z≠0 ∧ ‖pinnedPartition L A C {v} z/partition L A C z‖≤2*a := by
  let Z := partition L A C z
  let Z0 := partition (L.erase v) (zeroConstraints A C v) C z
  let Z1 := partition (L.erase v) A (oneConstraints C v) z
  have h0 : Z0≠0 := (hPrev _ _ _ hcut (admissible_zero hA v)).1
  have hd : Z=Z0+z v*Z1 := partition_delete L A C z v hv
  by_cases hF : Compatible A C {v}
  · let S := Z1/Z0
    let r := z v*S
    have hS : ‖S-1‖≤4*a*(Δ:ℝ) := zero_branch_ratio_near ha hsmall hPrev L A C v hcut hA hv hF
    have ha' : a≤1/16 := by nlinarith [mul_nonneg ha (show (0:ℝ)≤Δ by positivity)]
    have hS' : ‖S‖≤3/2 := by
      have hh := norm_add_le (S-1) (1:ℂ)
      have he : S-1+1=S := by ring
      rw [he,norm_one] at hh
      nlinarith only [hh,hS,hsmall,ha]
    have hr : ‖r‖≤(3/2)*a := by
      unfold r
      rw [norm_mul]
      have h := mul_le_mul (hz v) hS' (norm_nonneg _) ha
      simpa [mul_comm] using h
    have hden : (3/4:ℝ)≤‖1+r‖ := by
      have hh := norm_sub_le (1+r) r
      have he : (1:ℂ)+r-r=1 := by ring
      rw [he,norm_one] at hh
      linarith only [hh,hr,ha']
    have hnon : 1+r≠0 := fun he => by rw [he,norm_zero] at hden; norm_num at hden
    have heq : Z=Z0*(1+r) := by
      rw [hd]
      unfold r S
      field_simp [h0]
    have hZ : Z≠0 := heq ▸ mul_ne_zero h0 hnon
    refine ⟨hZ,?_⟩
    rw [pinnedPartition_single L A C z v hv]
    change ‖z v*Z1/Z‖≤2*a
    have hrat : z v*Z1/Z = r/(1+r) := by
      rw [heq]
      unfold r S
      field_simp [h0,hnon]
    rw [hrat,norm_div]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
    have hb := mul_le_mul_of_nonneg_left hden (show 0≤2*a by positivity)
    linarith only [hr,hb]
  · have hs : Z1=0 := one_hit_infeasible L A C z v hF
    have he : Z=Z0 := by rw [hd,hs,mul_zero,add_zero]
    have hZ : Z≠0 := fun h => h0 (he.symm.trans h)
    refine ⟨hZ,?_⟩
    rw [pinnedPartition_single L A C z v hv]
    change ‖z v*Z1/Z‖≤2*a
    rw [hs,mul_zero,zero_div,norm_zero]
    positivity

omit [DecidableEq K] in
theorem partition_empty_space {Δ : ℕ} (A : Finset K) (C : K→Finset E) (z : E→ℂ)
    (hA : Admissible Δ ∅ A C) : partition ∅ A C z=1 := by
  have h : Compatible A C ∅ := by
    intro k hk hsub
    obtain ⟨v,hv⟩ := (hA.1 k hk).1
    exact Finset.not_mem_empty v (hsub hv)
  simp [partition,h]

theorem reservoir_siteReady (Δ : ℕ) (z : E→ℂ) (a : ℝ) (ha : 0≤a)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hz : ∀ x,‖z x‖≤a) (n : ℕ) :
    SiteReady (K:=K) Δ n z (2*a) := by
  induction n with
  | zero =>
      intro L A C hcard hA
      have hL : L=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst L
      refine ⟨?_,fun v hv => (Finset.not_mem_empty v hv).elim⟩
      rw [partition_empty_space A C z hA]
      exact one_ne_zero
  | succ n ih =>
      intro L A C hcard hA
      by_cases hPrev : L.card≤n
      · exact ih L A C hPrev hA
      have hN : L.Nonempty := Finset.card_pos.mp (by omega)
      have hStep (v : E) (hv : v∈L) :
          partition L A C z≠0 ∧ ‖pinnedPartition L A C {v} z/partition L A C z‖≤2*a := by
        have hcut : (L.erase v).card≤n := by rw [Finset.card_erase_of_mem hv]; omega
        exact one_step_nonzero_small_site ha hsmall hz ih L A C v hcut hA hv
      obtain ⟨v,hv⟩ := hN
      exact ⟨(hStep v hv).1,fun w hw => (hStep w hw).2⟩

theorem reservoir_complex_zero_free (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hz : ∀ x,‖z x‖≤a) :
    partition L A C z≠0 ∧
      ∀ v∈L, ‖pinnedPartition L A C {v} z/partition L A C z‖≤2*a :=
  reservoir_siteReady Δ z a ha hsmall hz L.card L A C le_rfl hA

theorem reservoir_ratio_near_one (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (a : ℝ) (ha : 0≤a) (hA : Admissible Δ L A C)
    (hsmall : a*(1+(Δ:ℝ))≤1/16) (hz : ∀ x,‖z x‖≤a)
    (v : E) (hv : v∈L) (hF : Compatible A C {v}) :
    ‖partition (L.erase v) A (oneConstraints C v) z /
      partition (L.erase v) (zeroConstraints A C v) C z-1‖≤4*a*(Δ:ℝ) :=
  zero_branch_ratio_near ha hsmall (reservoir_siteReady Δ z a ha hsmall hz (L.erase v).card)
    L A C v le_rfl hA hv hF

end JSP960.BookPrivateCavity.SameM.Reservoir
