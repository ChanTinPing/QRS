module

public import RemovalTerminalLawEarlyTrackingBFLOuterTail
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants

noncomputable def bflLayerDensity (E : Finset Edge) (R U : Finset ℕ) : ℝ :=
  ((selectedInside (R∪U) E).card:ℝ)/(U.card:ℝ)

/-- Maximum rooted density, breaking ties by smallest free vertex set.
This is the strictly balanced block used in the BFL quotient induction. -/
theorem bfl_strict_dense_layer (E : Finset Edge) (R U : Finset ℕ) (hU : U.Nonempty) :
    ∃ C⊆U, C.Nonempty ∧
      (∀ D⊆U,D.Nonempty → bflLayerDensity E R D≤bflLayerDensity E R C) ∧
      (∀ D⊂C,D.Nonempty → bflLayerDensity E R D<bflLayerDensity E R C) := by
  classical
  let P := U.powerset.filter (fun C => C.Nonempty)
  have hP : P.Nonempty :=
    ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,hU⟩⟩
  obtain ⟨C₀,hC₀,hm⟩ := Finset.exists_max_image P (bflLayerDensity E R) hP
  let Q := P.filter fun D => bflLayerDensity E R D=bflLayerDensity E R C₀
  have hQ : Q.Nonempty := ⟨C₀,Finset.mem_filter.mpr ⟨hC₀,rfl⟩⟩
  obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image Q Finset.card hQ
  obtain ⟨hC',hr⟩ := Finset.mem_filter.mp hC
  obtain ⟨hCU,hne⟩ := Finset.mem_filter.mp hC'
  change bflLayerDensity E R C=bflLayerDensity E R C₀ at hr
  refine ⟨C,Finset.mem_powerset.mp hCU,hne,?_,?_⟩
  · intro D hD hd
    rw [hr]
    exact hm D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD,hd⟩)
  · intro D hDC hd
    have hdu := hDC.subset.trans (Finset.mem_powerset.mp hCU)
    have hp : D∈P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hdu,hd⟩
    have hle := hm D hp
    rw [hr]
    refine lt_of_le_of_ne hle ?_
    intro he
    have hqd : D∈Q := Finset.mem_filter.mpr ⟨hp,he⟩
    exact (Nat.not_lt_of_ge (hmin D hqd)) (Finset.card_lt_card hDC)

def bflLayerQuotient (E : Finset Edge) (R C : Finset ℕ) : Finset Edge :=
  E \ selectedInside (R∪C) E

theorem bfl_selection_union_card (E : Finset Edge) (R C D : Finset ℕ) :
    (selectedInside (R∪(C∪D)) E).card=
      (selectedInside (R∪C) E).card+
      (selectedInside ((R∪C)∪D) (bflLayerQuotient E R C)).card := by
  classical
  let A := selectedInside (R∪C) E
  let B := selectedInside ((R∪C)∪D) E
  have hsub : A⊆B := by
    intro ed he
    obtain ⟨hh,h₁,h₂⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hh,Finset.mem_union_left _ h₁,Finset.mem_union_left _ h₂⟩
  have hdiff : selectedInside ((R∪C)∪D) (bflLayerQuotient E R C)=B \ A := by
    ext ed
    simp only [selectedInside,bflLayerQuotient,Finset.mem_filter,Finset.mem_sdiff,A,B]
    tauto
  rw [hdiff,←Finset.union_assoc]
  change B.card=A.card+(B \ A).card
  have H := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_eq_right.mpr hsub] at H
  omega

/-- Greedy quotient densities cannot go up: a denser next layer would
have increased the density of their union at the previous stage. -/
theorem bfl_quotient_density_antitone (E : Finset Edge) (R U C D : Finset ℕ)
    (hCU : C⊆U) (hDU : D⊆U) (hC : C.Nonempty) (hD : D.Nonempty) (hdis : Disjoint C D)
    (hmax : ∀ S⊆U,S.Nonempty → bflLayerDensity E R S≤bflLayerDensity E R C) :
    bflLayerDensity (bflLayerQuotient E R C) (R∪C) D ≤ bflLayerDensity E R C := by
  have H := hmax (C∪D) (Finset.union_subset hCU hDU)
    ⟨hC.choose,Finset.mem_union_left _ hC.choose_spec⟩
  unfold bflLayerDensity at H ⊢
  rw [bfl_selection_union_card E R C D,Finset.card_union_of_disjoint hdis,
    Nat.cast_add,Nat.cast_add] at H
  have hc : 0<(C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
  have hd : 0<(D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hD
  have HK := (div_le_div_iff₀ (add_pos hc hd) hc).mp H
  apply (div_le_div_iff₀ hd hc).mpr
  nlinarith only [HK]

/-- Each certified block is a maximal-density, strict rooted
subextension of the current genuine quotient. -/
inductive BFLDensityProfile : Finset Edge → Finset ℕ → Finset ℕ → List (ℕ×ℕ) → Prop
  | nil (E : Finset Edge) (R : Finset ℕ) (hE : selectedInside R E=∅) :
      BFLDensityProfile E R ∅ []
  | cons (E : Finset Edge) (R U C : Finset ℕ) (hC : C⊆U) (hNe : C.Nonempty)
      (hmax : ∀ D⊆U,D.Nonempty → bflLayerDensity E R D≤bflLayerDensity E R C)
      (hstrict : ∀ D⊂C,D.Nonempty → bflLayerDensity E R D<bflLayerDensity E R C)
      (l : List (ℕ×ℕ))
      (tail : BFLDensityProfile (bflLayerQuotient E R C) (R∪C) (U \ C) l) :
      BFLDensityProfile E R U ((C.card,(selectedInside (R∪C) E).card)::l)

theorem bfl_densityProfile_exists (E : Finset Edge) (R U : Finset ℕ)
    (hroot : selectedInside R E=∅) :
    ∃ l, BFLDensityProfile E R U l := by
  classical
  generalize hK : U.card=k
  induction k using Nat.strong_induction_on generalizing E R U with
  | ind k ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨C,hCU,hC,hmax,hstrict⟩ := bfl_strict_dense_layer E R U hU
      have hlt : (U \ C).card<k := by
        rw [←hK]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        intro hh
        obtain ⟨c,hc⟩ := hC
        have H : c∈U \ C := hh.symm ▸ hCU hc
        exact (Finset.mem_sdiff.mp H).2 hc
      have hnil : selectedInside (R∪C) (bflLayerQuotient E R C)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he',h₁,h₂⟩ := Finset.mem_filter.mp he
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp he'
        exact hn (Finset.mem_filter.mpr ⟨hg,h₁,h₂⟩)
      obtain ⟨l,hl⟩ := ih _ hlt _ _ _ hnil rfl
      exact ⟨_,BFLDensityProfile.cons E R U C hCU hC hmax hstrict l hl⟩
    · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst U
      exact ⟨[],BFLDensityProfile.nil E R hroot⟩

noncomputable def bflProfileDensity (u : ℕ×ℕ) : ℝ := (u.2:ℝ)/(u.1:ℝ)

theorem bfl_densityProfile_cardinals (E : Finset Edge) (R U : Finset ℕ)
    (l : List (ℕ×ℕ)) (h : BFLDensityProfile E R U l) :
    (l.map Prod.fst).sum=U.card ∧
    (l.map Prod.snd).sum=(selectedInside (R∪U) E).card := by
  induction h with
  | nil E R hE => simp [hE]
  | cons E R U C hC _ _ _ l _ ih =>
    simp only [List.map_cons,List.sum_cons,ih.1,ih.2]
    constructor
    · have H := Finset.card_sdiff_add_card_inter U C
      rw [Finset.inter_eq_right.mpr hC] at H
      omega
    · rw [←bfl_selection_union_card E R C (U \ C),Finset.union_sdiff_of_subset hC]

theorem bfl_densityProfile_cap (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) (J : ℝ)
    (H : ∀ D⊆U,D.Nonempty → bflLayerDensity E R D≤J) :
    ∀ d∈l,bflProfileDensity d≤J := by
  induction h with
  | nil => simp
  | cons E R U C hC hNe hmax hstrict l h ih =>
    intro d hd
    have hc := H C hC hNe
    simp only [List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact hc
    · apply ih (fun D hs hn => ?_) d hd
      have hDU : D⊆U := hs.trans Finset.sdiff_subset
      have hdis : Disjoint C D := by
        rw [Finset.disjoint_left]
        intro v hv hD
        exact (Finset.mem_sdiff.mp (hs hD)).2 hv
      exact (bfl_quotient_density_antitone E R U C D hC hDU hNe hn hdis hmax).trans hc

theorem bfl_densityProfile_decreasing (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) :
    l.Pairwise (fun u v => bflProfileDensity v≤bflProfileDensity u) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons E R U C hC hNe hmax hstrict l h ih =>
    refine List.Pairwise.cons (bfl_densityProfile_cap _ _ _ _ h _ ?_) ih
    intro D hs hn
    have hDU : D⊆U := hs.trans Finset.sdiff_subset
    have hdis : Disjoint C D := by
      rw [Finset.disjoint_left]
      intro v hv hD
      exact (Finset.mem_sdiff.mp (hs hD)).2 hv
    exact bfl_quotient_density_antitone E R U C D hC hDU hNe hn hdis hmax

theorem bfl_densityProfile_nonzero (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) : ∀ d∈l,0<d.1 := by
  induction h with
  | nil => simp
  | cons E R U C hC hNe hmax hstrict l h ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact Finset.card_pos.mpr hNe
    · exact ih d hd

/-- The first alternative of BFL Corollary 3.3 requires each greedy
factor to be above unit scale, not each intermediate quotient to be balanced. -/
theorem bfl_densityProfile_large_factors (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) (n p : ℝ) (hn : 0≤n) (hp : 0≤p) (hp' : p≤1)
    (hscale : ∀ C⊆U,C.Nonempty → 1≤n^C.card*p^(selectedInside (R∪C) E).card) :
    ∀ d∈l,1≤n^d.1*p^d.2 := by
  have hdec := bfl_densityProfile_decreasing E R U l h
  have hpos := bfl_densityProfile_nonzero E R U l h
  cases h with
  | nil => simp
  | cons E R U C hCU hC hmax hstrict ds h =>
    intro d hd
    have hS := hscale C hCU hC
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hS
    · have hden := (List.pairwise_cons.mp hdec).1 d hd
      have hc : 0<(C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hC
      have hdp := hpos d (List.mem_cons_of_mem _ hd)
      have hdp' : 0<(d.1:ℝ) := by exact_mod_cast hdp
      change (d.2:ℝ)/(d.1:ℝ)≤((selectedInside (R∪C) E).card:ℝ)/(C.card:ℝ) at hden
      have H : C.card*d.2≤(selectedInside (R∪C) E).card*d.1 := by
        have H := (div_le_div_iff₀ hdp' hc).mp hden
        exact_mod_cast (show (C.card:ℝ)*d.2≤_ from (mul_comm (d.2:ℝ) (C.card:ℝ)) ▸ H)
      apply (one_le_pow_iff_of_nonneg (by positivity : 0≤n^d.1*p^d.2)
        (Finset.card_pos.mpr hC).ne').mp
      exact (one_le_pow₀ hS).trans (balancedScale_pow_lower n p hn hp hp' _ _ _ _ H)

theorem bflLayerQuotient_iter (E : Finset Edge) (R C D : Finset ℕ) :
    bflLayerQuotient (bflLayerQuotient E R C) (R∪C) D =
      bflLayerQuotient E R (C∪D) := by
  classical
  ext e
  simp only [bflLayerQuotient,selectedInside,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_union,or_assoc]
  tauto

theorem bfl_densityProfile_last_small (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) (hR : selectedInside R E=∅) (n p : ℝ)
    (H : ∀ C⊆U, n^(U \ C).card*
      p^(selectedInside (R∪U) (bflLayerQuotient E R C)).card≤1) :
    ∀ d, l.getLast?=some d → n^d.1*p^d.2≤1 := by
  induction h with
  | nil => simp
  | cons E R U C hC hNe hmax hstrict l tail ih =>
    intro d hd
    cases l with
    | nil =>
      have hCU : C=U := by
        have hk := (bfl_densityProfile_cardinals _ _ _ _ tail).1
        simp only [List.map_nil,List.sum_nil] at hk
        apply Finset.Subset.antisymm hC
        intro x hx
        by_contra hN
        have hh : x∈U \ C := Finset.mem_sdiff.mpr ⟨hx,hN⟩
        have hk' : U \ C=∅ := Finset.card_eq_zero.mp hk.symm
        rw [hk'] at hh
        exact Finset.notMem_empty x hh
      have hy : bflLayerQuotient E R ∅=E := by simp [bflLayerQuotient,hR]
      simp only [List.getLast?_singleton,Option.some.injEq] at hd
      subst d
      subst U
      simpa [hy] using H ∅ (Finset.empty_subset _)
    | cons d' l =>
      apply ih ?_ ?_ d (by simpa using hd)
      · apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he',h₁,h₂⟩ := Finset.mem_filter.mp he
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp he'
        exact hn (Finset.mem_filter.mpr ⟨hg,h₁,h₂⟩)
      intro D hD
      have hDU := hD.trans Finset.sdiff_subset
      have HU := H (C∪D) (Finset.union_subset hC hDU)
      rw [bflLayerQuotient_iter] 
      have h₁ : (U \ C) \ D=U \ (C∪D) := by ext x; simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
      have h₂ : (R∪C)∪(U \ C)=R∪U := by rw [Finset.union_assoc,Finset.union_sdiff_of_subset hC]
      rwa [h₁,h₂]

private theorem bfl_profile_last_le (l : List (ℕ×ℕ))
    (h : l.Pairwise (fun u v => bflProfileDensity v≤bflProfileDensity u))
    (a d : ℕ×ℕ) (ha : l.getLast?=some a) (hd : d∈l) :
    bflProfileDensity a≤bflProfileDensity d := by
  induction l with
  | nil => simp at ha
  | cons u l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton,Option.some.injEq] at ha
      simp only [List.mem_singleton] at hd
      rw [←ha,hd]
    | cons w l =>
      rw [List.getLast?_cons_cons] at ha
      obtain ⟨pre,htail⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp hd with rfl|hd
      · exact pre a (List.mem_of_getLast? ha)
      · exact ih htail ha hd

theorem bfl_densityProfile_small_factors (E : Finset Edge) (R U : Finset ℕ) (l : List (ℕ×ℕ))
    (h : BFLDensityProfile E R U l) (hR : selectedInside R E=∅)
    (n p : ℝ) (hn : 0≤n) (hp : 0≤p) (hp' : p≤1)
    (H : ∀ C⊆U, n^(U \ C).card*
      p^(selectedInside (R∪U) (bflLayerQuotient E R C)).card≤1) :
    ∀ d∈l,n^d.1*p^d.2≤1 := by
  intro d hd
  cases hLast : l.getLast? with
  | none =>
    have h0 := List.getLast?_eq_none_iff.mp hLast
    simp [h0] at hd
  | some a =>
    have hS := bfl_densityProfile_last_small E R U l h hR n p H a hLast
    have ha₀ := bfl_densityProfile_nonzero E R U l h a (List.mem_of_getLast? hLast)
    have hd₀ := bfl_densityProfile_nonzero E R U l h d hd
    have hden := bfl_profile_last_le l (bfl_densityProfile_decreasing E R U l h) a d hLast hd
    change (a.2:ℝ)/(a.1:ℝ)≤(d.2:ℝ)/(d.1:ℝ) at hden
    have hmul : d.1*a.2≤d.2*a.1 := by
      have ha' : 0<(a.1:ℝ) := by exact_mod_cast ha₀
      have hd' : 0<(d.1:ℝ) := by exact_mod_cast hd₀
      have hh := (div_le_div_iff₀ ha' hd').mp hden
      exact_mod_cast (show (d.1:ℝ)*a.2≤_ from (mul_comm (a.2:ℝ) (d.1:ℝ)) ▸ hh)
    have Hratio := balancedScale_pow_lower n p hn hp hp' _ _ _ _ hmul
    apply Classical.byContradiction
    intro hN
    have hgt : 1<n^d.1*p^d.2 := lt_of_not_ge hN
    have Ha : (n^a.1*p^a.2)^d.1≤1 := pow_le_one₀ (by positivity) hS
    have Hd : 1<(n^d.1*p^d.2)^a.1 := one_lt_pow₀ hgt ha₀.ne'
    exact (not_lt_of_ge (Hratio.trans Ha)) Hd

end JSP960.RemovalTerminalLaw
