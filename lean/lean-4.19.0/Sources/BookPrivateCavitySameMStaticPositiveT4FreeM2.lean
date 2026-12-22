module

public import BookPrivateCavitySameMStaticPositiveT4FreeQuery
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants Reservoir
open scoped BigOperators Topology Classical
noncomputable section

def t4FreeBookM2 (r n : ℕ) : ℝ :=
  finiteWeightedMean (fullWeight (t4RankN n)) (fun a=>
    (t4BookTotal (t4FinAdj n a) r/(n:ℝ)^2-t4FreeB^(2*r))^2)

theorem t4_free_book_M2_bound (r : ℕ) (hr : 1≤r) (hr3 : r≤3)
    (η : ℝ) (hη : 0<η) (hη1 : η≤1) :
    let U := Bool⊕Fin r
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    ∀ᶠ n : ℕ in atTop,
      t4FreeBookM2 r n ≤
        (t4FreeB^(2*r))^2*(3*η+2*(Fintype.card U:ℝ)^2/(n:ℝ))+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*2*(n:ℝ)^(-1/2:ℝ) := by
  classical
  let U := Bool⊕Fin r
  let e := 2*r
  have he : 2≤e := by dsimp [e]; omega
  have he6 : e≤6 := by dsimp [e]; omega
  have hRange : ((e:ℝ)+55)*sharedCutEta<1/2 := by
    have h6 : (e:ℝ)≤6 := by exact_mod_cast he6
    norm_num [sharedCutEta]
    linarith
  have hLo := t4_uniform_fixed_template_positive e (e+e) he hRange η hη
  filter_upwards [hLo,t4_small_host_upper η hη,eventually_ge_atTop (r+2)] with n hLo hUp hn
  let D := t4RankN n
  let P := fullWeight D
  have hn0 : 0<n := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hCard : Fintype.card U=r+2 := by simp [U,Fintype.card_sum]; omega
  have hScale : (Fintype.card U:ℝ)=(e:ℝ)/2+2 := by rw [hCard]; dsimp [e]; push_cast; ring
  have hUV : Fintype.card U≤Fintype.card (Fin n) := by simpa [hCard] using hn
  have hBook (f : U↪Fin n) :
      ∀ a∈t4BookHostSeed f,a∈physicalCompleteGraph n :=
    t4PhysicalEdges_complete _ _ t4BookRank (t4_book_template_rank r)
  have hUnion (f g : U↪Fin n) :
      ∀ a∈t4BookHostSeed f ∪ t4BookHostSeed g,a∈physicalCompleteGraph n := by
    intro a ha
    exact (mem_union.mp ha).elim (hBook f a) (hBook g a)
  let ok := fun (f : U↪Fin n) a=> t4BookQuery (t4FinAdj n a) f
  have hOne (f : U↪Fin n) :
      (1-η)*(t4FreeB^e*(n:ℝ)^(-(e:ℝ)/2))≤weightedTest P (ok f) := by
    have hF : (t4BookHostSeed f).card=e := t4_book_seed_card f
    obtain ⟨labels,hLab⟩ := t4_choose_support_labels _ e hF
    have htf : ∀ t : Offer, ¬faceEdges t⊆t4BookHostSeed f :=
      t4PhysicalEdges_triangleFree f _ (t4_book_template_triangle_free r)
    have hh := (abs_lt.mp (hLo _ hF (hBook f) htf labels hLab)).1
    change _ ≤ weightedTest (fullWeight (t4RankN n)) (fun a=>t4BookQuery (t4FinAdj n a) f)
    rw [t4_book_single_weighted_eq,←t4_free_nominal_pow n hn0]
    exact ((lt_div_iff₀ (pow_pos (forest_t4_nominal_pos n hn0) _)).mp (by linarith only [hh])).le
  have hTwo (f g : U↪Fin n) (h : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
      weightedTest P (fun a=>ok f a && ok g a)≤(1+η)*(t4FreeB^e*(n:ℝ)^(-(e:ℝ)/2))^2 := by
    have hC := t4_book_pair_disjoint_card f g h
    change weightedTest (fullWeight (t4RankN n))
      (fun a=>t4BookQuery (t4FinAdj n a) f && t4BookQuery (t4FinAdj n a) g)≤_
    rw [t4_book_double_weighted_eq,←t4_free_nominal_pow n hn0,←pow_mul]
    have hC' : (t4BookHostSeed f ∪ t4BookHostSeed g).card=e*2 := by dsimp [e]; omega
    have hh := hUp _ (by rw [hC']; omega) (by rw [hC']; omega) (hUnion f g)
    rwa [hC'] at hh
  have hOverlap (c : @ExactPositiveOverlapChart U U) (p : ExactPositiveOverlapCell (V:=Fin n) c)
      (_hc : c.1.Nonempty) :
      weightedTest P (fun a=>ok p.1.1.1 a && ok p.1.1.2 a)≤
        2*(1/Real.sqrt (n:ℝ))^(2*e-2*(c.1.card-1)-0) := by
    let f := p.1.1.1
    let g := p.1.1.2
    let F := t4BookHostSeed f∪t4BookHostSeed g
    change weightedTest (fullWeight (t4RankN n))
      (fun a=>t4BookQuery (t4FinAdj n a) f && t4BookQuery (t4FinAdj n a) g)≤_
    rw [t4_book_double_weighted_eq]
    have hL : e≤F.card := by
      change 2*r≤F.card
      rw [←t4_book_seed_card f]
      exact card_le_card subset_union_left
    have hU : F.card≤2*e := by
      have h := card_union_le (t4BookHostSeed f) (t4BookHostSeed g)
      rw [t4_book_seed_card,t4_book_seed_card] at h
      dsimp [e,F]
      omega
    have hi := t4_book_pair_overlap_card c p
    change (t4BookHostSeed f∩t4BookHostSeed g).card≤2*(c.1.card-1) at hi
    have hIU := card_union_add_card_inter (t4BookHostSeed f) (t4BookHostSeed g)
    rw [t4_book_seed_card,t4_book_seed_card] at hIU
    have hidx : 2*e-2*(c.1.card-1)-0≤F.card := by dsimp [F,e]; omega
    have hs : 0<1/Real.sqrt (n:ℝ) := by positivity
    have hs1 : 1/Real.sqrt (n:ℝ)≤1 := by
      exact (div_le_one (Real.sqrt_pos.mpr hnR)).mpr
        (by simpa using Real.sqrt_le_sqrt hn1)
    have hq : t4Nominal n≤1/Real.sqrt (n:ℝ) := by
      have h := forest_t4_nominal_le_half n hn0
      convert h using 1
      rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hnR.le]
      congr 1
      ring
    change t4OriginalPositive n F≤_
    calc
      _ ≤ (1+η)*(t4Nominal n)^F.card := hUp F (by omega) (by omega) (hUnion f g)
      _ ≤ 2*(1/Real.sqrt (n:ℝ))^F.card :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (forest_t4_nominal_pos n hn0).le hq _) (pow_nonneg (forest_t4_nominal_pos n hn0).le _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs1 hidx) (by norm_num)
  have hE : 2*(Fintype.card U-1)+0≤2*e := by rw [hCard]; dsimp [e]; omega
  have h := t4BookFixedTemplate_L2_from_relative_queries P (fullWeight_nonneg D) (fullWeight_total D)
    ok e 0 (by decide) (by simpa using hn0) hUV hScale hE t4FreeB η 2 (by unfold t4FreeB; positivity)
    hη.le hη1 (by norm_num)
    (by simpa using hOne) (by simpa using hTwo) (by simpa using hOverlap)
  change _≤_
  simpa only [t4FreeBookM2,t4BookTotal,literalPositiveCount,U,e,ok,Fintype.card_fin,Real.rpow_two] using! h
end
end JSP960.BookPrivateCavity.SameM
