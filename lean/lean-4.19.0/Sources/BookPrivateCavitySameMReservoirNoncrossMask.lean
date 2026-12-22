module

public import BookPrivateCavitySameMReservoirMaskSplit
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def frozenHost (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (x y : V) : Bool := fullHostSite A sym (Sym2.mk x y) && !b (Sym2.mk x y)

noncomputable def availableNoncross (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (T : Finset V) (b : Sym2 V→Bool) : Finset (Sym2 V) :=
  ((noncrossOrdered T).filter fun xy =>
    ¬∃ w, frozenHost A sym b xy.1 w=true ∧ frozenHost A sym b xy.2 w=true).image (fun xy => Sym2.mk xy.1 xy.2)
     |>.filter (fun e => b e = true)

omit [Fintype V] [DecidableEq V] [Fintype (Sym2 V)] in
theorem frozenHost_sub (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    {x y : V} (h : frozenHost A sym b x y=true) :
    A x y=true ∧ b (Sym2.mk x y)=false := by
  simpa [frozenHost] using! h

omit [Fintype (Sym2 V)] in
theorem zero_sites_masked_available (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (T : Finset V) (b : Sym2 V→Bool) :
    maskCard (zeroNoncrossSites A T) b≤(availableNoncross A sym T b).card := by
  apply Finset.card_le_card
  intro e h
  obtain ⟨h0,h1⟩ := Finset.mem_filter.mp h
  obtain ⟨xy,hxy,he⟩ := Finset.mem_image.mp h0
  obtain ⟨hx,hz⟩ := Finset.mem_filter.mp hxy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨xy,Finset.mem_filter.mpr ⟨hx,?_⟩,he⟩,h1⟩
  rintro ⟨w,hw,hw'⟩
  have hW : w∈commonNeighbors A xy.1 xy.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(frozenHost_sub A sym b hw).1,(frozenHost_sub A sym b hw').1⟩
  have := Finset.card_pos.mpr ⟨w,hW⟩
  omega

omit [Fintype (Sym2 V)] in
theorem one_sites_masked_available (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (T : Finset V) (b : Sym2 V→Bool) (fallback : {f : Sym2 V // fullHostSite A sym f=true}) :
    maskCard (freedRoster (oneNoncrossTest A sym T) (physicalLeg A sym T fallback)
      (fun x => b x.1)) (fun y => b y.1) ≤ (availableNoncross A sym T b).card := by
  let F := (freedRoster (oneNoncrossTest A sym T) (physicalLeg A sym T fallback)
      (fun x => b x.1)).filter (fun (y : {p : Sym2 V // ¬fullHostSite A sym p=true}) => b y.1=true)
  change F.card≤_
  rw [←Finset.card_image_of_injective F Subtype.val_injective]
  apply Finset.card_le_card
  intro e h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hy
  obtain ⟨hT,hL⟩ := Finset.mem_filter.mp hf
  have h1 := Finset.mem_subtype.mp hT
  let r := uniqueLegData A sym T ⟨y.1,h1⟩
  have ha : b (Sym2.mk r.x r.w)=true := by
    change b (physicalLeg A sym T fallback y).1=true at hL
    simpa [physicalLeg,h1,uniqueLeg,r] using hL
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h1
  have hsymp := (Finset.mem_filter.mp hp).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hsymp,?_⟩,he⟩,hm⟩
  rintro ⟨z,hz,hz'⟩
  have hx := he.trans r.pair_eq
  rcases (Sym2.mk_eq_mk_iff (p := p) (q := (r.x,r.y))).mp hx with h|h
  · have h₁ : p.1=r.x := congrArg Prod.fst h
    have h₂ : p.2=r.y := congrArg Prod.snd h
    rw [h₁] at hz
    rw [h₂] at hz'
    have hZ := r.unique z (frozenHost_sub A sym b hz).1 (frozenHost_sub A sym b hz').1
    have hB := (frozenHost_sub A sym b hz).2
    rw [hZ,ha] at hB
    contradiction
  · have h₁ : p.1=r.y := congrArg Prod.fst h
    have h₂ : p.2=r.x := congrArg Prod.snd h
    rw [h₁] at hz
    rw [h₂] at hz'
    have hZ := r.unique z (frozenHost_sub A sym b hz').1 (frozenHost_sub A sym b hz).1
    have hB := (frozenHost_sub A sym b hz').2
    rw [hZ,ha] at hB
    contradiction

theorem one_non_cross_tails (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (B q : ℝ) (hB : 0<B) (hq : 0≤q) (hq₁ : q≤1)
    (hD : ∀x,degreeReal A x≤B/2)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (fallback : {f : Sym2 V // fullHostSite A sym f=true}) :
    (∑ b : Sym2 V→Bool,
      if ((availableNoncross A sym T b).card:ℝ)<q^2*(oneNoncrossSites A T).card/4
      then maskWeight q b else 0) ≤
      Real.exp (-(q*(oneNoncrossSites A T).card)/(8*B))+
        Real.exp (-(q^2*(oneNoncrossSites A T).card)/16) := by
  let S := oneNoncrossTest A sym T
  let P := fun f : Sym2 V => fullHostSite A sym f=true
  let w := q^2*(oneNoncrossSites A T).card/4
  let test (x : {f // P f}→Bool) (y : {f // ¬P f}→Bool) : ℝ :=
    if (maskCard (freedRoster S (physicalLeg A sym T fallback) x) y:ℝ)<w then 1 else 0
  calc
    _ ≤ ∑ b : Sym2 V→Bool, maskWeight q b*test (fun x => b x.1) (fun y => b y.1) := by
      refine Finset.sum_le_sum fun b _ => ?_
      change (if ((availableNoncross A sym T b).card:ℝ)<w then maskWeight q b else 0) ≤ _
      split
      · rename_i hb
        have ha := one_sites_masked_available A sym T b fallback
        have ha' : ((maskCard (freedRoster S (physicalLeg A sym T fallback) (fun x => b x.1))
            (fun y => b y.1)):ℝ)≤(availableNoncross A sym T b).card := by exact_mod_cast ha
        unfold test
        rw [ite_eq_left (ha'.trans_lt hb),mul_one]
      · exact mul_nonneg (maskWeight_nonneg q hq hq₁ _) (by dsimp [test]; split <;> norm_num)
    _ = ∑ x : {f // P f}→Bool,∑ y : {f // ¬P f}→Bool,
        if (maskCard (freedRoster S (physicalLeg A sym T fallback) x) y:ℝ)<w
        then maskWeight q x*maskWeight q y else 0 := by
      rw [maskSplit_sum q P test]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [test]
      split <;> simp
    _ ≤ _ := by
      have h := mask_two_exposure_lower_tail S (physicalLeg A sym T fallback) B q hB
        (fun f => (physical_leg_load A sym T (B/2) hD fallback f).trans_eq (by ring)) hq hq₁
      have hs : S.card=(oneNoncrossSites A T).card := oneNoncrossTest_card A sym T hTri
      simp only [hs] at h
      exact h

theorem actual_non_cross_tail (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (T : Finset V)
    (d q : ℝ) (hd : 0<d) (hq : 0≤q) (hq₁ : q≤1)
    (hD : ∀x,degreeReal A x≤d) (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hN : 10≤Fintype.card V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (∑ b : Sym2 V→Bool,
      if ((availableNoncross A sym T b).card:ℝ)<q^2*(Fintype.card V:ℝ)^2/160
      then maskWeight q b else 0) ≤
      Real.exp (-(q*(Fintype.card V:ℝ)^2)/(640*d))+
        Real.exp (-(q^2*(Fintype.card V:ℝ)^2)/640) := by
  rcases noncross_zero_or_one_many A T d hD sym hscale hN with hZ|hO
  · have ha := mul_le_mul_of_nonneg_left hZ hq
    have hw := mul_le_mul_of_nonneg_left hq₁ hq
    have hw' := mul_le_mul_of_nonneg_right hw (show (0:ℝ)≤(Fintype.card V:ℝ)^2 by positivity)
    have hh := mask_lower_tail_of_roster q hq hq₁ (zeroNoncrossSites A T)
      (q^2*(Fintype.card V:ℝ)^2/160) (by nlinarith)
    refine (le_trans (Finset.sum_le_sum fun b _ => ?_) hh).trans ?_
    · split
      · rename_i hb
        have hB : (maskCard (zeroNoncrossSites A T) b:ℝ)≤(availableNoncross A sym T b).card := by
          exact_mod_cast zero_sites_masked_available A sym T b
        rw [ite_eq_left (hB.trans_lt hb)]
      · split
        · exact maskWeight_nonneg q hq hq₁ _
        · rfl
    · have he : -(q^2*(Fintype.card V:ℝ)^2/160)/4 = -(q^2*(Fintype.card V:ℝ)^2)/640 := by ring
      rw [he]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · have hpos : 0<(Fintype.card V:ℝ)^2/40 := by
      have hnn : (10:ℝ)≤Fintype.card V := by exact_mod_cast hN
      positivity
    have hs : (oneNoncrossSites A T).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos.trans_le hO)
    obtain ⟨e,he⟩ := hs
    let fallback := uniqueLeg A sym T ⟨e,he⟩
    have h := one_non_cross_tails A sym T (2*d) q (by positivity) hq hq₁ (by simpa using hD) hTri fallback
    refine (le_trans (Finset.sum_le_sum fun b _ => ?_) h).trans ?_
    · split
      · rename_i hb
        have ha := mul_le_mul_of_nonneg_left hO (sq_nonneg q)
        rw [ite_eq_left (hb.trans_le (show q^2*(Fintype.card V:ℝ)^2/160≤q^2*(oneNoncrossSites A T).card/4 by linarith))]
      · split
        · exact maskWeight_nonneg q hq hq₁ _
        · rfl
    · apply add_le_add
      · apply Real.exp_le_exp.mpr
        rw [show -(q*(Fintype.card V:ℝ)^2)/(640*d)=(-(q*((Fintype.card V:ℝ)^2/40)))/(8*(2*d)) by
          ring]
        exact (div_le_div_iff_of_pos_right (by positivity)).mpr (neg_le_neg (mul_le_mul_of_nonneg_left hO hq))
      · apply Real.exp_le_exp.mpr
        have ha := mul_le_mul_of_nonneg_left hO (sq_nonneg q)
        linarith

theorem actual_non_cross_all_cuts_tail (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (d q : ℝ) (hd : 0<d) (hq : 0≤q) (hq₁ : q≤1)
    (hD : ∀x,degreeReal A x≤d) (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hN : 10≤Fintype.card V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    (∑ b : Sym2 V→Bool,
      if ∃ T : Finset V, ((availableNoncross A sym T b).card:ℝ)<q^2*(Fintype.card V:ℝ)^2/160
      then maskWeight q b else 0) ≤
       (2:ℝ)^(Fintype.card V) * (Real.exp (-(q*(Fintype.card V:ℝ)^2)/(640*d))+
        Real.exp (-(q^2*(Fintype.card V:ℝ)^2)/640)) := by
  let f (T : Finset V) (b : Sym2 V→Bool) :=
    if ((availableNoncross A sym T b).card:ℝ)<q^2*(Fintype.card V:ℝ)^2/160
    then maskWeight q b else 0
  have hn (T : Finset V) (b : Sym2 V→Bool) : 0≤f T b := by
    dsimp [f]
    split
    · exact maskWeight_nonneg q hq hq₁ b
    · rfl
  calc
    _ ≤ ∑ b : Sym2 V→Bool,∑ T : Finset V,f T b := by
      refine Finset.sum_le_sum fun b _ => ?_
      split
      · rename_i hB
        obtain ⟨T,hT⟩ := hB
        have he : f T b=maskWeight q b := ite_eq_left hT
        rw [←he]
        exact Finset.single_le_sum (fun T _ => hn T b) (Finset.mem_univ T)
      · exact Finset.sum_nonneg fun T _ => hn T b
    _ = ∑ T : Finset V,∑ b : Sym2 V→Bool,f T b := Finset.sum_comm
    _ ≤ _ := by
      calc
        _ ≤ ∑ _ : Finset V, _ := Finset.sum_le_sum fun T _ =>
          actual_non_cross_tail A sym T d q hd hq hq₁ hD hscale hN hTri
        _ = _ := by simp [nsmul_eq_mul,Fintype.card_finset,mul_add]

end JSP960.BookPrivateCavity.SameM.Reservoir

