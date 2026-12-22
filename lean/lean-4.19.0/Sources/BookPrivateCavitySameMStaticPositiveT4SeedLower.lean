module


public import BookSingleSurvivalPrefixExpectation
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival
open PrefixExpectation AnnealFixed
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem t4_guardedSeed_bounds (T : Finset Offer) (F : Finset Edge)
    (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph) :
    0≤guardedSeedSurvival T F good n i g ∧ guardedSeedSurvival T F good n i g≤1 := by
  classical
  induction n generalizing i g with
  | zero =>
    unfold guardedSeedSurvival
    split <;> norm_num
  | succ n ih =>
    unfold guardedSeedSurvival
    split
    · constructor
      · exact div_nonneg (Finset.sum_nonneg (fun t _=>(ih _ _).1)) (Nat.cast_nonneg _)
      · by_cases h : (liveProposals T g).card=0
        · simp [h]
        · have h0 : (0:ℝ)<(liveProposals T g).card := by exact_mod_cast Nat.pos_of_ne_zero h
          apply (div_le_iff₀ h0).2
          simpa only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using
            (Finset.sum_le_sum (s:=liveProposals T g) (fun t _=>(ih (i+1) (removeOffer g t)).2))
    · norm_num

def t4PrefixFloor (stay : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,_ => 1
  | n+1,i => stay i * t4PrefixFloor stay n (i+1)

theorem t4PrefixFloor_bounds (stay : ℕ→ℝ) (hS : ∀ i,0≤stay i ∧ stay i≤1) (n i : ℕ) :
    0≤t4PrefixFloor stay n i ∧ t4PrefixFloor stay n i≤1 := by
  induction n generalizing i with
  | zero => norm_num [t4PrefixFloor]
  | succ n ih =>
    rw [t4PrefixFloor]
    exact ⟨mul_nonneg (hS i).1 (ih _).1,by simpa using mul_le_mul (hS i).2 (ih _).2 (ih _).1 zero_le_one⟩

set_option maxHeartbeats 800000 in
theorem t4_survival_lower_with_failed_gate
    (T : Finset Offer) (F : Finset Edge) (good : ℕ→Graph→Prop)
    (stay : ℕ→ℝ) (hS : ∀ i,0≤stay i ∧ stay i≤1)
    (hStep : ∀ i G,good i G → (∀ e∈F,e∈G) → (liveProposals T G).Nonempty →
      stay i*((liveProposals T G).card:ℝ) ≤
        ((liveProposals T G).filter (fun t=>∀ e∈F,e∈removeOffer G t)).card)
    (n i : ℕ) (g : Graph) (hF : ∀ e∈F,e∈g) :
    t4PrefixFloor stay n i ≤
      guardedSeedSurvival T F good n i g + (1-guardedSeedSurvival T ∅ good n i g) := by
  classical
  induction n generalizing i g with
  | zero =>
    by_cases hg : good i g
    · rw [t4PrefixFloor,guardedSeedSurvival,guardedSeedSurvival,
        ite_eq_left ⟨hg,hF⟩,ite_eq_left ⟨hg,by simp⟩]
      norm_num
    · rw [t4PrefixFloor,guardedSeedSurvival_failed T F good _ _ _ (fun h=>hg h.1),
        guardedSeedSurvival_failed T ∅ good _ _ _ (fun h=>hg h.1)]
      norm_num
  | succ n ih =>
    by_cases hg : good i g
    · rw [t4PrefixFloor,guardedSeedSurvival,guardedSeedSurvival,
        ite_eq_left ⟨hg,hF⟩,ite_eq_left ⟨hg,by simp⟩]
      let A := liveProposals T g
      let A' := A.filter (fun t=>∀ e∈F,e∈removeOffer g t)
      by_cases hA : A.Nonempty
      · have hp : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr hA
        let f (t : Offer) := guardedSeedSurvival T F good n (i+1) (removeOffer g t)
        let G (t : Offer) := guardedSeedSurvival T ∅ good n (i+1) (removeOffer g t)
        let c := t4PrefixFloor stay n (i+1)
        have hc := t4PrefixFloor_bounds stay hS n (i+1)
        change stay i*c ≤ (∑ t∈A,f t)/A.card + (1-(∑ t∈A,G t)/A.card)
        have hb t : 0≤f t+1-G t := by
          have h1 := (t4_guardedSeed_bounds T F good n (i+1) (removeOffer g t)).1
          have h2 := (t4_guardedSeed_bounds T ∅ good n (i+1) (removeOffer g t)).2
          change 0≤f t at h1
          change G t≤1 at h2
          linarith
        have hWeight : (A'.card:ℝ)*c ≤ ∑ t∈A,(f t+1-G t) := by
          rw [←show (∑ _t∈A',c)=(A'.card:ℝ)*c by simp]
          refine (Finset.sum_le_sum (fun t ht=>?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun t _ _=>hb t))
          have hi := ih (i+1) (removeOffer g t) (Finset.mem_filter.mp ht).2
          change c≤f t+(1-G t) at hi
          linarith only [hi]
        have hStep' := mul_le_mul_of_nonneg_right (hStep i g hg hF hA) hc.1
        have hEnd : stay i*c ≤ (∑ t∈A,(f t+1-G t))/A.card := by
          apply (le_div_iff₀ hp).mpr
          calc
            _ = (stay i*(A.card:ℝ))*c := by ring
            _ ≤ _ := hStep'.trans hWeight
        refine hEnd.trans_eq ?_
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,sub_div,add_div,div_self hp.ne']
        ring
      · have h : (liveProposals T g).card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
        simp only [h,Nat.cast_zero,div_zero,sub_zero,zero_add]
        exact (t4PrefixFloor_bounds stay hS (n+1) i).2
    · rw [guardedSeedSurvival_failed T F good _ _ _ (fun h=>hg h.1),
        guardedSeedSurvival_failed T ∅ good _ _ _ (fun h=>hg h.1)]
      simpa only [sub_zero,zero_add] using (t4PrefixFloor_bounds stay hS _ _).2

theorem t4_seedHit_card_upper (T : Finset Offer) (F : Finset Edge) (g : Graph) :
    (seedHitChoices T F g).card ≤ ∑ e∈F,(trackingWedges T g e).card := by
  classical
  have h : seedHitChoices T F g = F.biUnion (trackingWedges T g) := by
    ext t
    simp only [seedHitChoices,Finset.mem_filter,touches_iff,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,e,he,hE⟩
      have hL := Finset.mem_filter.mp hl
      exact ⟨e,Finset.mem_toList.mp hE,Finset.mem_filter.mpr ⟨hL.1,hL.2,he⟩⟩
    · rintro ⟨e,he,hE⟩
      have hh := Finset.mem_filter.mp hE
      exact ⟨Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩,e,hh.2.2,Finset.mem_toList.mpr he⟩
  rw [h]
  exact Finset.card_biUnion_le

theorem t4_step_seed_hit_upper (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hseed : ∀ e∈F,e∈g) (hA : (liveProposals T g).Nonempty) (hm : g.toFinset.Nonempty)
    (Y δ : ℝ) (_hY : 0<Y) (hδ : 0≤δ) (hδ1 : δ<1)
    (hcal : ∀ e∈g,(1-δ)*Y≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+δ)*Y) :
    ((seedHitChoices T F g).card:ℝ)/((liveProposals T g).card:ℝ) ≤
      (3*(F.card:ℝ)*((1+δ)/(1-δ)))/(g.toFinset.card:ℝ) := by
  let A := ((liveProposals T g).card:ℝ)
  let m := (g.toFinset.card:ℝ)
  let k := (F.card:ℝ)
  have ha : 0<A := by dsimp [A]; exact_mod_cast Finset.card_pos.mpr hA
  have hm0 : 0<m := by dsimp [m]; exact_mod_cast Finset.card_pos.mpr hm
  have h1 : 0<1-δ := by linarith
  have hLow : m*((1-δ)*Y)≤3*A := by
    change _≤3*((liveProposals T g).card:ℝ)
    rw [←liveProposals_card_via_codegrees]
    calc
      _ = ∑ _∈g.toFinset,((1-δ)*Y) := by simp [m]
      _ ≤ _ := Finset.sum_le_sum (fun e he=>(hcal e (List.mem_toFinset.mp he)).1)
  have hUpper : ((seedHitChoices T F g).card:ℝ) ≤ k*((1+δ)*Y) := by
    have h0 := t4_seedHit_card_upper T F g
    have h0' : ((seedHitChoices T F g).card:ℝ) ≤ ∑ e∈F,((trackingWedges T g e).card:ℝ) := by
      exact_mod_cast h0
    refine h0'.trans ((Finset.sum_le_sum (fun e he=>(hcal e (hseed e he)).2)).trans_eq ?_)
    simp [k]
  have hNon : 0≤k*((1+δ)/(1-δ))/m := by dsimp [k]; positivity
  have hMul := mul_le_mul_of_nonneg_left hLow hNon
  change _ / A ≤ 3*k*((1+δ)/(1-δ))/m
  apply (div_le_iff₀ ha).mpr
  refine hUpper.trans ?_
  calc
    _ = (k*((1+δ)/(1-δ))/m)*(m*((1-δ)*Y)) := by field_simp [hm0.ne',h1.ne']
    _ ≤ (k*((1+δ)/(1-δ))/m)*(3*A) := hMul
    _ = _ := by ring

theorem t4_step_seed_stay_lower (T : Finset Offer) (F : Finset Edge) (g : Graph)
    (hseed : ∀ e∈F,e∈g) (hA : (liveProposals T g).Nonempty) (hm : g.toFinset.Nonempty)
    (Y δ : ℝ) (hY : 0<Y) (hδ : 0≤δ) (hδ1 : δ<1)
    (hcal : ∀ e∈g,(1-δ)*Y≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+δ)*Y) :
    (1-(3*(F.card:ℝ)*((1+δ)/(1-δ)))/(g.toFinset.card:ℝ))*
      ((liveProposals T g).card:ℝ) ≤
      ((liveProposals T g).filter (fun t=>∀ e∈F,e∈removeOffer g t)).card := by
  classical
  let A := liveProposals T g
  let B := seedHitChoices T F g
  let X := A.filter (fun t=>∀ e∈F,e∈removeOffer g t)
  have hBA : B⊆A := Finset.filter_subset _ _
  have hsub : A \ B ⊆ X := by
    intro t ht
    obtain ⟨hT,hB⟩ := Finset.mem_sdiff.mp ht
    refine Finset.mem_filter.mpr ⟨hT,?_⟩
    intro e he
    refine remove_preserves_untouched (hseed e he) (fun h=>hB ?_)
    exact Finset.mem_filter.mpr ⟨hT,touches_iff.mpr ⟨e,h,Finset.mem_toList.mpr he⟩⟩
  have hX : (A.card:ℝ) - (B.card:ℝ) ≤ (X.card:ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hBA] at h
    rw [←Nat.cast_sub (Finset.card_le_card hBA)]
    exact_mod_cast h
  have ha : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hu := (div_le_iff₀ ha).mp (t4_step_seed_hit_upper T F g hseed hA hm Y δ hY hδ hδ1 hcal)
  change _ ≤ (X.card:ℝ)
  change (B.card:ℝ) ≤ _ at hu
  calc
    _ = (A.card:ℝ)-((3*(F.card:ℝ)*((1+δ)/(1-δ)))/(g.toFinset.card:ℝ))*(A.card:ℝ) := by
      change (1-_)*(A.card:ℝ)=_
      ring
    _ ≤ (A.card:ℝ)-(B.card:ℝ) := sub_le_sub_left hu _
    _ ≤ _ := hX

theorem t4_log_one_sub_lower {h : ℝ} (_h0 : 0≤h) (h1 : h<1) :
    -h/(1-h)≤Real.log (1-h) := by
  have hPos : 0<1-h := by linarith
  have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
  rw [Real.log_inv] at hL
  have he : (1-h)⁻¹-1=h/(1-h) := by field_simp [hPos.ne']; ring
  rw [he] at hL
  rw [neg_div]
  linarith only [hL]

theorem t4_fractional_stay_step {u β H α : ℝ} (hu : 0≤u) (hu1 : u<1)
    (hβ : 0≤β) (hH : β*u≤H) (hH1 : H<1) (hα : β/(1-H)≤α) :
    (1-u)^α ≤ 1-β*u := by
  have hβu : β*u<1 := hH.trans_lt hH1
  have ha0 : 0≤α := (div_nonneg hβ (by linarith : 0≤1-H)).trans hα
  have hu0 : 0<1-u := by linarith
  have hh0 : 0<1-β*u := by linarith
  have hL := Real.log_le_sub_one_of_pos hu0
  have hDiv : β/(1-β*u) ≤ β/(1-H) :=
    div_le_div_of_nonneg_left hβ (by linarith) (by linarith)
  have hMul := mul_le_mul_of_nonneg_right (hDiv.trans hα) hu
  rw [div_mul_eq_mul_div] at hMul
  have hLower := t4_log_one_sub_lower (mul_nonneg hβ hu) hβu
  have hNeg : - (β*u)/(1-β*u) = -(β*u/(1-β*u)) := by rw [neg_div]
  rw [hNeg] at hLower
  have hLog : Real.log (1-u)*α ≤ Real.log (1-β*u) := by
    calc
      _ ≤ (-u)*α := mul_le_mul_of_nonneg_right (by linarith) ha0
      _ ≤ -(β*u/(1-β*u)) := by nlinarith only [hMul]
      _ ≤ _ := hLower
  rw [Real.rpow_def_of_pos hu0,←Real.exp_log hh0]
  exact Real.exp_le_exp.mpr hLog

theorem t4PrefixFloor_mass_ratio (m₀ β H α : ℝ) (n i : ℕ)
    (hEnd : 0<m₀-3*((i+n:ℕ):ℝ))
    (hβ : 0≤β) (hH : 3*β/(m₀-3*((i+n:ℕ):ℝ))≤H)
    (hH1 : H<1) (hα : β/(1-H)≤α) :
    ((m₀-3*((i+n:ℕ):ℝ))/(m₀-3*(i:ℝ)))^α ≤
      t4PrefixFloor (fun j=>1-3*β/(m₀-3*(j:ℝ))) n i := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at hEnd ⊢
    rw [div_self hEnd.ne',Real.one_rpow,t4PrefixFloor]
  | succ n ih =>
    let m := m₀-3*(i:ℝ)
    let m' := m₀-3*((i+1:ℕ):ℝ)
    let M := m₀-3*((i+(n+1):ℕ):ℝ)
    have hM : 0<M := hEnd
    have hEq : m'=m-3 := by simp [m',m,Nat.cast_add]; ring
    have hOrder : M≤m' := by simp [M,m',Nat.cast_add]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hm' : 0<m' := hM.trans_le hOrder
    have hm : 0<m := by linarith only [hEq,hm']
    have h3 : 3/m < 1 := (div_lt_one hm).2 (by linarith only [hEq,hm'])
    have h0 : 0≤3/m := by positivity
    have hU : β*(3/m)≤H := by
      rw [←mul_div_assoc,mul_comm β (3:ℝ)]
      exact (div_le_div_of_nonneg_left (by positivity) hM (hOrder.trans (by linarith only [hEq]))).trans hH
    have hStep := t4_fractional_stay_step h0 h3 hβ hU hH1 hα
    have hStep' : (m'/m)^α ≤ 1-3*β/m := by
      rw [hEq,show (m-3)/m=1-3/m by field_simp [hm.ne']]
      rw [show 3*β/m=β*(3/m) by ring]
      exact hStep
    have hInd := ih (i+1)
      (by simpa only [show i+1+n=i+(n+1) by omega] using hEnd)
      (by simpa only [show i+1+n=i+(n+1) by omega] using hH)
    rw [show i+1+n=i+(n+1) by omega] at hInd
    change (M/m')^α ≤ _ at hInd
    have hInner : 0≤(M/m')^α := by positivity
    have hOuter : 0≤1-3*β/m := (Real.rpow_nonneg (by positivity) _).trans hStep'
    rw [t4PrefixFloor]
    change (M/m)^α ≤ (1-3*β/m)*_
    rw [show M/m=(m'/m)*(M/m') by field_simp [hm.ne',hm'.ne'],
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul hStep' hInd hInner hOuter

end
end JSP960.BookPrivateCavity.SameM

