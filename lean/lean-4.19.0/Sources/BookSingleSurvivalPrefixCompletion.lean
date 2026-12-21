module

public import BookSingleSurvivalPrefixPair
public import BookSingleSurvivalMarkedInvariance
@[expose] public section

/-! # Complete genuinely marked witnesses over all unmarked tips -/
namespace JSP960.BookSingleSurvival.PrefixCompletion
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open PrefixExpectation AnnealFixed SeedAndAncestors MarkedCover MarkedReplay OffPathEnvelope WitnessMass
open scoped BigOperators
set_option maxHeartbeats 2000000
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

abbrev OrderedMarks (J : Type*) := Tags J × Tags J

def markedTips {J : Type*} [DecidableEq J] (x : OrderedMarks J) : Finset J := {x.1.2,x.2.2}

theorem markedTips_subset {J : Type*} [DecidableEq J] (B : Finset J) (x : OrderedMarks J) :
    markedTips x ⊆ B ↔ x.1.2 ∈ B ∧ x.2.2 ∈ B := by
  simp [markedTips,Finset.insert_subset_iff]

def inAmbient {J : Type*} (B : Finset J) (x : OrderedMarks {j // j ∈ B}) :
    OrderedMarks J := ((x.1.1,x.1.2.1),(x.2.1,x.2.2.1))

def ambientEquiv {J : Type*} [DecidableEq J] (B : Finset J) :
    OrderedMarks {j // j ∈ B} ≃ {x : OrderedMarks J // markedTips x ⊆ B} where
  toFun x := ⟨inAmbient B x,(markedTips_subset _ _).2 ⟨x.1.2.2,x.2.2.2⟩⟩
  invFun x := ((x.1.1.1,⟨x.1.1.2,((markedTips_subset _ _).1 x.2).1⟩),
    (x.1.2.1,⟨x.1.2.2,((markedTips_subset _ _).1 x.2).2⟩))
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

theorem sum_marked_ambient {J : Type*} [DecidableEq J] [Fintype J]
    (B : Finset J) (f : OrderedMarks J → ℝ) :
    (∑ x : OrderedMarks {j // j ∈ B}, f (inAmbient B x)) =
    ∑ x : OrderedMarks J, if markedTips x ⊆ B then f x else 0 := by
  classical
  rw [←Finset.sum_filter]
  calc
    _ = ∑ x : {x : OrderedMarks J // markedTips x ⊆ B}, f x.1 :=
      Fintype.sum_equiv (ambientEquiv B) _ _ (fun _ => rfl)
    _ = _ := (Finset.sum_subtype
      (Finset.univ.filter (fun x : OrderedMarks J => markedTips x ⊆ B))
      (fun x => by simp) f).symm

theorem risk_nonneg {J : Type*} [DecidableEq J]
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ)
    (inj : Function.Injective tip) (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (x : OrderedMarks J) (H : Graph) (d n B : ℕ) {D : ℝ} (hD : 0 < D) :
    0 ≤ PairScore.markedRisk u v huv tip inj away x.1 x.2 H d n B D := by
  classical
  have ht := AnnealedBudget.timeBudget_nonneg hD
  have hs := scale_pos hD.le
  unfold PairScore.markedRisk PairScore.clockCoef coeff
  positivity

theorem complete_filtered_risk {J : Type*} [DecidableEq J] [Fintype J]
    (V : Finset J) (k : ℕ) (Cap : ℝ) (hV : (V.card:ℝ) ≤ Cap)
    (score : OrderedMarks J → ℝ) (hn : ∀ x, 0 ≤ score x) :
    (∑ C ∈ V.powersetCard k, ∑ x : OrderedMarks J, if markedTips x ⊆ C then score x else 0) ≤
    ∑ x : OrderedMarks J, if markedTips x ⊆ V then
      (Cap^(k-(markedTips x).card)/((k-(markedTips x).card).factorial:ℝ)) * score x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [←Finset.sum_filter]
  change (∑ _ ∈ MarkedAverage.completeBooks V (markedTips x) k, score x) ≤ _
  by_cases h : markedTips x ⊆ V
  · rw [ite_eq_left h, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (MarkedAverage.completion_count_real V (markedTips x) k hV) (hn x)
  · have hempty : MarkedAverage.completeBooks V (markedTips x) k = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hc
      exact h ((Finset.mem_filter.mp hc).2.trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hc).1).1)
    rw [hempty,Finset.sum_empty,ite_eq_right h]

/-- No enumeration or clock events from distinct completed full
books are identified. Only the fixed physical upper score associated
with the same two marked tip labels is identified. -/
theorem complete_ambient_risk {J : Type*} [DecidableEq J] [Fintype J]
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ)
    (inj : Function.Injective tip) (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (V : Finset J) (k : ℕ) (H : Graph) (d n B : ℕ) {Cap D : ℝ}
    (hD : 0 < D) (hV : (V.card:ℝ) ≤ Cap) :
    (∑ C ∈ V.powersetCard k,
      ∑ x : OrderedMarks {j // j ∈ C},
        PairScore.markedRisk u v huv (fun j : {j // j ∈ C} => tip j.1)
          (inj.comp Subtype.val_injective) (fun j => away j.1) x.1 x.2 H d n B D) ≤
    ∑ x : OrderedMarks J, if markedTips x ⊆ V then
      (Cap^(k-(markedTips x).card)/((k-(markedTips x).card).factorial:ℝ)) *
        PairScore.markedRisk u v huv tip inj away x.1 x.2 H d n B D else 0 := by
  classical
  let score (x : OrderedMarks J) := PairScore.markedRisk u v huv tip inj away x.1 x.2 H d n B D
  have hx (C : Finset J) (x : OrderedMarks {j // j ∈ C}) :
      PairScore.markedRisk u v huv (fun j : {j // j ∈ C} => tip j.1)
        (inj.comp Subtype.val_injective) (fun j => away j.1) x.1 x.2 H d n B D =
      score (inAmbient C x) :=
    MarkedInvariance.two_tips_determine_marked_risk u v huv
      (fun j : {j // j ∈ C} => tip j.1) tip (inj.comp Subtype.val_injective) inj
      (fun j => away j.1) away x.1 x.2 (inAmbient C x).1 (inAmbient C x).2
      rfl rfl H d n B D
  have hC (C : Finset J) :
      (∑ x : OrderedMarks {j // j ∈ C},
        PairScore.markedRisk u v huv (fun j : {j // j ∈ C} => tip j.1)
          (inj.comp Subtype.val_injective) (fun j => away j.1) x.1 x.2 H d n B D) =
        ∑ x : OrderedMarks J, if markedTips x ⊆ C then score x else 0 := by
    calc
      _ = ∑ x : OrderedMarks {j // j ∈ C}, score (inAmbient C x) :=
        Finset.sum_congr rfl (fun x _ => hx C x)
      _ = _ := sum_marked_ambient C score
  calc
    _ = ∑ C ∈ V.powersetCard k, ∑ x : OrderedMarks J,
        if markedTips x ⊆ C then score x else 0 := Finset.sum_congr rfl (fun C _ => hC C)
    _ ≤ _ := complete_filtered_risk V k Cap hV score
      (fun x => risk_nonneg u v huv tip inj away x H d n B hD)

/-- A stopped prefix compares actual scores only on allowed final hosts. -/
theorem prefix_mono_good (T : Finset Offer) (good : ℕ → Graph → Prop)
    (q w : Graph → ℝ) (steps i : ℕ) (g : Graph)
    (h : ∀ G, good (i+steps) G → q G ≤ w G) :
    prefixValue T good q steps i g ≤ prefixValue T good w steps i g := by
  induction steps generalizing i g with
  | zero =>
    simp only [prefixValue,guardedQueryMass,Nat.add_zero] at *
    split
    · rename_i hg
      exact h g hg.1
    · exact le_rfl
  | succ k ih =>
    simp only [prefixValue,guardedQueryMass]
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun a _ => ih (i+1) (removeOffer g a) (by
        intro G hg
        exact h G (by convert hg using 1; omega)))
    · exact le_rfl

theorem prefix_const_mul (T : Finset Offer) (good : ℕ → Graph → Prop)
    (C : ℝ) (q : Graph → ℝ) (steps i : ℕ) (g : Graph) :
    prefixValue T good (fun G => C*q G) steps i g =
      C*prefixValue T good q steps i g := by
  induction steps generalizing i g with
  | zero => unfold prefixValue guardedQueryMass; split <;> simp
  | succ n ih =>
    simp only [prefixValue,guardedQueryMass]
    split
    · rw [←mul_div_assoc,Finset.mul_sum]
      apply congrArg (fun q : ℝ => q / _) (Finset.sum_congr rfl (fun a _ => ih (i+1) (removeOffer g a)))
    · ring

def availableTips {J : Type*} [Fintype J] [DecidableEq J]
    (u v : ℕ) (tip : J → ℕ) (H : Graph) : Finset J :=
  Finset.univ.filter (fun j => tipSpokes u v (tip j) ⊆ H.toFinset)

theorem available_iff_seed {J : Type*} [Fintype J] [DecidableEq J]
    (u v : ℕ) (tip : J → ℕ) (M : Finset J) (H : Graph) :
    M ⊆ availableTips u v tip H ↔ markedSeed u v tip M ⊆ H.toFinset := by
  constructor
  · intro h e he
    obtain ⟨j,hj,hh⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp (h hj)).2 hh
  · intro h j hj
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ j,fun e he => h (Finset.mem_biUnion.mpr ⟨j,hj,he⟩)⟩

def completedRisk {J : Type*} [Fintype J] [DecidableEq J]
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ)
    (inj : Function.Injective tip) (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (k : ℕ) (H : Graph) (d n B : ℕ) (D : ℝ) : ℝ :=
  ∑ C ∈ (availableTips u v tip H).powersetCard k,
      ∑ x : OrderedMarks {j // j ∈ C},
        PairScore.markedRisk u v huv (fun j : {j // j ∈ C} => tip j.1)
          (inj.comp Subtype.val_injective) (fun j => away j.1) x.1 x.2 H d n B D

def longBudget (D : ℝ) (K d : ℕ) : ℝ :=
  2 * ((scale D)^3/((3:ℝ)/4)^2) * (scale D)^(4*K) / (2:ℝ)^d

def baseBudget (D : ℝ) : ℝ := ((64:ℝ)/((3:ℝ)/4)^2 * (scale D)^27 + 16) + 1

/-- Annealed risk summed over all completions at one pair of anchors.
The host can be conditioned on any prefix-good event supporting
the common capacity and the small-positive-query bound. -/
theorem completed_risk_prefix
    {J : Type*} [Fintype J] [DecidableEq J]
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ)
    (inj : Function.Injective tip) (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (k d n B K : ℕ) (T : Finset Offer) (good : ℕ → Graph → Prop)
    (steps i : ℕ) (g : Graph) (Cap D p S : ℝ)
    (hCap : 0 ≤ Cap) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S) (hDcal : D = (n:ℝ)*p^2)
    (hB : (B:ℝ) ≤ (K:ℝ)*D) (hTail : longBudget D K d ≤ p)
    (hV : ∀ H, good (i+steps) H → ((availableTips u v tip H).card:ℝ) ≤ Cap)
    (hSpread : ∀ F : Finset Edge, F.card ≤ 6*d+5 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card) :
    prefixValue T good (fun H => completedRisk u v huv tip inj away k H d n B D)
      steps i g ≤ ∑ x : OrderedMarks J,
        (Cap^(k-(markedTips x).card)/((k-(markedTips x).card).factorial:ℝ)) *
          (baseBudget D * S * p^(2*(markedTips x).card+1)) := by
  classical
  let mulC (x : OrderedMarks J) := Cap^(k-(markedTips x).card)/((k-(markedTips x).card).factorial:ℝ)
  let mscore (x : OrderedMarks J) (H : Graph) : ℝ :=
    if markedSeed u v tip (markedTips x) ⊆ H.toFinset
      then PairScore.markedRisk u v huv tip inj away x.1 x.2 H d n B D else 0
  have hInit : prefixValue T good (fun H => completedRisk u v huv tip inj away k H d n B D) steps i g ≤
      prefixValue T good (fun H => ∑ x : OrderedMarks J, mulC x * mscore x H) steps i g := by
    apply prefix_mono_good
    intro H hg
    refine (complete_ambient_risk u v huv tip inj away _ k H d n B hD (hV H hg)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    have hh := available_iff_seed u v tip (markedTips x) H
    dsimp only [mscore,mulC]
    by_cases h : markedTips x ⊆ availableTips u v tip H
    · rw [ite_eq_left h,ite_eq_left (hh.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (hh.mpr h')),mul_zero]
  refine hInit.trans ?_
  rw [prefix_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [prefix_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold mulC; positivity)
  have hM : (markedTips x).card ≤ 2 := by
    unfold markedTips
    simpa only [Finset.card_singleton] using Finset.card_insert_le x.1.2 ({x.2.2} : Finset J)
  have hSC := markedSeed_card u v huv tip inj away (markedTips x)
  have hh := PrefixPair.marked_pair_prefix_risk u v huv tip inj away x.1 x.2
    d n B K T good steps i g D p S hD hp hS hDcal hB
    (fun F hF => hSpread F (by
      change F.card ≤ (markedSeed u v tip (markedTips x)).card+6*d+1 at hF
      omega))
  change prefixValue T good (mscore x) steps i g ≤
      (((64:ℝ)/((3:ℝ)/4)^2)*(scale D)^27+16)*S*p^(2*(markedTips x).card+1) +
      longBudget D K d * S * p^(2*(markedTips x).card) at hh
  refine hh.trans ?_
  have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTail hS)
    (show 0 ≤ p^(2*(markedTips x).card) by positivity)
  exact (add_le_add_right hL _).trans_eq (by unfold baseBudget; rw [pow_succ]; ring)


theorem card_markedTips {J : Type*} [DecidableEq J] (x : OrderedMarks J) :
    (markedTips x).card = if x.1.2=x.2.2 then 1 else 2 := by
  by_cases h : x.1.2=x.2.2
  · simp [markedTips,h]
  · rw [ite_eq_right h]
    exact Finset.card_pair h

theorem sum_mark_card {J : Type*} [DecidableEq J] [Fintype J]
    (r : ℕ) (hr : Fintype.card J ≤ r) (f : ℕ → ℝ) (h1 : 0 ≤ f 1) (h2 : 0 ≤ f 2) :
    (∑ x : OrderedMarks J, f (markedTips x).card) ≤
      (4*(r:ℝ)) * f 1 + (4*(r:ℝ)^2) * f 2 := by
  classical
  let P : Finset (OrderedMarks J) := Finset.univ.filter (fun x => x.1.2=x.2.2)
  let Q : Finset (OrderedMarks J) := Finset.univ.filter (fun x => x.1.2≠x.2.2)
  have hP : P.card ≤ 4*r := by
    have hh : Set.InjOn (fun x : OrderedMarks J => ((x.1.1,x.2.1),x.1.2) : _ → (Bool × Bool) × J) ↑P := by
      rintro ⟨⟨c,a⟩,⟨c',b⟩⟩ hx ⟨⟨d,a'⟩,⟨d',b'⟩⟩ hy he
      have eh := (Finset.mem_filter.mp hx).2
      have eh' := (Finset.mem_filter.mp hy).2
      change a=b at eh
      change a'=b' at eh'
      change ((c,c'),a) = ((d,d'),a') at he
      simp only [Prod.mk.injEq] at he ⊢
      exact ⟨⟨he.1.1,he.2⟩,⟨he.1.2,eh.symm.trans (he.2.trans eh')⟩⟩
    have hf := Finset.card_le_card_of_injOn _ (fun x _ => Finset.mem_univ (((x.1.1,x.2.1),x.1.2))) hh
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_prod] at hf
    calc
      P.card ≤ (4:ℕ)*Fintype.card J := by simpa using hf
      _ ≤ 4*r := Nat.mul_le_mul_left _ hr
  have hQ : Q.card ≤ 4*r^2 := by
    have hh := Finset.card_filter_le (s:=(Finset.univ : Finset (OrderedMarks J))) (fun x => x.1.2≠x.2.2)
    rw [Finset.card_univ] at hh
    have hbb : Fintype.card (OrderedMarks J) = (2*Fintype.card J)*(2*Fintype.card J) := by
      unfold OrderedMarks Tags
      simp only [Fintype.card_prod,Fintype.card_bool]
    calc
      Q.card ≤ (2*Fintype.card J)*(2*Fintype.card J) := hh.trans_eq hbb
      _ ≤ (2*r)*(2*r) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hr)
      _ = 4*r^2 := by ring
  have heq : (∑ x : OrderedMarks J, f (markedTips x).card) = (P.card:ℝ)*f 1+(Q.card:ℝ)*f 2 := by
    rw [←nsmul_eq_mul,←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_const]
    change _ = (∑ _ ∈ P,f 1)+(∑ _ ∈ Q,f 2)
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [card_markedTips]
    by_cases h : x.1.2=x.2.2 <;> simp [h]
  rw [heq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) h1)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) h2)

/-- One anchored book population. Keeping the cap independent of D
allows relative prefix codegree tracking rather than an exact ceiling. -/
theorem completed_book_budget {J : Type*} [DecidableEq J] [Fintype J]
    (n k : ℕ) (hk : 2 ≤ k) (hJ : Fintype.card J ≤ n)
    (D Cap p S C R : ℝ) (hD : 0 ≤ D) (hCap : 0 ≤ Cap)
    (hp : 0 ≤ p) (hS : 0 ≤ S) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hCal : D = (n:ℝ)*p^2)
    (hPow : ∀ m ∈ ({1,2} : Finset ℕ), Cap^(k-m) ≤ R*D^(k-m)) :
    (∑ x : OrderedMarks J,
        (Cap^(k-(markedTips x).card)/((k-(markedTips x).card).factorial:ℝ)) *
          (C*S*p^(2*(markedTips x).card+1))) ≤
      (D^k/(k.factorial:ℝ)) * (8*R*C*S*p*(k:ℝ)^2) := by
  classical
  let f (m : ℕ) := (Cap^(k-m)/((k-m).factorial:ℝ))*(C*S*p^(2*m+1))
  have hN (m : ℕ) : 0 ≤ f m := by unfold f; positivity
  have hh := sum_mark_card (J:=J) n hJ f (hN 1) (hN 2)
  refine hh.trans ?_
  have htrans (m : ℕ) (hm : m ∈ ({1,2} : Finset ℕ)) :
      f m ≤ R*(D^(k-m)/((k-m).factorial:ℝ))*(C*S*p^(2*m+1)) := by
    unfold f
    rw [←mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hPow m hm) (by positivity)) (by positivity)
  have hf (m : ℕ) : 0 ≤ (D^(k-m)/((k-m).factorial:ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (htrans 1 (by simp)) (show 0 ≤ 4*(n:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (htrans 2 (by simp)) (show 0 ≤ 4*(n:ℝ)^2 by positivity)
  refine (add_le_add h1 h2).trans ?_
  have hm (m : ℕ) (hmk : m ≤ k) :
      ((n:ℝ)^m)*(R*(D^(k-m)/((k-m).factorial:ℝ))*(C*S*p^(2*m+1))) ≤
      (D^k/(k.factorial:ℝ))*(R*C*S*p*(k:ℝ)^m) := by
    have hcon : (n:ℝ)^m*p^(2*m+1) = p*D^m := by
      rw [hCal,pow_add p,pow_mul p,mul_pow,pow_one]
      ring
    have hpow : D^m*D^(k-m)=D^k := by rw [←pow_add,Nat.add_sub_of_le hmk]
    have he : ((n:ℝ)^m)*(R*(D^(k-m)/((k-m).factorial:ℝ))*(C*S*p^(2*m+1))) =
      (D^k/(k.factorial:ℝ))*(R*C*S*p*((k.factorial:ℝ)/((k-m).factorial:ℝ))) := by
      rw [←hpow]
      calc
        _ = (n^m*p^(2*m+1))*(R*C*S*(D^(k-m)/((k-m).factorial:ℝ))) := by ring
        _ = _ := by rw [hcon]; field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (factorial_completion_ratio k m hmk) (by positivity))
      (by positivity)
  have hh1 := mul_le_mul_of_nonneg_left (hm 1 (by omega)) (by norm_num : 0 ≤ (4:ℝ))
  have hh2 := mul_le_mul_of_nonneg_left (hm 2 hk) (by norm_num : 0 ≤ (4:ℝ))
  have hh1' : (4*(n:ℝ))*(R*(D^(k-1)/((k-1).factorial:ℝ))*(C*S*p^(2*(1:ℕ)+1)))
      ≤ (D^k/(k.factorial:ℝ))*(4*R*C*S*p*(k:ℝ)) := by
    convert hh1 using 1 <;> ring
  have hh2' : (4*(n:ℝ)^2)*(R*(D^(k-2)/((k-2).factorial:ℝ))*(C*S*p^(2*(2:ℕ)+1)))
      ≤ (D^k/(k.factorial:ℝ))*(4*R*C*S*p*(k:ℝ)^2) := by
    convert hh2 using 1 <;> ring
  have hkk : (k:ℝ) ≤ (k:ℝ)^2 := by
    have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1≤k)
    nlinarith
  have hr0 : 0 ≤ (D^k/(k.factorial:ℝ))*(4*R*C*S*p) := by positivity
  have hsum := add_le_add (hh1'.trans (by
    have := mul_le_mul_of_nonneg_left hkk hr0
    convert this using 1; ring)) hh2'
  exact hsum.trans_eq (by ring)


end
end JSP960.BookSingleSurvival.PrefixCompletion

