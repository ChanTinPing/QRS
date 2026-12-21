module

public import CriticalQueryActualLateCountDriftBounds
@[expose] public section

/-! Deterministic one-sided reflection for the actual count reference.
In particular the accumulated worst negative drift is NOT added to width. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def literalReferenceMeanSum (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1) :
    List (IntegerAction W)→ℝ
  | []=>0
  | _::h=>literalReferenceMeanSum W C r p hp hp1 h+literalReferenceMeanIncrement W C r p hp hp1 h

def literalReferenceNoise (W C r : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W)) : ℝ :=
  ordinalCountNet h-literalReferenceMeanSum W C r p hp hp1 h

theorem literal_reference_good_list_invariants {W : ℕ} (C : ℕ)
    (h : List (IntegerAction W)) (hh : ordinalCountListGood C h) :
    (∀ k,some k∈h→k.val≤C) ∧
      ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h) := by
  induction h with
  | nil => simp [ordinalCountListGood,ordinalQueueSuffix,ordinalFromCounts,ordinalPopCount]
  | cons a h ih =>
    have H := ih hh.1
    cases a with
    | none =>
      refine ⟨?_,actual_ordinal_queue_suffix_step _ _ _ none H.2 hh.2⟩
      intro k hk
      exact H.1 k (by simpa only [List.mem_cons,Option.some_ne_none,false_or] using hk)
    | some m =>
      refine ⟨?_,actual_ordinal_queue_suffix_step _ _ _ (some m) H.2 hh.2⟩
      intro k hk
      rcases List.mem_cons.mp hk with he|he
      · cases Option.some.inj he
        exact hh.2.2
      · exact H.1 k he

theorem literal_reference_mean_sum_suffix_bounds {W : ℕ} (C r K M : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (hW : C≤W+2) (hBudget : K*(C+1)≤r)
    (δ t : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) (h s : List (IntegerAction W))
    (hs : s<:+h) (hGood : ordinalCountListGood C h) (hLen : h.length≤K) :
    let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C);
    let j := (h.length-s.length:ℕ);
    -(j:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+E)≤
      literalReferenceMeanSum W C r p hp hp1 h-literalReferenceMeanSum W C r p hp hp1 s ∧
    literalReferenceMeanSum W C r p hp hp1 h-literalReferenceMeanSum W C r p hp hp1 s≤
      literalReferenceUpperPotential M δ (ordinalPopCount h)-
        literalReferenceUpperPotential M δ (ordinalPopCount s)+(j:ℝ)*E := by
  obtain ⟨a,rfl⟩:=hs
  let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
  let B := δ+((K*(C+1):ℕ):ℝ)*p+E
  let D := literalReferenceMeanSum W C r p hp hp1
  let U := fun h : List (IntegerAction W)=> literalReferenceUpperPotential M δ (ordinalPopCount h)
  change -(((a++s).length-s.length:ℕ):ℝ)*B ≤ D (a++s)-D s ∧
    D (a++s)-D s≤U (a++s)-U s+(((a++s).length-s.length:ℕ):ℝ)*E
  simp only [List.length_append,Nat.add_sub_cancel] at *
  induction a with
  | nil => simp
  | cons k a ih =>
    have hLen' : (a++s).length≤K := by
      simp only [List.length_append,List.length_cons] at hLen ⊢
      omega
    have hGood' : ordinalCountListGood C (a++s) := hGood.1
    have hAct : ordinalCountActionGood (ordinalFromCounts (a++s)) C k := hGood.2
    have hInv := literal_reference_good_list_invariants C (a++s) hGood'
    have hKnown := ((ordinal_known_at_most_count_cap C (a++s) hInv.1).trans
      (Nat.mul_le_mul_right (C+1) hLen')).trans hBudget
    obtain ⟨hL,hR⟩:=literal_reference_step_mean_bounds W C r K M p hp hp1 (a++s) k hAct hLen' hW
      hInv.1 hKnown hInv.2 δ t hδ ht hCrit hM
    obtain ⟨hLow,hUp⟩:=ih hGood' (by simpa only [List.length_append] using hLen')
    change -B≤literalReferenceMeanIncrement W C r p hp hp1 (a++s) at hL
    change literalReferenceMeanIncrement W C r p hp hp1 (a++s)≤U (k::(a++s))-U (a++s)+E at hR
    simp only [List.cons_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    change -((a.length:ℝ)+1)*B≤D (a++s)+literalReferenceMeanIncrement W C r p hp hp1 (a++s)-D s ∧
       D (a++s)+literalReferenceMeanIncrement W C r p hp hp1 (a++s)-D s≤
          U (k::(a++s))-U s+((a.length:ℝ)+1)*E
    constructor <;> linarith only [hLow,hUp,hL,hR]

theorem literal_reference_reflected_late_width_roots {W : ℕ} (C r K M : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (hW : C≤W+2) (hBudget : K*(C+1)≤r)
    (δ t Z : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) (h : List (IntegerAction W))
    (hGood : ordinalCountListGood C h) (hLen : h.length≤K)
    (hNoise : ∀ s,s<:+h→|literalReferenceNoise W C r p hp hp1 s|≤Z) :
    let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
    ((ordinalFromCounts h).queue.length:ℝ) ≤ 1+2*Z+(M:ℝ)*δ+(K:ℝ)*E ∧
      (ordinalCountRestarts h:ℝ) ≤ 1+Z+(K:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+E) := by
  let D := literalReferenceMeanSum W C r p hp hp1
  let U := fun h : List (IntegerAction W)=> literalReferenceUpperPotential M δ (ordinalPopCount h)
  let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
  let B := δ+((K*(C+1):ℕ):ℝ)*p+E
  have hE : 0≤E := by dsimp [E]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hUp (a : List (IntegerAction W)) : 0≤U a ∧ U a≤(M:ℝ)*δ := by
    constructor
    · dsimp [U,literalReferenceUpperPotential]; positivity
    · apply mul_le_mul_of_nonneg_right _ hδ
      exact_mod_cast min_le_right (ordinalPopCount a) M
  change ((ordinalFromCounts h).queue.length:ℝ)≤1+2*Z+(M:ℝ)*δ+(K:ℝ)*E ∧
    (ordinalCountRestarts h:ℝ)≤1+Z+(K:ℝ)*B
  constructor
  · obtain ⟨s,hs,hw⟩:=ordinal_count_width_last_restart C h hGood
    have hx := (literal_reference_mean_sum_suffix_bounds C r K M p hp hp1 hW hBudget δ t hδ ht hCrit
      hM h s hs hGood hLen).2
    have hZp := (abs_le.mp (hNoise h (List.suffix_refl h))).2
    have hZm := (abs_le.mp (hNoise s hs)).1
    change ordinalCountNet h-D h≤Z at hZp
    change -Z≤ordinalCountNet s-D s at hZm
    have hL : (((h.length-s.length:ℕ):ℝ))≤(K:ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans hLen
    change (D h-D s)≤U h-U s+(((h.length-s.length:ℕ):ℝ))*E at hx
    linarith only [hw,hx,hZp,hZm,(hUp h).2,(hUp s).1,mul_le_mul_of_nonneg_right hL hE]
  · obtain ⟨s,hs,hr⟩:=ordinal_count_restart_last_negative_prefix C h hGood
    have hSuffixGood : ∀ a b : List (IntegerAction W),
        ordinalCountListGood C (a++b) → ordinalCountListGood C b := by
      intro a
      induction a with
      | nil => exact fun _ h=>h
      | cons _ _ ih => exact fun _ h=>ih _ h.1
    have hGS : ordinalCountListGood C s := by
      obtain ⟨a,ha⟩ := hs
      exact hSuffixGood a s (ha.symm ▸ hGood)
    have hSL := (List.IsSuffix.length_le hs).trans hLen
    have hBias := (literal_reference_mean_sum_suffix_bounds C r K M p hp hp1 hW hBudget δ t hδ ht hCrit
      hM s [] List.nil_suffix hGS hSL).1
    have hZ := (abs_le.mp (hNoise s hs)).1
    change -Z≤ordinalCountNet s-D s at hZ
    change -(((s.length-0:ℕ):ℝ))*B≤D s-D [] at hBias
    simp only [Nat.sub_zero,show D []=0 by rfl,sub_zero] at hBias
    have hSL' : (s.length:ℝ)≤(K:ℝ) := by exact_mod_cast hSL
    linarith only [hBias,hZ,hr,mul_le_mul_of_nonneg_right hSL' hB]

#print axioms literal_reference_reflected_late_width_roots
end
end JSP960.CriticalQuery.FixedSample
