module

public import CriticalQueryFixedSampleKL
public import CriticalQueryPredictableHellinger
@[expose] public section

/-!
# Ordered true query bits are exactly a sequential finite Bernoulli kernel.
A whole sample is drawn once. Only the indexed query labels are observed;
the conditional rate changes with the remaining positive quota.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
variable {V : Type*} [DecidableEq V]
noncomputable section

def readBits : (xs : List V) → Finset V → Path Bool xs.length
  | [], _ => PUnit.unit
  | x::xs, S => (decide (x ∈ S), readBits xs (S.erase x))

def bitsMass (U : Finset V) (k : ℕ) (xs : List V) (w : Path Bool xs.length) : ℝ := by
  classical
  exact sliceMean U k (fun S => if readBits xs S = w then 1 else 0)

def bitsLaw (U : Finset V) (k : ℕ) (xs : List V) (hk : k ≤ U.card) :
    FiniteLaw (Path Bool xs.length) where
  mass := bitsMass U k xs
  nonneg w := by
    classical
    unfold bitsMass sliceMean
    apply div_nonneg _ (by positivity)
    exact sum_nonneg (fun S _ => by split <;> positivity)
  total := by
    classical
    simp only [bitsMass,sliceMean,← sum_div]
    rw [sum_comm]
    have he (S : Finset V) :
        (∑ w : Path Bool xs.length, if readBits xs S = w then (1:ℝ) else 0) = 1 :=
      by simp [eq_comm]
    simpa only [he,sliceMean] using sliceMean_one U k hk

def bern (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : FiniteLaw Bool where
  mass b := if b then q else 1-q
  nonneg b := by cases b <;> simp [h0,h1]
  total := by simp [Fintype.sum_bool]

/-- Residual population on a head observation; one positive bit, or zero. -/
def yesOf (x : V) (b : Bool) : Finset V := if b then {x} else ∅

theorem batch_head_bits (U : Finset V) (k : ℕ) (x : V) (xs : List V)
    (hx : x ∈ U) (hk : k ≤ U.card) (b : Bool)
    (hky : (yesOf x b).card ≤ k)
    (hrem : k - (yesOf x b).card ≤ (U.erase x).card) (w : Path Bool xs.length) :
    bitsMass U k (x::xs) (b,w) =
      (((U.erase x).powersetCard (k-(yesOf x b).card)).card : ℝ) /
        (U.powersetCard k).card * bitsMass (U.erase x) (k-(yesOf x b).card) xs w := by
  classical
  have hU : U \ {x} = U.erase x := by ext z; simp [and_comm]
  have hB : yesOf x b ⊆ {x} := by cases b <;> simp [yesOf]
  have H := sliceMean_batch U {x} (yesOf x b) k (singleton_subset_iff.mpr hx) hB hky hk
    (by simpa only [hU] using hrem) (fun T => if readBits xs T = w then (1 : ℝ) else 0)
  simp only [hU] at H
  change sliceMean U k (fun S => if readBits (x::xs) S = (b,w) then 1 else 0) = _
  rw [bitsMass,← H]
  unfold sliceMean
  congr 1
  apply sum_congr rfl
  intro S _
  have hS : S \ {x} = S.erase x := by ext z; simp [and_comm]
  have hHit : S ∩ {x} = {x} ↔ x ∈ S := by rw [inter_eq_right, singleton_subset_iff]
  have hMiss : S ∩ {x} = ∅ ↔ x ∉ S := by
    constructor
    · intro hn hh
      have a : x ∈ S ∩ {x} := mem_inter.mpr ⟨hh,mem_singleton_self x⟩
      rw [hn] at a
      exact not_mem_empty _ a
    · intro hn
      apply eq_empty_iff_forall_not_mem.mpr
      intro y hy
      have hxy : y = x := mem_singleton.mp (mem_inter.mp hy).2
      subst y
      exact hn (mem_inter.mp hy).1
  have hpair : readBits (x::xs) S = (b,w) ↔
      decide (x ∈ S) = b ∧ readBits xs (S.erase x) = w := by
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  have hem : (∅ : Finset V) ≠ {x} := by
    intro he
    have hm := mem_singleton_self x
    rw [← he] at hm
    exact not_mem_empty _ hm
  simp only [hpair,hS]
  cases b <;> by_cases hxS : x ∈ S <;> simp [yesOf,hHit,hMiss,hxS,hem]

/-- Reset-free existential comparison recognizes the actual vector kernel's
two branch masses, even when one branch is impossible. A boundary branch has
mass zero and cannot leak reference probability into the true experiment. -/
theorem bits_head_weight (U : Finset V) (k : ℕ) (x : V) (hx : x ∈ U)
    (hk : k ≤ U.card) (b : Bool) :
    sliceMean U k (fun S => if S ∩ {x} = yesOf x b then (1:ℝ) else 0) =
      if b then (k : ℝ)/U.card else 1-(k : ℝ)/U.card := by
  classical
  have hHit (S : Finset V) : S ∩ {x} = {x} ↔ x ∈ S := by rw [inter_eq_right,singleton_subset_iff]
  have hMiss (S : Finset V) : S ∩ {x} = ∅ ↔ x ∉ S := by
    constructor
    · intro hn hh
      have a : x ∈ S ∩ {x} := mem_inter.mpr ⟨hh,mem_singleton_self x⟩
      rw [hn] at a
      exact not_mem_empty _ a
    · intro hn
      apply eq_empty_iff_forall_not_mem.mpr
      intro y hy
      have hxy : y = x := mem_singleton.mp (mem_inter.mp hy).2
      subst y
      exact hn (mem_inter.mp hy).1
  cases b with
  | true =>
    simp only [yesOf,if_true,hHit]
    exact one_label U k x hx hk
  | false =>
    simp only [yesOf,Bool.false_eq_true,if_false,hMiss]
    have he (S : Finset V) : (if x ∉ S then (1 : ℝ) else 0) = 1-indicator S x := by
      by_cases h : x ∈ S <;> simp [indicator,h]
    rw [show (fun S : Finset V => if x ∉ S then (1 : ℝ) else 0) = _ from funext he,
      sliceMean_sub,sliceMean_one _ _ hk,one_label U k x hx hk]


def tailBits (U : Finset V) (k : ℕ) (x : V) (xs : List V) (b : Bool) :
    FiniteLaw (Path Bool xs.length) :=
  if h : k-(yesOf x b).card ≤ (U.erase x).card then
    bitsLaw (U.erase x) (k-(yesOf x b).card) xs h
  else pathLaw (fun _ => bern 0 (by norm_num) (by norm_num)) [] xs.length

/-- The real ordered-vector law equals the literal query-ledger transition
followed by one fresh uniform residual slice. The representation has no
statistical approximation, including degenerate all-positive/all-negative head bits. -/
theorem bitsLaw_cons (U : Finset V) (k : ℕ) (x : V) (xs : List V)
    (hx : x ∈ U) (hk : k ≤ U.card) :
    bitsLaw U k (x::xs) hk =
      join (bern ((k : ℝ)/U.card)
        (by positivity) ((div_le_one (by exact_mod_cast card_pos.mpr ⟨x,hx⟩)).mpr
          (by exact_mod_cast hk))) (tailBits U k x xs) := by
  classical
  have extLaw {p q : FiniteLaw (Path Bool (x::xs).length)}
      (h : p.mass = q.mass) : p = q := by cases p; cases q; cases h; rfl
  apply extLaw
  funext z
  let b := z.1
  let w := z.2
  have hsub : yesOf x b ⊆ {x} := by cases b <;> simp [yesOf]
  have hU : U \ {x} = U.erase x := by ext y; simp [and_comm]
  have pres (S : Finset V) (hS : S ∈ U.powersetCard k)
      (ha : S ∩ {x} = yesOf x b) :
      (yesOf x b).card ≤ k ∧ k-(yesOf x b).card ≤ (U.erase x).card := by
    have hs : S ∈ fiber U {x} (yesOf x b) k :=
      mem_fiber.mpr ⟨(mem_powersetCard.mp hS).1,(mem_powersetCard.mp hS).2,ha⟩
    have hm := mem_powersetCard.mp (fiber_remove hs)
    refine ⟨?_, ?_⟩
    · rw [← ha, ← (mem_powersetCard.mp hS).2]
      exact card_le_card inter_subset_left
    · rw [← hU, ← hm.2]
      exact card_le_card hm.1
  change bitsMass U k (x::xs) (b,w) =
    (if b then (k:ℝ)/U.card else 1-(k:ℝ)/U.card) * (tailBits U k x xs b).mass w
  by_cases hy : (yesOf x b).card ≤ k ∧ k-(yesOf x b).card ≤ (U.erase x).card
  · obtain ⟨hky,hrem⟩ := hy
    rw [batch_head_bits U k x xs hx hk b hky hrem,tailBits,dif_pos hrem]
    rw [← bits_head_weight U k x hx hk b]
    have hr := sliceMean_batch U {x} (yesOf x b) k (singleton_subset_iff.mpr hx) hsub hky hk
      (by simpa only [hU] using hrem) (fun _ => (1 : ℝ))
    simp only [hU,sliceMean_one _ _ hrem,mul_one] at hr
    rw [hr]
    rfl
  · have hzero (S : Finset V) (hS : S ∈ U.powersetCard k) :
        S ∩ {x} ≠ yesOf x b := fun he => hy (pres S hS he)
    have h1 : sliceMean U k (fun S => if S ∩ {x} = yesOf x b then 1 else 0) = 0 := by
      unfold sliceMean
      rw [sum_eq_zero (fun S hS => if_neg (hzero S hS)),zero_div]
    rw [← bits_head_weight U k x hx hk b,h1,zero_mul,bitsMass,sliceMean]
    rw [sum_eq_zero,zero_div]
    intro S hS
    apply if_neg
    intro he
    apply hzero S hS
    have hm : decide (x ∈ S) = b := congrArg Prod.fst he
    have hb : yesOf x (decide (x ∈ S)) = S ∩ {x} := by
      by_cases hs : x ∈ S
      · simp only [hs,decide_true,yesOf,if_true]
        exact (inter_eq_right.mpr (singleton_subset_iff.mpr hs)).symm
      · simp only [hs,decide_false,yesOf,Bool.false_eq_true,if_false]
        symm
        exact eq_empty_iff_forall_not_mem.mpr fun y h =>
          hs (by simpa only [mem_singleton.mp (mem_inter.mp h).2] using (mem_inter.mp h).1)
    rwa [hm,eq_comm] at hb

#print axioms bitsLaw_cons

#print axioms bitsLaw
#print axioms batch_head_bits
#print axioms bits_head_weight
end
end JSP960.CriticalQuery.FixedSample

