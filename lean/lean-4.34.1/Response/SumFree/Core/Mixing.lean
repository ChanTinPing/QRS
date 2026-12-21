module

public import Response.SumFree.Core.Comparison
@[expose] public section

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

structure Control (X Y Z : Finset G) (b : Finset G → ℝ)
    (guard : ℕ → Finset G → Prop) (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) : Prop where
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  hazard : ∀ i < j, ∀ s, guard i s → viable X Y Z s →
    b s*(τ (i+1)-τ i) - err i ≤ (danger s (pending X Y s)).card / ((available s).card : ℝ)
  price : ∀ i < j, ∀ s, guard i s → viable X Y Z s →
    b s*(τ (i+1)-τ i) - 3*τ (i+1) - ν ≤ log ((available s).card : ℝ) + err i
  drop : ∀ s, viable X Y Z s → ∀ x ∈ available s, viable X Y Z (insert x s) →
    (x ∈ X \ s → b s ≤ b (insert x s)+3) ∧ (x ∉ X \ s → b (insert x s) = b s)

variable {X Y Z : Finset G} {b : Finset G → ℝ}
variable {guard : ℕ → Finset G → Prop} {τ err : ℕ → ℝ} {ν : ℝ} {j : ℕ}

theorem Control.step_bound (c : Control X Y Z b guard τ err ν j)
    {i : ℕ} (hi : i < j) (s : Finset G) (hs : guard i s) (n : ℕ) :
    step s (pay X Y Z b n (τ (i+1)) (τ j) ν) ≤ exp (err i) * pay X Y Z b (n+1) (τ i) (τ j) ν s := by
  have hq := c.positive i hi s hs
  apply pay_step _ _ _ _ _ _ _ _ _ _ _ (c.mono hi) hq
  intro hv
  refine ⟨?_,?_,c.drop s hv⟩
  · linarith [c.hazard i hi s hs hv,add_one_le_exp (err i-b s*(τ (i+1)-τ i))]
  · have hp : 0 < ((available s).card : ℝ) := by
      exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
    have he := exp_le_exp.mpr (c.price i hi s hs hv)
    rw [exp_add,exp_log hp] at he
    rw [one_div,inv_mul_le_iff₀ hp]
    exact he

theorem Control.interval (c : Control X Y Z b guard τ err ν j)
    (n i : ℕ) (he : i+n = j) (s : Finset G) :
    restricted guard (indicator (meets X Y Z)) n i s ≤
      exp (∑ t ∈ range n, err (i+t)) * pay X Y Z b n (τ i) (τ j) ν s := by
  induction n generalizing i s with
  | zero =>
    simp only [restricted,range_zero,sum_empty,exp_zero,one_mul]
    split
    · rw [Nat.add_zero] at he
      subst i
      exact pay_end _ _ _ _ _ _ _
    exact pay_nonneg _ _ _ _ _ _ _ _ _
  | succ n ih =>
    rw [restricted]
    split
    case isFalse => exact mul_nonneg (exp_pos _).le (pay_nonneg _ _ _ _ _ _ _ _ _)
    rename_i hs
    have hi : i < j := by omega
    have he' : i+1+n = j := by omega
    let z := exp (∑ t ∈ range n, err (i+1+t))
    have hz : 0 ≤ z := (exp_pos _).le
    refine (step_mono (c.positive _ hi _ hs)
      (g := fun t => z * pay X Y Z b n (τ (i+1)) (τ j) ν t)
      (fun x _ => ih _ he' (insert x s))).trans ?_
    rw [step_scale]
    refine (mul_le_mul_of_nonneg_left (c.step_bound hi s hs n) hz).trans_eq ?_
    rw [← mul_assoc]
    congr 1
    unfold z
    rw [← exp_add,sum_range_succ']
    simp [Nat.add_right_comm i 1,Nat.add_assoc,add_comm]

theorem Control.bound (c : Control X Y Z b guard τ err ν j) (h0 : τ 0 = 0) :
    restricted guard (indicator (meets X Y Z)) j 0 ∅ ≤
      (j:ℝ)^X.card * exp ((∑ i ∈ range j, err i) +
        X.card*ν + (3*(X.card:ℝ)-b ∅)*τ j) := by
  have h := c.interval j 0 (by simp) ∅
  apply h.trans
  unfold pay
  split
  · simp only [value,exponent,sdiff_empty,h0,mul_zero,add_zero,Nat.zero_add]
    rw [add_assoc (∑ i ∈ range j, err i),exp_add (∑ i ∈ range j, err i)]
    exact (by ring : _ = _).le
  rw [mul_zero]
  positivity

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def orbitWeight (L s : Finset G) (y : G) : ℝ :=
  if -y ∈ L then 2 else if -y ∈ s then 1 else 3

def orbitCoeff (X Y s : Finset G) :=
  ∑ y ∈ pending X Y s, orbitWeight (pending X Y s) s y

def covered (X Y Z : Finset G) : Prop := ∀ y ∈ X ∪ Y, -y ∈ X ∪ Y ∪ Z

omit [Fintype G] in
theorem weight_change (L s : Finset G) (x y : G) (hx : x ∈ L) :
    orbitWeight L s y ≤ orbitWeight (L.erase x) (insert x s) y + if y = -x then 1 else 0 := by
  by_cases hy : y = -x
  · subst y
    by_cases hs : x ∈ s <;> norm_num [orbitWeight,hx,hs]
  have hn : -y ≠ x := fun h => hy (by rw [← h,neg_neg])
  simp [orbitWeight,hn,hy]

omit [Fintype G] in
theorem weight_sum_drop (L s : Finset G) (x : G) (hx : x ∈ L) :
    (∑ y ∈ L, orbitWeight L s y) ≤
      (∑ y ∈ L.erase x, orbitWeight (L.erase x) (insert x s) y) + 3 := by
  rw [← add_sum_erase _ _ hx]
  have h := sum_le_sum (s := L.erase x) (fun y _ => weight_change L s x y hx)
  rw [sum_add_distrib,sum_ite_eq'] at h
  by_cases he : -x ∈ L
  · have hh : orbitWeight L s x = 2 := by simp [orbitWeight,he]
    split at h <;> linarith
  have hn : -x ∉ L.erase x := fun hm => he (mem_erase.mp hm).2
  simp only [hn,ite_false,add_zero] at h
  have hh : orbitWeight L s x ≤ 3 := by unfold orbitWeight;split_ifs <;> norm_num
  linarith

theorem orbit_drop {X Y Z s : Finset G} (hc : covered X Y Z) (x : G) (hx : x ∈ available s)
    (hv : viable X Y Z (insert x s)) :
    (x ∈ X \ s → orbitCoeff X Y s ≤ orbitCoeff X Y (insert x s) + 3) ∧
    (x ∉ X \ s → orbitCoeff X Y (insert x s) = orbitCoeff X Y s) := by
  have hx' := (mem_available.mp hx).1
  have hy : x ∉ Y := fun h => (mem_available.mp (hv.1 (mem_union_right _ h))).1 (mem_insert_self _ _)
  have hz : x ∉ Z := fun h => disjoint_left.mp hv.2 (mem_insert_self _ _) h
  constructor
  · intro ha
    have he : pending X Y (insert x s) = (pending X Y s).erase x := by
      ext y
      by_cases he : y = x
      · subst y; simp [pending,hy]
      simp [pending,he]
    unfold orbitCoeff
    rw [he]
    exact weight_sum_drop _ _ _ (mem_union_left _ ha)
  intro ha
  have hn : x ∉ X := fun h => ha (mem_sdiff.mpr ⟨h,hx'⟩)
  have he : pending X Y (insert x s) = pending X Y s := by
    ext y
    by_cases he : y = x
    · subst y; simp [pending,hn]
    simp [pending,he]
  unfold orbitCoeff
  rw [he]
  apply sum_congr rfl
  intro y hy'
  have hm : y ∈ X ∪ Y := by
    rcases mem_union.mp hy' with h | h
    · exact mem_union_left _ (mem_sdiff.mp h).1
    exact mem_union_right _ h
  have hne : -y ≠ x := by
    intro h
    have h' := hc y hm
    rw [h] at h'
    simp [hn,hy,hz] at h'
  simp [orbitWeight,hne]

omit [Fintype G] in
theorem initial_coeff (X Y : Finset G) :
    orbitCoeff X Y ∅ =
      3*((X ∪ Y).card:ℝ) - (((X ∪ Y).filter (fun x => -x ∈ X ∪ Y)).card:ℝ) := by
  let L := X ∪ Y
  have h : pending X Y ∅ = L := by simp [pending,L]
  rw [orbitCoeff,h]
  have he : ∀ x, orbitWeight L ∅ x = 3 - (if -x ∈ L then 1 else 0) := by
    intro x
    by_cases hx : -x ∈ L <;> norm_num [orbitWeight,hx]
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold L
  ring

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def missing (L : Finset G) := L.image Neg.neg \ L

omit [Fintype G] in
theorem mem_missing {L : Finset G} {x : G} : x ∈ missing L ↔ -x ∈ L ∧ x ∉ L := by
  rw [missing,mem_sdiff,mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hn⟩
    exact ⟨by simpa using hy,hn⟩
  rintro ⟨hy,hn⟩
  exact ⟨⟨-x,hy,neg_neg _⟩,hn⟩

omit [Fintype G] in
theorem complete {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) :
    covered (X ∪ R) Y (missing (X ∪ Y) \ R) := by
  intro y hy
  rw [union_right_comm] at hy
  rw [union_right_comm X R Y]
  rcases mem_union.mp hy with h | h
  · by_cases hn : -y ∈ X ∪ Y
    · exact mem_union_left _ (mem_union_left _ hn)
    have hm : -y ∈ missing (X ∪ Y) := mem_missing.mpr ⟨by simpa using h,hn⟩
    by_cases ha : -y ∈ R
    · exact mem_union_left _ (mem_union_right _ ha)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,ha⟩)
  exact mem_union_left _ (mem_union_left _ (mem_missing.mp (hr h)).1)

omit [Fintype G] in
theorem missing_disjoint {L R : Finset G} (hr : R ⊆ missing L) : Disjoint L R :=
  disjoint_left.mpr (fun _ h h' => (mem_missing.mp (hr h')).2 h)

omit [Fintype G] in
theorem matched_card {L R : Finset G} (hr : R ⊆ missing L) :
    ((L ∪ R).filter (fun x => -x ∈ L ∪ R)).card =
      (L.filter (fun x => -x ∈ L)).card + R.card + R.card := by
  have hd := missing_disjoint hr
  have hf : R.filter (fun x => -x ∈ L ∪ R) = R := filter_eq_self.mpr
    (fun _ h => mem_union_left _ (mem_missing.mp (hr h)).1)
  have he : L.filter (fun x => -x ∈ L ∪ R) =
      L.filter (fun x => -x ∈ L) ∪ R.image Neg.neg := by
    ext x
    simp only [mem_filter,mem_union,mem_image]
    constructor
    · rintro ⟨hx,h|h⟩
      · exact Or.inl ⟨hx,h⟩
      exact Or.inr ⟨_,h,neg_neg _⟩
    rintro (⟨hx,hy⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨hx,.inl hy⟩
    exact ⟨(mem_missing.mp (hr hy)).1,.inr (by simpa using hy)⟩
  have hd' : Disjoint (L.filter (fun x => -x ∈ L)) (R.image Neg.neg) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact (mem_missing.mp (hr hy)).2 (by simpa using (mem_filter.mp hx).2)
  rw [filter_union,hf,card_union_of_disjoint (Disjoint.mono_left (filter_subset _ _) hd),
    he,card_union_of_disjoint hd',card_image_of_injective _ neg_injective]

omit [Fintype G] in
theorem extended_coeff {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) :
    orbitCoeff (X ∪ R) Y ∅ = orbitCoeff X Y ∅ + R.card := by
  rw [initial_coeff,initial_coeff,union_right_comm X R Y,matched_card hr,
    card_union_of_disjoint (missing_disjoint hr)]
  push_cast
  ring

theorem branch_union (X Y : Finset G) (s : Finset G) :
    indicator (fun t => X ⊆ t ∧ Y ⊆ available t) s ≤
      ∑ R ∈ (missing (X ∪ Y)).powerset,
        indicator (meets (X ∪ R) Y (missing (X ∪ Y) \ R)) s := by
  classical
  let U := missing (X ∪ Y)
  let R := U ∩ s
  have hR : R ∈ U.powerset := mem_powerset.mpr inter_subset_left
  refine le_trans ?_ (single_le_sum
    (f := fun W => indicator (meets (X ∪ W) Y (U \ W)) s)
      (fun W _ => by unfold indicator;split <;> norm_num) hR)
  unfold indicator
  split
  next h =>
    have hr : meets (X ∪ R) Y (U \ R) s := by
      refine ⟨union_subset h.1 inter_subset_right,h.2,disjoint_left.mpr ?_⟩
      intro x hx hy
      exact (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨(mem_sdiff.mp hy).1,hx⟩)
    simp [hr]
  split <;> norm_num

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def table (X Y : Finset G) (j : ℕ) (τ ν ε : ℝ) :=
  (j:ℝ)^X.card * exp (ε + X.card*ν + (3*(X.card:ℝ)-orbitCoeff X Y ∅)*τ)

omit [Fintype G] in
theorem table_branch {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y))
    (j : ℕ) (τ ν ε : ℝ) :
    table (X ∪ R) Y j τ ν ε =
      table X Y j τ ν ε * ((j:ℝ) * exp (ν+2*τ))^R.card := by
  have hd : Disjoint X R := Disjoint.mono_left subset_union_left (missing_disjoint hr)
  rw [table,table,extended_coeff hr,card_union_of_disjoint hd,pow_add,mul_pow,← exp_natCast_mul]
  push_cast
  rw [mul_mul_mul_comm _ _ ((j:ℝ)^R.card),← exp_add]
  congr 2
  ring

omit [Fintype G] in
theorem table_sum (X Y : Finset G) (j : ℕ) (τ ν ε : ℝ) :
    (∑ R ∈ (missing (X ∪ Y)).powerset, table (X ∪ R) Y j τ ν ε) =
      table X Y j τ ν ε * (1+(j:ℝ)*exp (ν+2*τ))^(missing (X ∪ Y)).card := by
  rw [sum_congr rfl (fun R hr => table_branch (mem_powerset.mp hr) j τ ν ε),← mul_sum]
  congr 1
  simpa using (prod_one_add (f := fun _ : G => (j:ℝ)*exp (ν+2*τ)) (missing (X ∪ Y))).symm

structure Conditions (X Y : Finset G) (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) : Prop where
  initial : τ 0 = 0
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  localBounds : ∀ R ⊆ missing (X ∪ Y), ∀ i < j, ∀ s, guard i s →
    viable (X ∪ R) Y (missing (X ∪ Y) \ R) s →
    let b := orbitCoeff (X ∪ R) Y s
    b*(τ (i+1)-τ i) - err i ≤ (danger s (pending (X ∪ R) Y s)).card / ((available s).card : ℝ) ∧
    b*(τ (i+1)-τ i) - 3*τ (i+1) - ν ≤ log ((available s).card : ℝ) + err i

theorem orbit_table (X Y : Finset G) (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (ν : ℝ) (j : ℕ) (h : Conditions X Y guard τ err ν j) :
    restricted guard (indicator (fun t => X ⊆ t ∧ Y ⊆ available t)) j 0 ∅ ≤
      table X Y j (τ j) ν (∑ i ∈ range j, err i) *
        (1+(j:ℝ)*exp (ν+2*τ j))^(missing (X ∪ Y)).card := by
  let U := missing (X ∪ Y)
  let F := fun R => indicator (meets (X ∪ R) Y (U \ R))
  apply (restricted_mono guard (branch_union X Y) j 0 ∅).trans
  rw [restricted_sum guard U.powerset F,← table_sum]
  apply sum_le_sum
  intro R hr
  have hR := mem_powerset.mp hr
  have hC : Control (X ∪ R) Y (U \ R) (orbitCoeff (X ∪ R) Y) guard τ err ν j :=
    ⟨h.mono,h.positive,fun i hi s hs hv => (h.localBounds _ hR i hi s hs hv).1,
      fun i hi s hs hv => (h.localBounds _ hR i hi s hs hv).2,
      fun _ _ x hx hv => orbit_drop (complete hR) x hx hv⟩
  exact hC.bound h.initial

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def coeff (L s : Finset G) := ∑ y ∈ L, orbitWeight L s y

omit [Fintype G] in
theorem coeff_le (L s : Finset G) : coeff L s ≤ 3*(L.card:ℝ) := by
  have he : ∀ y ∈ L, orbitWeight L s y ≤ 3 := by
    intro y _
    unfold orbitWeight
    split_ifs <;> norm_num
  simpa [coeff,mul_comm] using sum_le_sum he

structure OrbitGuard (guard : ℕ → Finset G → Prop)
    (τ err : ℕ → ℝ) (Nlog δ jump : ℝ) (h j : ℕ) : Prop where
  initial : τ 0 = 0
  mono : Monotone τ
  positive : ∀ i < j, ∀ s, guard i s → available s ≠ ∅
  increments : ∀ i < j, τ (i+1)-τ i ≤ jump
  error : ∀ i < j, 0 ≤ err i
  size : ∀ i < j, ∀ s, guard i s → Nlog-3*τ i-δ ≤ log ((available s).card : ℝ)
  danger : ∀ i < j, ∀ s, guard i s → ∀ L ⊆ available s, L.card ≤ h →
    coeff L s*(τ (i+1)-τ i)-err i ≤
      (Response.SumFree.danger s L).card / ((available s).card : ℝ)

omit [Fintype G] in
theorem pending_card {X Y R : Finset G} (hr : R ⊆ missing (X ∪ Y)) (s : Finset G) :
    (pending (X ∪ R) Y s).card ≤ 2*(X ∪ Y).card := by
  have hs : pending (X ∪ R) Y s ⊆ (X ∪ Y) ∪ R := by
    rw [union_right_comm X Y R]
    exact union_subset_union (sdiff_subset) (by rfl)
  have hm : R.card ≤ (X ∪ Y).card :=
    (card_le_card (hr.trans sdiff_subset)).trans card_image_le
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem OrbitGuard.probability {guard : ℕ → Finset G → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (X Y : Finset G)
    (hxy : 2*(X ∪ Y).card ≤ h) :
    let ν := -Nlog + δ + 3*h*jump
    restricted guard (indicator (fun t => X ⊆ t ∧ Y ⊆ available t)) j 0 ∅ ≤
      table X Y j (τ j) ν (∑ i ∈ range j, err i) *
        (1+(j:ℝ)*exp (ν+2*τ j))^(missing (X ∪ Y)).card := by
  intro ν
  apply orbit_table
  refine ⟨hG.initial,hG.mono,hG.positive,?_⟩
  intro R hr i hi s hs hv b
  have hc := (pending_card hr s).trans hxy
  refine ⟨hG.danger i hi s hs _ hv.1 hc,?_⟩
  have hb : b ≤ 3*(h:ℝ) := (coeff_le _ _).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))
  have hm := hG.mono (Nat.le_succ i)
  have ha := mul_le_mul hb (hG.increments i hi) (sub_nonneg.mpr hm) (by positivity)
  unfold ν
  linarith [hG.error i hi,hG.size i hi s hs]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem danger_union (s A B : Finset G) :
    danger s (A ∪ B) = danger s A ∪ danger s B := by
  classical
  ext x
  simp only [danger,mem_filter,mem_union]
  grind

open scoped Classical in
theorem danger_biUnion (s A : Finset G) :
    danger s A = A.biUnion (fun x => danger s {x}) := by
  ext x
  simp [danger]
  grind

omit [AddCommGroup G] [DecidableEq G] [Fintype G] in
theorem union_bound {α : Type} [DecidableEq α] (S : Finset G) (T : G → Finset α)
    (b : ℝ) (ht : ∀ x ∈ S, ((T x).card:ℝ) ≤ b) :
    ((S.biUnion T).card:ℝ) ≤ S.card*b := by
  have h := card_biUnion_le (s := S) (t := T)
  have hh : ((S.biUnion T).card:ℝ) ≤ ∑ x ∈ S, ((T x).card:ℝ) := by exact_mod_cast h
  exact hh.trans (by simpa using sum_le_sum ht)

theorem influence_overlap (s A B : Finset G) (b : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ B, ((danger s {x} ∩ danger s {y}).card:ℝ) ≤ b) :
    ((danger s A ∩ danger s B).card:ℝ) ≤ A.card*(B.card*b) := by
  rw [danger_biUnion s A,danger_biUnion s B]
  have he : ((A.biUnion fun x => danger s {x}) ∩ (B.biUnion fun y => danger s {y})) =
      A.biUnion (fun x => B.biUnion (fun y => danger s {x} ∩ danger s {y})) := by
    ext z
    simp only [mem_inter,mem_biUnion]
    grind
  rw [he]
  exact union_bound A _ _ (fun x hx => union_bound B _ _ (h x hx))

omit [Fintype G] in
theorem coeff_union (s A B : Finset G)
    (h : ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ -x ≠ y) :
    coeff (A ∪ B) s = coeff A s + coeff B s := by
  have hd : Disjoint A B := disjoint_left.mpr (fun x hx hy => (h x hx x hy).1 rfl)
  unfold coeff
  rw [sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro x hx
    have hn : -x ∉ B := fun hb => (h x hx _ hb).2 rfl
    simp [orbitWeight,hn]
  apply sum_congr rfl
  intro y hy
  have hn : -y ∉ A := fun ha => (h _ ha y hy).2 (neg_neg y)
  simp [orbitWeight,hn]

structure LocalRows (s : Finset G) (t a b : ℝ) : Prop where
  overlap_nonneg : 0 ≤ b
  singleton : ∀ x ∈ available s, coeff {x} s * t - a ≤ (danger s {x}).card
  opposite : ∀ x ∈ available s, -x ∈ available s → x ≠ -x →
    coeff {x,-x} s * t - 2*a ≤ (danger s {x,-x}).card
  overlap : ∀ x ∈ available s, ∀ y ∈ available s, x ≠ y → -x ≠ y →
    ((danger s {x} ∩ danger s {y}).card:ℝ) ≤ b

theorem LocalRows.aggregate {s : Finset G} {t a b : ℝ} (H : LocalRows s t a b)
    (L : Finset G) (hl : L ⊆ available s) :
    coeff L s * t - L.card*a - (L.card:ℝ)^2*b/2 ≤ (danger s L).card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · subst L
      simp [coeff]
    let A := if -x ∈ L then ({x,-x} : Finset G) else {x}
    let B := L \ A
    have ha : A ⊆ L := by
      unfold A
      split
      next h => exact insert_subset hx (singleton_subset_iff.mpr h)
      exact singleton_subset_iff.mpr hx
    have hxA : x ∈ A := by unfold A;split <;> simp
    have hb : B ⊆ L := sdiff_subset
    have hne : B ⊂ L := ⟨hb,fun h => (mem_sdiff.mp (h hx)).2 hxA⟩
    have hu : A ∪ B = L := union_sdiff_of_subset ha
    have hc : ∀ u ∈ A, ∀ v ∈ B, u ≠ v ∧ -u ≠ v := by
      intro u hu v hv
      obtain ⟨hv',hvA⟩ := mem_sdiff.mp hv
      refine ⟨fun he => hvA (he ▸ hu),?_⟩
      intro he
      subst v
      unfold A at hu hvA
      by_cases h : -x ∈ L <;> simp [h] at hu hvA <;> grind
    have hA : coeff A s * t - A.card*a ≤ (danger s A).card := by
      unfold A
      split
      next hn =>
        by_cases h : x = -x
        · simpa [h.symm] using H.singleton x (hl hx)
        simpa [h] using H.opposite x (hl hx) (hl hn) h
      simpa using H.singleton x (hl hx)
    have hB := ih B hne (hb.trans hl)
    have hI := influence_overlap s A B b (fun u hu v hv =>
      H.overlap u (hl (ha hu)) v (hl (hb hv)) (hc u hu v hv).1 (hc u hu v hv).2)
    have hcard : (L.card:ℝ) = A.card + (B.card:ℝ) := by
      have he : Disjoint A B := disjoint_left.mpr (fun y hy h => (mem_sdiff.mp h).2 hy)
      exact_mod_cast hu.symm ▸ card_union_of_disjoint he
    have hd : ((danger s L).card:ℝ) + ((danger s A ∩ danger s B).card:ℝ) =
        (danger s A).card + ((danger s B).card:ℝ) := by
      rw [← hu,danger_union]
      exact_mod_cast card_union_add_card_inter (danger s A) (danger s B)
    rw [hcard,← hu,coeff_union s A B hc,hu]
    nlinarith [mul_nonneg (sq_nonneg (A.card:ℝ)) H.overlap_nonneg]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

structure RepCap (s : Finset (ZMod N)) (B : ℕ) : Prop where
  plus : ∀ w : ZMod N, w ≠ 0 → representations (fun x => w-x) s ≤ B
  shift : ∀ w : ZMod N, w ≠ 0 → representations (fun x => x+w) s ≤ B

theorem RepCap.count {W : Finset (ZMod N)} (h : RepCap s B) (f : ZMod N → ZMod N)
    (hf : Function.Injective f) (h₁ : ∀ x ∈ W, f x ∈ s) (w : ZMod N) (hw : w ≠ 0)
    (h₂ : (∀ x ∈ W, f x+w ∈ s) ∨ (∀ x ∈ W, w-f x ∈ s)) : W.card ≤ B+2 := by
  have hc : W.card = (W.image f).card := (card_image_of_injective W hf).symm
  rw [hc]
  rcases h₂ with ht|ht
  · refine (card_le_card (t := s.filter (fun y => y ≠ y+w ∧ y+w ∈ s)) ?_).trans
      ((h.shift w hw).trans (by omega))
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨h₁ x hx,fun e => hw (by simpa using e.symm),ht x hx⟩
  let T := s.filter (fun y => y ≠ w-y ∧ w-y ∈ s)
  let D := univ.filter (fun y : ZMod N => 2*y = w)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) w
  have he : W.image f ⊆ T ∪ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hh : f x = w-f x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [two_mul];exact (eq_sub_iff_add_eq.mp hh)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h₁ _ hx,hh,ht _ hx⟩)
  exact (card_le_card he).trans ((card_union_le T D).trans (Nat.add_le_add (h.plus w hw) hd))

def plusRow (s : Finset (ZMod N)) (x : ZMod N) :=
  (available s).filter fun y => y-x ∈ s

def minusRow (s : Finset (ZMod N)) (x : ZMod N) :=
  (available s).filter fun y => x-y ∈ s

def band (s : Finset (ZMod N)) (x : ZMod N) := plusRow s x ∪ minusRow s x

theorem RepCap.pp (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (plusRow s x ∩ plusRow s y).card ≤ B+2 := by
  apply h.count (fun z => z-x) (fun _ _ hh => sub_left_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (x-y) (sub_ne_zero.mpr hne)
  left
  intro z hz
  rw [show z-x+(x-y) = z-y by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem RepCap.mm (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (minusRow s x ∩ minusRow s y).card ≤ B+2 := by
  apply h.count (fun z => x-z) (fun _ _ hh => sub_right_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (y-x) (sub_ne_zero.mpr hne.symm)
  left
  intro z hz
  rw [show x-z+(y-x) = y-z by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem RepCap.pm (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (plusRow s x ∩ minusRow s y).card ≤ B+2 := by
  apply h.count (fun z => z-x) (fun _ _ hh => sub_left_inj.mp hh)
    (fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2) (y-x) (sub_ne_zero.mpr hne.symm)
  right
  intro z hz
  rw [show y-x-(z-x) = y-z by ring]
  exact (mem_filter.mp (mem_inter.mp hz).2).2

theorem four_rows {α : Type} [DecidableEq α] (A B C D : Finset α) :
    ((A ∪ B) ∩ (C ∪ D)).card ≤
      (A ∩ C).card + (A ∩ D).card + ((B ∩ C).card + (B ∩ D).card) := by
  have he : ((A ∪ B) ∩ (C ∪ D)) = (A ∩ C ∪ A ∩ D) ∪ (B ∩ C ∪ B ∩ D) := by
    ext x
    simp only [mem_inter,mem_union]
    tauto
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))

theorem RepCap.bands (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) :
    (band s x ∩ band s y).card ≤ 4*(B+2) := by
  apply (four_rows _ _ _ _).trans
  rw [inter_comm (minusRow s x) (plusRow s y)]
  have := h.pp hne
  have := h.pm hne
  have := h.pm hne.symm
  have := h.mm hne
  omega

def translations (s : Finset (ZMod N)) (x : ZMod N) := band s x ∪ band s (-x)

theorem RepCap.translations_inter (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) (hn : -x ≠ y) :
    (translations s x ∩ translations s y).card ≤ 16*(B+2) := by
  apply (four_rows _ _ _ _).trans
  have := h.bands hne
  have := h.bands hn
  have := h.bands (show x ≠ -y from fun e => hn (by rw [e,neg_neg]))
  have := h.bands (show -x ≠ -y from fun e => hne (neg_inj.mp e))
  omega

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

def extras (s : Finset (ZMod N)) (x : ZMod N) :=
  insert x ((available s).filter (fun y => x+x=y ∨ y+y=x))

theorem extras_card (s : Finset (ZMod N)) (x : ZMod N) : (extras s x).card ≤ 4 := by
  apply (card_insert_le _ _).trans
  have := doubling_degree s x
  omega

theorem danger_subset (s : Finset (ZMod N)) (x : ZMod N) :
    danger s {x} ⊆ translations s x ∪ extras s x := by
  classical
  intro y hy
  obtain ⟨ha,u,hu,h⟩ := mem_filter.mp hy
  obtain rfl := mem_singleton.mp hu
  rcases h with h|h
  · exact mem_union_right _ (mem_insert.mpr (.inl h.symm))
  rcases h with h|h|h|h|h
  · exact mem_union_left _ (mem_union_right _
      (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa using h⟩)))
  · exact mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)))
  · exact mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)))
  · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,.inr h⟩))
  exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,.inl h⟩))

theorem RepCap.danger_inter (h : RepCap s B) {x y : ZMod N} (hne : x ≠ y) (hn : -x ≠ y) :
    (danger s {x} ∩ danger s {y}).card ≤ 16*(B+2)+8 := by
  have he : danger s {x} ∩ danger s {y} ⊆
      (translations s x ∩ translations s y) ∪ (extras s x ∪ extras s y) := by
    intro z hz
    have hu := danger_subset s x (mem_inter.mp hz).1
    have hv := danger_subset s y (mem_inter.mp hz).2
    simp only [mem_union,mem_inter] at *
    tauto
  exact (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.translations_inter hne hn)
      ((card_union_le _ _).trans (Nat.add_le_add (extras_card s x) (extras_card s y)))))

theorem band_lower (s : Finset (ZMod N)) (x : ZMod N) :
    band s x ∪ plusRow s (-x) ⊆ danger s {x} := by
  classical
  intro y hy
  simp only [band,plusRow,minusRow,mem_union,mem_filter,sub_neg_eq_add] at hy
  rcases hy with (⟨ha,h⟩|⟨ha,h⟩)|⟨ha,h⟩
  · exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inr (.inl h))⟩
  · exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inr (.inr (.inl h)))⟩
  exact mem_filter.mpr ⟨ha,x,mem_singleton_self _,.inr (.inl h)⟩

theorem pair_lower (s : Finset (ZMod N)) (x : ZMod N) :
    translations s x ⊆ danger s {x,-x} := by
  rw [show ({x,-x} : Finset (ZMod N)) = {x} ∪ {-x} by simp,danger_union]
  exact union_subset_union ((subset_union_left).trans (band_lower s x))
    ((subset_union_left).trans (band_lower s (-x)))

structure ArithmeticRows (s : Finset (ZMod N)) (t δ V : ℝ) : Prop where
  error : 0 ≤ δ
  pairs : 0 ≤ V
  reverse : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card : ℝ) ≤ V
  singleton : ∀ x ∈ available s, x = -x →
    2*t-δ ≤ (plusRow s x).card + ((minusRow s x).card:ℝ)
  reflect : ∀ x ∈ available s, x ≠ -x → t-δ ≤ (minusRow s x).card
  shift : ∀ x ∈ available s, x ≠ -x → -x ∉ s →
    2*t-δ ≤ (plusRow s x).card + ((plusRow s (-x)).card:ℝ)

theorem ArithmeticRows.band_estimate {t δ V : ℝ} (h : ArithmeticRows s t δ V)
    {x : ZMod N} (hx : x ∈ available s) :
    ((plusRow s x).card:ℝ) + (minusRow s x).card - V ≤
      (Protected.band s x).card := by
  have he : ((Protected.band s x).card : ℝ) + (plusRow s x ∩ minusRow s x).card =
      (plusRow s x).card + ((minusRow s x).card:ℝ) := by
    exact_mod_cast card_union_add_card_inter _ _
  linarith [h.reverse _ hx]

theorem ArithmeticRows.local_rows {t δ V : ℝ} (h : ArithmeticRows s t δ V) (hb : RepCap s B) :
    LocalRows s t (2*δ+V+4*((B:ℝ)+2)) (16*((B:ℝ)+2)+8) := by
  have hd := h.error
  have hv := h.pairs
  refine ⟨by positivity,?_,?_,?_⟩
  · intro x hx
    have hl : ((band s x ∪ plusRow s (-x)).card:ℝ) ≤ (danger s {x}).card :=
      by exact_mod_cast card_le_card (band_lower s x)
    have hl' : ((band s x).card:ℝ) ≤ (band s x ∪ plusRow s (-x)).card :=
      by exact_mod_cast card_le_card (subset_union_left : band s x ⊆ band s x ∪ plusRow s (-x))
    have hf := h.band_estimate hx
    by_cases he : x = -x
    · have hc : coeff {x} s = 2 := by simp [coeff,orbitWeight,he.symm]
      rw [hc]
      linarith [h.singleton _ hx he]
    have ht := h.reflect _ hx he
    by_cases hs : -x ∈ s
    · have hc : coeff {x} s = 1 := by simp [coeff,orbitWeight,hs,Ne.symm he]
      have hm : ((minusRow s x).card:ℝ) ≤ (band s x).card :=
        by exact_mod_cast card_le_card (subset_union_right : minusRow s x ⊆ band s x)
      rw [hc]
      linarith
    have hc : coeff {x} s = 3 := by simp [coeff,orbitWeight,hs,Ne.symm he]
    have hi : ((band s x ∩ plusRow s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by
      exact_mod_cast (card_le_card (inter_subset_inter (by rfl) subset_union_left)).trans (hb.bands he)
    have hu : ((band s x ∪ plusRow s (-x)).card:ℝ) + (band s x ∩ plusRow s (-x)).card =
        (band s x).card + ((plusRow s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
    rw [hc]
    linarith [h.shift x hx he hs]
  · intro x hx hn he
    have hc : coeff {x,-x} s = 4 := by
      simp [coeff,orbitWeight,he]
      norm_num
    have hi : ((band s x ∩ band s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by exact_mod_cast hb.bands he
    have hu : ((translations s x).card:ℝ) + (band s x ∩ band s (-x)).card =
        (band s x).card + ((band s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
    have hl : ((translations s x).card:ℝ) ≤ (danger s {x,-x}).card :=
      by exact_mod_cast card_le_card (pair_lower s x)
    rw [hc]
    linarith [h.band_estimate hx,h.band_estimate hn,h.reflect x hx he,h.reflect (-x) hn
      (by rw [neg_neg];exact he.symm),h.shift x hx he (mem_available.mp hn).1]
  · intro x _ y _ hx hy
    exact_mod_cast hb.danger_inter hx hy

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N]

theorem orbitGuard_of_rows (guard : ℕ → Finset (ZMod N) → Prop)
    (τ err : ℕ → ℝ) (Nlog δ jump : ℝ) (h j : ℕ)
    (h0 : τ 0 = 0) (hmono : Monotone τ)
    (hjump : ∀ i < j, τ (i+1)-τ i ≤ jump)
    (herr : ∀ i < j, 0 ≤ err i)
    (hG : ∀ i < j, ∀ s, guard i s →
      let q := ((available s).card:ℝ)
      available s ≠ ∅ ∧ Nlog-3*τ i-δ ≤ log q ∧
      ∃ (B : ℕ) (a V : ℝ), RepCap s B ∧
        ArithmeticRows s (q*(τ (i+1)-τ i)) a V ∧
        h*(2*a+V+4*((B:ℝ)+2)) + (h:ℝ)^2*(16*((B:ℝ)+2)+8)/2 ≤ q*err i) :
    OrbitGuard guard τ err Nlog δ jump h j := by
  refine ⟨h0,hmono,fun i hi s hs => (hG i hi s hs).1,hjump,herr,
    fun i hi s hs => (hG i hi s hs).2.1,?_⟩
  intro i hi s hs L hl hc
  obtain ⟨hq,_,B,a,V,hB,ha,hv⟩ := hG i hi s hs
  have hp : 0 < ((available s).card:ℝ) := by
    exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  have hrow := ha.local_rows hB
  have he := hrow.aggregate L hl
  have ht : (L.card:ℝ) ≤ h := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 2*a+V+4*((B:ℝ)+2) by linarith [ha.error,ha.pairs])
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    hrow.overlap_nonneg
  rw [le_div_iff₀ hp]
  linarith

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N]

def reflection (v : ZMod N) := (link v).filter (fun p => p.1+p.2=v)
def difference (v : ZMod N) := (link v).filter (fun p => p.1+v=p.2 ∨ p.2+v=p.1)

def crosses (row : Finset (ZMod N × ZMod N)) (s : Finset (ZMod N)) :=
  row.filter (fun p => p.1 ∈ s ∧ p.2 ∈ available s)

theorem d2_count (row : Finset (ZMod N × ZMod N)) (s : Finset (ZMod N)) :
    d2 row s = (crosses row s).card := by
  classical
  unfold d2
  have he : ∀ p : ZMod N × ZMod N, crossing p.1 p.2 s =
      if p.1 ∈ s ∧ p.2 ∈ available s then (1 : ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ s ∧ p.2 ∈ available s <;> simp only [crossing,indicator,h,ite_false]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,crosses]

theorem reflection_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (reflection v) s ≤ (minusRow s v).card := by
  rw [d2_count]
  suffices (crosses (reflection v) s).card ≤ (minusRow s v).card by exact_mod_cast this
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    obtain ⟨he,hx,hy⟩ := mem_filter.mp h
    have hxy : x+y=v := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨hy,by simpa [← hxy] using hx⟩
  · rintro ⟨x,y⟩ ha ⟨z,w⟩ hb he
    have h₁ : x+y=v := (mem_filter.mp (mem_filter.mp ha).1).2
    have h₂ : z+w=v := (mem_filter.mp (mem_filter.mp hb).1).2
    change y=w at he
    subst w
    exact Prod.ext (add_right_cancel (h₁.trans h₂.symm)) rfl

theorem diff_subset (v : ZMod N) (s : Finset (ZMod N)) :
    crosses (difference v) s ⊆
      (plusRow s v).image (fun y => (y-v,y)) ∪ (plusRow s (-v)).image (fun y => (y+v,y)) := by
  rintro ⟨x,y⟩ h
  obtain ⟨he,hx,hy⟩ := mem_filter.mp h
  have hh : x+v=y ∨ y+v=x := (mem_filter.mp he).2
  rcases hh with h'|h'
  · have heq : y-v=x := by rw [← h',add_sub_cancel_right]
    exact mem_union_left _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by rwa [heq]⟩,Prod.ext heq rfl⟩)
  exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
    ⟨hy,by rwa [sub_neg_eq_add,h']⟩,Prod.ext h' rfl⟩)

theorem difference_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (difference v) s ≤ (plusRow s v).card + ((plusRow s (-v)).card:ℝ) := by
  rw [d2_count]
  exact_mod_cast (card_le_card (diff_subset v s)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem link_count (v : ZMod N) (s : Finset (ZMod N)) :
    d2 (link v) s ≤ d2 (difference v) s + d2 (reflection v) s := by
  classical
  have he : crosses (link v) s ⊆ crosses (difference v) s ∪ crosses (reflection v) s := by
    intro p hp
    obtain ⟨hl,hc⟩ := mem_filter.mp hp
    rcases (mem_filter.mp hl).2.2.2.2.2.2 with hf | hd
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hf⟩,hc⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hd⟩,hc⟩)
  rw [d2_count,d2_count,d2_count]
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

theorem singleton_count (v : ZMod N) (s : Finset (ZMod N)) (hv : v = -v) :
    d2 (link v) s ≤ (plusRow s v).card + ((minusRow s v).card:ℝ) := by
  have ha := diff_subset v s
  have he : (fun y : ZMod N => (y+v,y)) = (fun y => (y-v,y)) := by
    funext y
    rw [sub_eq_add_neg,← hv]
  rw [he,← hv,union_self] at ha
  have hd : d2 (difference v) s ≤ (plusRow s v).card := by
    rw [d2_count]
    exact_mod_cast (card_le_card ha).trans card_image_le
  exact (link_count v s).trans (add_le_add hd (reflection_count _ _))

theorem arithmetic_of_links (s : Finset (ZMod N)) (t δ V : ℝ)
    (hd : 0 ≤ δ) (hv : 0 ≤ V)
    (hV : ∀ x ∈ available s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (hT : ∀ x ∈ available s, x = -x → 3*t-δ ≤ 3/2*d2 (link x) s)
    (hF : ∀ x ∈ available s, x ≠ -x → 3*t-δ ≤ 3*d2 (reflection x) s)
    (hD : ∀ x ∈ available s, x ≠ -x → -x ∉ s → 3*t-δ ≤ 3/2*d2 (difference x) s) :
    ArithmeticRows s t δ V := by
  refine ⟨hd,hv,hV,?_,?_,?_⟩
  · intro x hx h
    linarith [hT _ hx h,singleton_count x s h]
  · intro x hx h
    linarith [hF _ hx h,reflection_count x s]
  intro x hx h hs
  linarith [hD _ hx h hs,difference_count x s]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def arith (s : Finset (ZMod N)) (x : ZMod N) := band s x ∪ plusRow s (-x)

def trimmed (s : Finset (ZMod N)) (x : ZMod N) := ((arith s x) ∩ ordinarySet s).erase x

theorem mem_arith {x y : ZMod N} :
    y ∈ arith s x ↔ y ∈ available s ∧ (x+y ∈ s ∨ x-y ∈ s ∨ y-x ∈ s) := by
  simp only [arith,band,plusRow,minusRow,mem_union,mem_filter,sub_neg_eq_add,add_comm y x]
  tauto

theorem graph_degree {x : ZMod N} (hx : x ∈ ordinarySet s) :
    graphDegree s x = (trimmed s x).card := by
  classical
  let f := fun y : ZMod N => (x,({y} : Finset (ZMod N)))
  have he : (idealHost s ∅ x).filter (fun e => e.2.card = 1) = (trimmed s x).image f := by
    ext e
    constructor
    · intro he
      obtain ⟨ha,h1⟩ := mem_filter.mp he
      obtain ⟨he',hx',_,hs,_⟩ := ideal_member s x ha
      obtain ⟨y,hy⟩ := card_eq_one.mp h1
      have hm : y ∈ e.2 := by simp [hy]
      have hv := hs hm
      have hb := (mem_filter.mp ha).2.2.2 y hy
      exact mem_image.mpr ⟨y,mem_erase.mpr ⟨fun eq => hx' (eq ▸ hm),
        mem_inter.mpr ⟨mem_arith.mpr ⟨(mem_filter.mp hv).1,hb⟩,hv⟩⟩,Prod.ext he'.symm hy.symm⟩
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      obtain ⟨hne,h⟩ := mem_erase.mp hy
      obtain ⟨ha,ho⟩ := mem_inter.mp h
      obtain ⟨hq,hb⟩ := mem_arith.mp ha
      have hc : Conflict s x y := by unfold Conflict;tauto
      have hp : Candidate s x {y} := .inl ⟨y,hq,hne.symm,hc,rfl⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,(mem_filter.mp hx).2,?_,?_⟩,card_singleton _⟩
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,hp⟩,(insert_nonempty _ _).ne_empty⟩
      · intro z hz
        obtain rfl := mem_singleton.mp hz
        exact (mem_filter.mp ho).2
      intro z hz
      obtain rfl := singleton_inj.mp hz
      exact hb
  have hi : Function.Injective f := fun _ _ h => singleton_inj.mp (congrArg Prod.snd h)
  rw [graphDegree,he,card_image_of_injective _ hi]

theorem trimmed_subset {x : ZMod N} (hx : x ∈ ordinarySet s) :
    trimmed s x ⊆ (crosses (link x) s).image Prod.snd := by
  classical
  intro y hy
  obtain ⟨hne,h⟩ := mem_erase.mp hy
  obtain ⟨hq,hb⟩ := mem_arith.mp (mem_inter.mp h).1
  have hx' := (mem_filter.mp hx).1
  obtain ⟨hn,hl⟩ := mem_available.mp hx'
  have hz := no_zero (legal_mono (subset_insert x s) hl)
  have hy0 : y ≠ 0 := fun he => no_zero (mem_available.mp hq).2 (by simp [he])
  have hw : ∃ a ∈ s, a+y=x ∨ a+x=y ∨ y+x=a := by
    rcases hb with h|h|h
    · exact ⟨_,h,.inr (.inr (add_comm _ _))⟩
    · exact ⟨_,h,.inl (sub_add_cancel _ _)⟩
    exact ⟨_,h,.inr (.inl (sub_add_cancel _ _))⟩
  obtain ⟨a,ha,hc⟩ := hw
  have hy' : a ≠ y := fun he => (mem_available.mp hq).1 (he ▸ ha)
  have hx'' : a ≠ x := fun he => hn (he ▸ ha)
  have ha0 : a ≠ 0 := fun he => hz (he ▸ ha)
  have hlink : (a,y) ∈ link x :=
    mem_filter.mpr ⟨mem_univ _,hy',ha0,hy0,hx'',hne,hc⟩
  exact mem_image.mpr ⟨(a,y),mem_filter.mpr ⟨hlink,ha,hq⟩,rfl⟩

theorem graph_upper {x : ZMod N} (hx : x ∈ ordinarySet s) :
    graphDegree s x ≤ d2 (link x) s := by
  rw [graph_degree hx,d2_count]
  exact_mod_cast (card_le_card (trimmed_subset hx)).trans card_image_le

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

theorem available_ne_zero {x : ZMod N} (h : x ∈ available s) : x ≠ 0 :=
  fun e => no_zero (mem_available.mp h).2 (by simp [e])

theorem RepCap.opposite_endpoints (h : RepCap s B) {x : ZMod N} (hx : x ≠ 0) :
    ((arith s x).filter (fun y => -y ∈ s)).card ≤ 3*(B+2) := by
  let T := (arith s x).filter (fun y => -y ∈ s)
  let A := T.filter (fun y => x+y ∈ s)
  let C := T.filter (fun y => x-y ∈ s)
  let D := T.filter (fun y => y-x ∈ s)
  have ha : A.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2) x hx
    right
    intro y hy
    simpa using (mem_filter.mp hy).2
  have hc : C.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2) x hx
    left
    intro y hy
    rw [show -y+x=x-y by ring]
    exact (mem_filter.mp hy).2
  have hd : D.card ≤ B+2 := by
    apply h.count Neg.neg neg_injective (fun y hy => (mem_filter.mp (mem_filter.mp hy).1).2)
      (-x) (neg_ne_zero.mpr hx)
    right
    intro y hy
    rw [show -x- -y=y-x by ring]
    exact (mem_filter.mp hy).2
  have he : T ⊆ A ∪ C ∪ D := by
    intro y hy
    rcases (mem_arith.mp (mem_filter.mp hy).1).2 with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (by have := card_union_le A C;omega))

theorem RepCap.trim_loss (h : RepCap s B) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ((arith s x).card:ℝ) ≤ graphDegree s x + 3*((B:ℝ)+2)+3 := by
  classical
  let D := univ.filter (fun y : ZMod N => (2:ZMod N)*y=0)
  let R := (arith s x).filter (fun y => -y ∈ s)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) (0 : ZMod N)
  have hr : R.card ≤ 3*(B+2) := h.opposite_endpoints (available_ne_zero (mem_filter.mp hx).1)
  have hs : arith s x ⊆ insert x (trimmed s x ∪ R ∪ D) := by
    intro y hy
    by_cases he : y = x
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    by_cases hn : y = -y
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hn⟩)
    by_cases hm : -y ∈ s
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,hm⟩))
    exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨he,mem_inter.mpr
      ⟨hy,mem_filter.mpr ⟨(mem_arith.mp hy).1,hn,hm⟩⟩⟩))
  have hq := (card_le_card hs).trans (card_insert_le _ _)
  have hu := card_union_le (trimmed s x ∪ R) D
  have hv := card_union_le (trimmed s x) R
  rw [graph_degree hx]
  exact_mod_cast (show (arith s x).card ≤ (trimmed s x).card+3*(B+2)+3 by omega)

theorem RepCap.arith_count (h : RepCap s B) {x : ZMod N} (hx : x ≠ -x) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    d2 (link x) s ≤ (arith s x).card + V + 4*((B:ℝ)+2) := by
  have hi : ((band s x ∩ plusRow s (-x)).card:ℝ) ≤ 4*((B:ℝ)+2) := by
    exact_mod_cast (card_le_card (inter_subset_inter (by rfl) subset_union_left)).trans (h.bands hx)
  have hu : ((arith s x).card:ℝ) + (band s x ∩ plusRow s (-x)).card =
      (band s x).card + ((plusRow s (-x)).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
  have he : ((band s x).card:ℝ) + (plusRow s x ∩ minusRow s x).card =
      (plusRow s x).card + ((minusRow s x).card:ℝ) := by exact_mod_cast card_union_add_card_inter _ _
  linarith [link_count x s,reflection_count x s,difference_count x s]

theorem RepCap.graph_error (h : RepCap s B) {x : ZMod N} (hx : x ∈ ordinarySet s) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    |graphDegree s x - d2 (link x) s| ≤ V + 7*((B:ℝ)+2)+3 := by
  classical
  rw [abs_of_nonpos (sub_nonpos.mpr (graph_upper hx))]
  linarith [h.trim_loss hx,h.arith_count (mem_filter.mp hx).2.1 hv]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def innerPairs (x : ZMod N) (Q : Finset (ZMod N)) :=
  (link x).filter (fun p => p.1 ∈ Q ∧ p.2 ∈ Q)

theorem d3_count (x : ZMod N) (s : Finset (ZMod N)) :
    twiceD3 (link x) s = (innerPairs x (available s)).card := by
  classical
  unfold twiceD3
  have he : ∀ p : ZMod N × ZMod N, inside p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s then (1 : ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ available s ∧ p.2 ∈ available s <;> simp [inside,indicator,h]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,innerPairs]

theorem inner_fiber {x y : ZMod N} (hy : y ∈ ordinarySet s) :
    ((innerPairs x (ordinarySet s)).filter (fun p => p.1=y)).card =
      (thirdLabels s x y).card := by
  classical
  have he : ((innerPairs x (ordinarySet s)).filter (fun p => p.1=y)) =
      (thirdLabels s x y).image (fun z => (y,z)) := by
    ext p
    constructor
    · rintro h
      obtain ⟨z,w⟩ := p
      obtain ⟨h',heq⟩ := mem_filter.mp h
      change z=y at heq
      subst z
      obtain ⟨hl,_,hw⟩ := mem_filter.mp h'
      obtain ⟨_,h₁,_,_,h₂,h₃,h₄⟩ := mem_filter.mp hl
      refine mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,Ne.symm h₂,Ne.symm h₃,h₁,?_⟩,rfl⟩
      change y+w=x ∨ y+x=w ∨ w+x=y at h₄
      unfold Triple
      rw [add_comm x y,add_comm x w]
      tauto
    intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hw
    have hy' := available_ne_zero (mem_filter.mp hy).1
    have hw' := available_ne_zero (mem_filter.mp h₁).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,h₄,hy',hw',h₂.symm,h₃.symm,?_⟩,hy,h₁⟩,rfl⟩
    change y+w=x ∨ y+x=w ∨ w+x=y
    unfold Triple at h₅
    rw [add_comm x y,add_comm x w] at h₅
    tauto
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem inner_total {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ((innerPairs x (ordinarySet s)).card:ℝ) = 2*tripleDegree s x := by
  have h : ∀ p ∈ innerPairs x (ordinarySet s), p.1 ∈ ordinarySet s :=
    fun _ h => (mem_filter.mp h).2.1
  have hh := sum_fiberwise_of_maps_to (g := Prod.fst) h (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh,← incidence_sum]
  apply sum_congr rfl
  intro y hy
  rw [inner_fiber hy,incidence,triple_card hx hy]

theorem link_fiber (x y : ZMod N) :
    ((link x).filter (fun p => p.1=y)).card ≤ 3 := by
  classical
  have hs : ((link x).filter (fun p => p.1=y)) ⊆
      {(y,x-y),(y,y+x),(y,y-x)} := by
    rintro ⟨u,v⟩ h
    obtain ⟨h',he⟩ := mem_filter.mp h
    change u=y at he
    subst u
    have ha : y+v=x ∨ y+x=v ∨ v+x=y := (mem_filter.mp h').2.2.2.2.2.2
    rcases ha with h|h|h
    · exact mem_insert.mpr (.inl (Prod.ext rfl (by rw [← h,add_sub_cancel_left])))
    · exact mem_insert_of_mem (mem_insert.mpr (.inl (Prod.ext rfl h.symm)))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr
      (Prod.ext rfl (eq_sub_iff_add_eq.mpr h))))
  refine (card_le_card hs).trans ?_
  apply (card_insert_le _ _).trans
  have hh := card_insert_le (y,y+x) ({(y,y-x)} : Finset (ZMod N × ZMod N))
  simpa using Nat.add_le_add_right hh 1

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def oppositePairs (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => -p.1 ∈ s)

open scoped Classical in
def badFirst (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => p.1 ∉ ordinarySet s)

theorem bad_first_count (x : ZMod N) (s : Finset (ZMod N)) :
    (badFirst x s).card ≤ (oppositePairs x s).card + 6 := by
  classical
  let D := univ.filter (fun y : ZMod N => (2:ZMod N)*y=0)
  let R := fun y => (link x).filter (fun p => p.1=y)
  have hd : D.card ≤ 2 := by simpa [D] using congruence_count 2 (by decide) (0 : ZMod N)
  have hr : (D.biUnion R).card ≤ 6 := by
    have h := sum_le_sum (s := D) (fun y _ => link_fiber x y)
    simp only [sum_const,smul_eq_mul] at h
    exact (card_biUnion_le.trans h).trans (by omega)
  have hs : badFirst x s ⊆ oppositePairs x s ∪ D.biUnion R := by
    intro p hp
    obtain ⟨h,ho⟩ := mem_filter.mp hp
    by_cases hn : -p.1 ∈ s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hn⟩)
    obtain ⟨hl,hq,_⟩ := mem_filter.mp h
    have he : p.1 = -p.1 := by
      by_contra he
      exact ho (mem_filter.mpr ⟨hq,he,hn⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p.1,
      mem_filter.mpr ⟨mem_univ _,by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp he⟩,
      mem_filter.mpr ⟨hl,rfl⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hr _))

theorem reverse_inside {x : ZMod N} {Q : Finset (ZMod N)} {p : ZMod N × ZMod N}
    (h : p ∈ innerPairs x Q) : p.swap ∈ innerPairs x Q := by
  classical
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁.symm,h₃,h₂,h₅,h₄,?_⟩,hb,ha⟩
  simp only [Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1]
  tauto

theorem triple_error {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |tripleDegree s x - twiceD3 (link x) s / 2| ≤ (oppositePairs x s).card + 6 := by
  classical
  have ha : innerPairs x (ordinarySet s) ⊆ innerPairs x (available s) := by
    intro p h
    obtain ⟨hl,h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hl,(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩
  have hb : innerPairs x (available s) ⊆ innerPairs x (ordinarySet s) ∪
      (badFirst x s ∪ (badFirst x s).image Prod.swap) := by
    intro p h
    by_cases h₁ : p.1 ∈ ordinarySet s
    · by_cases h₂ : p.2 ∈ ordinarySet s
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp h).1,h₁,h₂⟩)
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨p.swap,mem_filter.mpr ⟨reverse_inside h,h₂⟩,Prod.swap_swap _⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,h₁⟩))
  have ht : ((innerPairs x (ordinarySet s)).card:ℝ) ≤ (innerPairs x (available s)).card :=
    by exact_mod_cast card_le_card ha
  have hu : ((innerPairs x (available s)).card:ℝ) ≤ (innerPairs x (ordinarySet s)).card +
      2*((oppositePairs x s).card+6 : ℝ) := by
    have hd := (card_le_card hb).trans (card_union_le _ _)
    have hq := card_union_le (badFirst x s) ((badFirst x s).image Prod.swap)
    have hm := card_image_le (s := badFirst x s) (f := Prod.swap)
    have hn := bad_first_count x s
    exact_mod_cast (show (innerPairs x (available s)).card ≤ (innerPairs x (ordinarySet s)).card +
      2*((oppositePairs x s).card+6) by omega)
  rw [d3_count,abs_le]
  constructor <;> linarith [inner_total hx]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ}

theorem host_degrees (h : RepCap s B) {d ρ η E D V K a b : ℝ} (hd : 0 < d)
    (hg : a + V + 7*((B:ℝ)+2)+3 ≤ d*η) (ht : b+K+6 ≤ d^2*η)
    (hE : d*(1+η) ≤ E) (hD : 2*d^2*(ρ+η) ≤ D)
    (v : ZMod N) (hv : v ∈ ordinarySet s)
    (hV : ((plusRow s v ∩ minusRow s v).card:ℝ) ≤ V)
    (hK : ((oppositePairs v s).card:ℝ) ≤ K)
    (h₂ : |d2 (link v) s - d| ≤ a)
    (h₃ : |twiceD3 (link v) s / 2 - d^2*ρ| ≤ b) :
    graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
      |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η := by
  have h₄ := h.graph_error hv hV
  have h₅ := triple_error hv
  rw [abs_le] at h₂ h₃ h₄ h₅
  refine ⟨by linarith,by linarith,?_,?_⟩
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd]; linarith
    rw [sub_le_iff_le_add,div_le_iff₀ hd]; linarith
  · rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < d^2)]; linarith
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < d^2)]; linarith

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {I : Type} [Fintype I]

def energy (x : I → ℝ) := ∑ i, x i ^ 2

theorem energy_nonneg (x : I → ℝ) : 0 ≤ energy x := sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_zero {x : I → ℝ} (h : energy x = 0) : x = 0 := by
  funext i
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ _)
  change x i = 0
  nlinarith

theorem doubling (M : Matrix I I ℝ) (hs : Mᵀ = M) (x : I → ℝ) :
    energy (M *ᵥ x) ^ 2 ≤ energy x * energy ((M*M) *ᵥ x) := by
  have he : energy (M *ᵥ x) = x ⬝ᵥ ((M*M) *ᵥ x) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hs]
    simp [energy,dotProduct,sq]
  rw [he]
  exact sum_mul_sq_le_sq_mul_sq univ x _

theorem centered_row {x : I → ℝ} (hx : ∑ i, x i = 0) (M : Matrix I I ℝ) (i : I)
    (a : ℝ) (ha : 0 ≤ a) (hr : a ≤ ∑ j, M i j) :
    ((M *ᵥ x) i)^2 ≤
      ((∑ j, (M i j)^2) - a^2 / Fintype.card I) * energy x := by
  let n : ℝ := Fintype.card I
  have hp : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let b := (∑ j, M i j)/n
  have he : (M *ᵥ x) i = ∑ j, (M i j-b)*x j := by
    simp [mulVec,dotProduct,sub_mul,sum_sub_distrib,← mul_sum,hx]
  have hh : (∑ j, (M i j-b)^2) = (∑ j, (M i j)^2) - (∑ j, M i j)^2/n := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,
      ← mul_sum]
    change _ - 2 * _ * b + n*b^2 = _
    unfold b
    field_simp
    ring
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun j => M i j-b) x).trans ?_
  rw [hh]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hr 2) hp.le) _) (energy_nonneg _)

variable [DecidableEq I]

theorem power_rows (M : Matrix I I ℝ) (hn : ∀ i j, 0 ≤ M i j)
    {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j) (k : ℕ) (i : I) :
    a^k ≤ ∑ j, (M^k) i j := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_right (hr i) (pow_nonneg ha k)).trans ?_
    rw [sum_mul]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hn i j))

theorem trace_sum (M : Matrix I I ℝ) (hs : Mᵀ = M) (k : ℕ) :
    trace (M^(2*k)) = ∑ i, ∑ j, ((M^k) i j)^2 := by
  have hh : (M^k)ᵀ = M^k := by rw [transpose_pow,hs]
  have he : M^(2*k) = M^k*(M^k)ᵀ := by rw [hh,two_mul,pow_add]
  rw [he]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem power_centered [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ = M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    {x : I → ℝ} (hx : ∑ i, x i = 0) (k : ℕ) :
    energy ((M^k) *ᵥ x) ≤ (trace (M^(2*k)) - a^(2*k)) * energy x := by
  have hp : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (sum_le_sum (s := univ) (fun i _ => centered_row hx (M^k) i (a^k)
    (pow_nonneg ha k) (power_rows M hn ha hr k i))).trans_eq ?_
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp,trace_sum M hs,
    ← pow_mul,mul_comm k 2]

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {I : Type} [Fintype I] [DecidableEq I]

theorem log_convex (M : Matrix I I ℝ) (hs : Mᵀ=M) (x : I → ℝ) (k : ℕ) :
    energy (M^(k+1) *ᵥ x)^2 ≤ energy (M^k *ᵥ x)*energy (M^(k+2) *ᵥ x) := by
  have h := doubling M hs (M^k *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,← pow_succ',← pow_succ'] at h
  exact h

theorem strict_step (M : Matrix I I ℝ) (hs : Mᵀ=M) {x : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b * energy x < energy (M *ᵥ x)) (k : ℕ) :
    b * energy (M^k *ᵥ x) < energy (M^(k+1) *ᵥ x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hp : 0 < energy (M^(k+1) *ᵥ x) := (mul_nonneg hb (energy_nonneg _)).trans_lt ih
    have hc := log_convex M hs x k
    by_contra! hh
    have hu := mul_le_mul_of_nonneg_left hh (energy_nonneg (M^k *ᵥ x))
    nlinarith [mul_lt_mul_of_pos_right ih hp]

theorem strict_power (M : Matrix I I ℝ) (hs : Mᵀ=M) {x : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : b * energy x < energy (M *ᵥ x)) (k : ℕ) :
    b^(k+1) * energy x < energy (M^(k+1) *ᵥ x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ' b (k+1),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih.le hb).trans_lt (strict_step M hs hb h (k+1))

theorem trace_contraction [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ=M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    {δ : ℝ} {k : ℕ} (hk : 0 < k)
    (h : trace (M^(2*k)) - a^(2*k) ≤ δ^(2*k))
    (x : I → ℝ) (hx : ∑ i, x i = 0) :
    energy (M *ᵥ x) ≤ δ^2 * energy x := by
  by_contra! hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := strict_power M hs (sq_nonneg δ) hh k
  rw [← pow_mul] at he
  exact (not_lt.mpr ((power_centered M hs hn ha hr hx (k+1)).trans
    (mul_le_mul_of_nonneg_right h (energy_nonneg x)))) he

theorem trace_base [Nonempty I] (M : Matrix I I ℝ) (hs : Mᵀ=M)
    (hn : ∀ i j, 0 ≤ M i j) {a : ℝ} (ha : 0 ≤ a) (hr : ∀ i, a ≤ ∑ j, M i j)
    (k : ℕ) : a^(2*k) ≤ trace (M^(2*k)) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : ∀ i : I, (a^k)^2 ≤ (∑ j, ((M^k) i j)^2)*(Fintype.card I : ℝ) := by
    intro i
    apply (pow_le_pow_left₀ (pow_nonneg ha k) (power_rows M hn ha hr k i) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun j => (M^k) i j) (fun _ => (1:ℝ))
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,← trace_sum M hs,← pow_mul,mul_comm k 2,
    mul_comm (Fintype.card I:ℝ)] at hh
  exact le_of_mul_le_mul_right hh hp

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Mixing
variable {H : Type} {A : Finset H}

theorem power_transfer {x y : H → ℝ} {p : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη : 0 ≤ η)
    (h : (∑ i ∈ A, |y i|^p) ≤ η^p*(∑ i ∈ A, |x i|^p)) :
    lpSize A p y ≤ η * lpSize A p x := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [← lpSize_scale A hp' x η hη]
  unfold lpSize
  simp only [rpow_natCast,abs_mul,abs_of_nonneg hη,mul_pow,← mul_sum]
  exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right h (by positivity)) (by positivity)

theorem block_power {x y : H → ℝ} {p : ℕ} {r L δ η : ℝ}
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (hmin : ∀ i ∈ A, x i = 0 ∨ r ≤ |x i|)
    (hmax : ∀ i ∈ A, |y i| ≤ 2*L*r)
    (h : (∑ i ∈ A, (y i)^2) ≤ δ^2*(∑ i ∈ A, (x i)^2)) :
    lpSize A ((p+2:ℕ):ℝ) y ≤ η * lpSize A (p+2:ℕ) x := by
  apply power_transfer (by omega) hη
  have ha : ∀ i ∈ A, |y i|^(p+2) ≤ (2*L*r)^p * (y i)^2 := by
    intro i hi
    rw [pow_add,sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) p) (sq_nonneg _)
  have hb : ∀ i ∈ A, r^p*(x i)^2 ≤ |x i|^(p+2) := by
    intro i hi
    rw [pow_add,sq_abs]
    rcases hmin i hi with hh|hh
    · simp [hh]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hh p) (sq_nonneg _)
  have ha' := sum_le_sum ha
  have hb' := sum_le_sum hb
  rw [← mul_sum] at ha' hb'
  refine ha'.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [mul_pow]
  calc
    _ = ((2*L)^p*δ^2)*(r^p*∑ i ∈ A, (x i)^2) := by ring
    _ ≤ _ := mul_le_mul hsmall hb' (by positivity) (by positivity)

structure Bounds (A : Finset H) (T : (H → ℝ) → H → ℝ) (L δ : ℝ) : Prop where
  pos : 0 ≤ L
  add : ∀ x y, T (fun i => x i + y i) = fun i => T x i + T y i
  sup : ∀ x r, 0 ≤ r → (∀ i ∈ A, |x i| ≤ r) → ∀ i ∈ A, |T x i| ≤ L*r
  two : ∀ x, (∑ i ∈ A, (T x i)^2) ≤ δ^2*(∑ i ∈ A, (x i)^2)

variable {T : (H → ℝ) → H → ℝ} {L δ η : ℝ} {p : ℕ}

theorem Bounds.levels (B : Bounds A T L δ) (ha : A.Nonempty)
    (hη : 0 ≤ η) (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (x : H → ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (n : ℕ)
    (hx : ∀ i ∈ A, |x i| ≤ 2^n * μ) :
    lpSize A (p+2:ℕ) (T x) ≤ L*μ + n*η*lpSize A (p+2:ℕ) x := by
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at hx
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hL := mul_nonneg B.pos hμ
    apply (lpSize_mono hp (y := fun _ => L*μ)
      (fun i hi => (B.sup x μ hμ hx i hi).trans (le_abs_self _))).trans_eq
    rw [lpSize_constant ha hp,abs_of_nonneg hL]
  | succ n ih =>
    let r := (2:ℝ)^n * μ
    let l : H → ℝ := fun i => if |x i| ≤ r then x i else 0
    let u : H → ℝ := fun i => if |x i| ≤ r then 0 else x i
    have hr : 0 ≤ r := by unfold r; positivity
    have hl : ∀ i ∈ A, |l i| ≤ r := by
      intro i _
      unfold l
      split
      · assumption
      · rwa [abs_zero]
    have hu : ∀ i ∈ A, |u i| ≤ 2*r := by
      intro i hi
      unfold u
      split
      · rw [abs_zero];positivity
      simpa [r,pow_succ',mul_assoc] using hx i hi
    have hn : ∀ i ∈ A, u i = 0 ∨ r ≤ |u i| := by
      intro i _
      unfold u
      split
      · exact .inl rfl
      next h => exact .inr (not_le.mp h).le
    have hb := block_power hr B.pos hη hsmall hn
      (fun i hi => (B.sup u (2*r) (by positivity) hu i hi).trans_eq (by ring :
        L*(2*r) = 2*L*r)) (B.two u)
    have hf : l + u = x := by
      funext i
      change l i + u i = x i
      unfold l u
      split <;> simp
    have he : T x = fun i => T l i + T u i := by
      rw [← B.add]
      exact congrArg _ hf.symm
    have hl' : lpSize A (p+2:ℕ) l ≤ lpSize A (p+2:ℕ) x := by
      apply lpSize_mono hp
      intro i _
      unfold l
      split <;> simp
    have hu' : lpSize A (p+2:ℕ) u ≤ lpSize A (p+2:ℕ) x := by
      apply lpSize_mono hp
      intro i _
      unfold u
      split <;> simp
    rw [he,Nat.cast_succ n]
    refine (lpSize_add A hp (T l) (T u)).trans ?_
    rw [add_mul _ _ η,one_mul,add_mul,← add_assoc]
    exact add_le_add ((ih l hl).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (n:ℝ)*η)) _))
      (hb.trans (mul_le_mul_of_nonneg_left hu' hη))

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {H : Type} {A : Finset H}

theorem Bounds.interpolate {T : (H → ℝ) → H → ℝ} {L δ η : ℝ} {p : ℕ}
    (B : Bounds A T L δ) (ha : A.Nonempty) (hη : 0 ≤ η)
    (hsmall : (2*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*(A.card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : H → ℝ) :
    lpSize A (p+2:ℕ) (T x) ≤ ((L+n)*η)*lpSize A (p+2:ℕ) x := by
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  have hs := lpSize_nonneg A (p+2:ℕ) x
  let μ := η*lpSize A (p+2:ℕ) x
  have hμ := mul_nonneg hη hs
  have hi : ∀ i ∈ A, |x i| ≤ 2^n * μ := by
    intro i hi
    refine (lpControl ha hp x i hi).trans ?_
    refine (mul_le_mul_of_nonneg_left (lpEnergy_bounds ha hp x).2 (by positivity)).trans ?_
    unfold μ
    rw [← mul_assoc,← mul_assoc,mul_comm _ (3:ℝ)]
    exact mul_le_mul_of_nonneg_right hn hs
  refine (B.levels ha hη hsmall x μ hμ n hi).trans_eq ?_
  unfold μ
  ring

theorem center_zero (ha : A.Nonempty) (x : H → ℝ) :
    ∑ i ∈ A, lpCenter A x i = 0 := by
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr ha
  unfold lpCenter lpMean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc,sub_self]

theorem center_twice (ha : A.Nonempty) (x : H → ℝ) :
    lpCenter A (lpCenter A x) = lpCenter A x := by
  have hh : lpMean A (lpCenter A x) = 0 := by rw [lpMean,center_zero ha,zero_div]
  funext i
  exact sub_eq_self.mpr hh

theorem center_energy (ha : A.Nonempty) (x : H → ℝ) :
    (∑ i ∈ A, (lpCenter A x i)^2) ≤ ∑ i ∈ A, (x i)^2 := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : (∑ i ∈ A, (x i)^2) =
      (∑ i ∈ A, (lpCenter A x i)^2) + A.card * (lpMean A x)^2 := by
    have ht : ∀ i, (x i)^2 = (lpCenter A x i)^2 +
        2*lpCenter A x i*lpMean A x + (lpMean A x)^2 := by
      intro i
      unfold lpCenter
      ring
    simp only [ht,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,
      center_zero ha, mul_zero,zero_mul,add_zero]
  exact he.ge.trans' (le_add_of_nonneg_right (by positivity))

theorem center_sup (ha : A.Nonempty) (x : H → ℝ) {r : ℝ} (hx : ∀ i ∈ A, |x i| ≤ r)
    (i : H) (hi : i ∈ A) : |lpCenter A x i| ≤ 2*r := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : |lpMean A x| ≤ r := by
    rw [lpMean,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum hx)
  exact (abs_sub _ _).trans (by linarith [hx i hi])

def centeredAction (A : Finset H) (w : H → H → ℝ) (x : H → ℝ) (i : H) :=
  ∑ j ∈ A, w i j * lpCenter A x j

def restrictMatrix (A : Finset H) (w : H → H → ℝ) : Matrix A A ℝ :=
  Matrix.of (fun i j => w i j)

theorem center_action_add (A : Finset H) (w : H → H → ℝ) (x y : H → ℝ) :
    centeredAction A w (fun i => x i+y i) =
      fun i => centeredAction A w x i + centeredAction A w y i := by
  have he : lpMean A (fun i => x i+y i) = lpMean A x+lpMean A y := by
    simp [lpMean,sum_add_distrib,add_div]
  funext i
  unfold centeredAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold lpCenter
  rw [he]
  ring

theorem center_action_sup (ha : A.Nonempty) {w : H → H → ℝ} {L : ℝ}
    (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j) (hL : ∀ i ∈ A, (∑ j ∈ A, w i j) ≤ L)
    (x : H → ℝ) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ i ∈ A, |x i| ≤ r) (i : H) (hi : i ∈ A) :
    |centeredAction A w x i| ≤ 2*L*r := by
  have hh : ∀ j ∈ A, |w i j * lpCenter A x j| ≤ w i j*(2*r) := by
    intro j hj
    rw [abs_mul,abs_of_nonneg (hw _ hi _ hj)]
    exact mul_le_mul_of_nonneg_left (center_sup ha x hx _ hj) (hw _ hi _ hj)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hL _ hi) (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Mixing
variable {H : Type} [DecidableEq H] {A : Finset H} {w : H → H → ℝ} {a L δ η : ℝ} {k p : ℕ}

theorem trace_operator (hA : A.Nonempty) (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (hs : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hr : ∀ i ∈ A, a ≤ (∑ j ∈ A, w i j) ∧ (∑ j ∈ A, w i j) ≤ L)
    (hk : 0 < k) (h : trace ((restrictMatrix A w)^(2*k)) - a^(2*k) ≤ δ^(2*k)) :
    Bounds A (centeredAction A w) (2*L) δ := by
  let M := restrictMatrix A w
  have hsym : Mᵀ=M := by
    ext i j
    exact hs _ j.property _ i.property
  have hn : ∀ i j, 0 ≤ M i j := fun i j => hw i i.property j j.property
  have hrow : ∀ i, a ≤ ∑ j, M i j := by
    intro i
    change a ≤ ∑ j : A, w (i:H) (j:H)
    rw [sum_coe_sort]
    exact (hr _ i.property).1
  refine ⟨by positivity,center_action_add A w,center_action_sup hA hw (fun i hi => (hr i hi).2),?_⟩
  intro x
  let v : A → ℝ := fun i => lpCenter A x i
  have hv : ∑ i, v i = 0 := by unfold v;rw [sum_coe_sort,center_zero hA]
  have he : M *ᵥ v = fun i : A => centeredAction A w x i := by
    funext i
    change ∑ j : A, w (i:H) j * lpCenter A x j = _
    exact sum_coe_sort A (fun j => w i j*lpCenter A x j)
  have : Nonempty A := by obtain ⟨i,hi⟩ := hA;exact ⟨⟨i,hi⟩⟩
  have hh := trace_contraction M hsym hn ha hrow hk h v hv
  rw [he] at hh
  unfold energy v at hh
  rw [sum_coe_sort A (fun i => (centeredAction A w x i)^2),
    sum_coe_sort A (fun i => (lpCenter A x i)^2)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (center_energy hA x) (sq_nonneg _))

theorem trace_lp (hA : A.Nonempty) (hw : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ w i j)
    (hs : ∀ i ∈ A, ∀ j ∈ A, w i j = w j i)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hr : ∀ i ∈ A, a ≤ (∑ j ∈ A, w i j) ∧ (∑ j ∈ A, w i j) ≤ L)
    (hk : 0 < k) (h : trace ((restrictMatrix A w)^(2*k)) - a^(2*k) ≤ δ^(2*k))
    (hη : 0 ≤ η) (hsmall : (4*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*(A.card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : H → ℝ) :
    lpSize A (p+2:ℕ) (centeredAction A w x) ≤ ((2*L+n)*η)*lpSize A (p+2:ℕ) (lpCenter A x) := by
  have B := trace_operator hA hw hs ha hl hr hk h
  rw [show 4*L=2*(2*L) by ring] at hsmall
  have hb := B.interpolate hA hη hsmall n hn (lpCenter A x)
  have he : centeredAction A w (lpCenter A x) = centeredAction A w x := by
    funext i
    rw [centeredAction,center_twice hA]
    rfl
  rwa [he] at hb

end Mixing
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
open Mixing
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

def edgeWeight (s : Finset (ZMod N)) (d : ℝ) (x y : ZMod N) :=
  if y ∈ trimmed s x then 1/d else 0

theorem edge_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    edgeWeight s d x y = edgeWeight s d y x := by
  classical
  have hr : y ∈ trimmed s x ↔ x ∈ trimmed s y := by
    simp only [trimmed,mem_erase,mem_inter,mem_arith,(mem_filter.mp hx).1,(mem_filter.mp hy).1,
      hx,hy,add_comm y x,ne_comm (a := y) (b := x)]
    tauto
  simp [edgeWeight,hr]

theorem edge_sum {x : ZMod N} (hx : x ∈ ordinarySet s) :
    ∑ y ∈ ordinarySet s, edgeWeight s d x y = graphDegree s x/d := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s x) = trimmed s x := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [edgeWeight,← sum_filter,hf,sum_const,nsmul_eq_mul,graph_degree hx]
  ring

theorem graph_fiber {x : ZMod N} (hx : x ∈ ordinarySet s) :
    (idealHost s ∅ x).filter (fun e => e.2.card = 1) =
      (trimmed s x).image (fun y => (x,({y} : Finset (ZMod N)))) := by
  classical
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨ha,h1⟩ := mem_filter.mp he
    obtain ⟨he',hx',_,hs,_⟩ := ideal_member s x ha
    obtain ⟨y,hy⟩ := card_eq_one.mp h1
    have hm : y ∈ e.2 := by simp [hy]
    have hv := hs hm
    have hb := (mem_filter.mp ha).2.2.2 y hy
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨fun eq => hx' (eq ▸ hm),
      mem_inter.mpr ⟨mem_arith.mpr ⟨(mem_filter.mp hv).1,hb⟩,hv⟩⟩,Prod.ext he'.symm hy.symm⟩
  apply card_image_le.trans
  have he := graph_degree hx
  unfold graphDegree at he
  exact_mod_cast he.symm.le

theorem centered_identity {v : ZMod N} (hv : v ∈ ordinarySet s) (x : ZMod N → ℝ) :
    hostSum s (centeredGraph d (lpMean (ordinarySet s) x) x) v =
      centeredAction (ordinarySet s) (edgeWeight s d) x v := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s v) = trimmed s v := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [hostSum,centeredGraph,centeredAction,edgeWeight,ite_mul,zero_mul,← sum_filter,hf,
    graph_fiber hv]
  rw [sum_image]
  · apply sum_congr rfl
    intro y _
    simp [lpCenter]
    ring
  intro y _ z _ he
  exact singleton_inj.mp (congrArg Prod.snd he)

def graphTrace (s : Finset (ZMod N)) (d : ℝ) (m : ℕ) :=
  trace ((restrictMatrix (ordinarySet s) (edgeWeight s d))^m)

theorem centered_from_trace {a L δ η : ℝ} {k p : ℕ}
    (hA : (ordinarySet s).Nonempty) (hd : 0 < d)
    (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hr : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ L)
    (hk : 0 < k) (h : graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k))
    (hη : 0 ≤ η) (hsmall : (4*L)^p * δ^2 ≤ η^(p+2))
    (n : ℕ) (hn : 3*((ordinarySet s).card:ℝ)^(((p+2:ℕ):ℝ)⁻¹) ≤ 2^n * η) (x : ZMod N → ℝ) :
    lpSize (ordinarySet s) (p+2:ℕ) (hostSum s (centeredGraph d (lpMean (ordinarySet s) x) x)) ≤
      ((2*L+n)*η)*lpSize (ordinarySet s) (p+2:ℕ) (lpCenter (ordinarySet s) x) := by
  have hw : ∀ i ∈ ordinarySet s, ∀ j ∈ ordinarySet s, 0 ≤ edgeWeight s d i j := by
    intro i _ j _
    unfold edgeWeight
    split <;> positivity
  have hp : 1 ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ p+2 by omega)
  apply le_trans _ (trace_lp hA hw (fun _ hi _ hj => edge_symm hi hj) ha hl
    (fun i hi => by rw [edge_sum hi];exact hr i hi) hk h hη hsmall n hn x)
  apply lpSize_mono hp
  intro v hv
  rw [centered_identity hv]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
open Mixing
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

theorem graphTrace_base {a : ℝ} (hA : (ordinarySet s).Nonempty) (hd : 0 < d)
    (ha : 0 ≤ a) (hr : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d)
    (k : ℕ) : a^(2*k) ≤ graphTrace s d (2*k) := by
  have : Nonempty (ordinarySet s) := by obtain ⟨i,hi⟩ := hA;exact ⟨⟨i,hi⟩⟩
  apply trace_base (restrictMatrix _ _) _ _ ha _ k
  · ext i j
    exact edge_symm j.property i.property
  · intro i j
    change 0 ≤ edgeWeight s d i j
    unfold edgeWeight
    split <;> positivity
  intro i
  change a ≤ ∑ j : ordinarySet s, edgeWeight s d i j
  rw [sum_coe_sort,edge_sum i.property]
  exact hr i i.property

end Protected

open scoped Classical in
theorem restrict_final {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H]
    (guard : ℕ → Finset H → Prop) (j : ℕ) (ok : Finset H → Prop) (f : Finset H → ℝ)
    (n i : ℕ) (hi : i+n=j) (s : Finset H) :
    restricted (fun l t => guard l t ∧ (l=j → ok t)) f n i s =
      restricted guard (fun t => if ok t then f t else 0) n i s := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    simp [restricted,ite_and]
  | succ n ih =>
    have h : i ≠ j := by omega
    simp only [restricted,h,false_implies,and_true,funext (ih (i+1) (by omega))]

open Protected in
theorem restricted_trace_guard {N : ℕ} [NeZero N] (guard : ℕ → Finset (ZMod N) → Prop)
    (d a δ : ℝ) (j k : ℕ) (hd : 0 < d) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hr : ∀ s, guard j s → (ordinarySet s).Nonempty ∧
      ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d) :
    let ok := fun s => graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k)
    let p := restricted guard (fun _ => 1) j 0 ∅
    p - restricted (fun l t => guard l t ∧ (l=j → ok t)) (fun _ => 1) j 0 ∅ ≤
      (restricted guard (fun s => graphTrace s d (2*k)) j 0 ∅ - a^(2*k)*p) / δ^(2*k) := by
  classical
  intro ok p
  rw [restrict_final guard j ok _ j 0 (by omega)]
  let G := fun s : Finset (ZMod N) => if ok s then (1:ℝ) else 0
  have he : ∀ s, guard (0+j) s →
      δ^(2*k) * (1 + (-1:ℝ)*G s) ≤ graphTrace s d (2*k) + (-(a^(2*k))) * 1 := by
    intro s hs
    rw [zero_add] at hs
    obtain ⟨hA,hg⟩ := hr s hs
    have hb := graphTrace_base hA hd ha hg k
    unfold G ok
    split <;> linarith
  have hh := restricted_last guard
    (f := fun s => δ^(2*k) * (1 + (-1:ℝ)*G s))
    (g := fun s => graphTrace s d (2*k) + (-(a^(2*k))) * 1) j 0 ∅ he
  rw [restricted_scale,restricted_linear,restricted_linear] at hh
  rw [le_div_iff₀ (by positivity : 0 < δ^(2*k))]
  unfold p
  change (restricted guard (fun _ => 1) j 0 ∅ - restricted guard G j 0 ∅) * _ ≤ _
  linarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Protected
noncomputable section
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d ρ Z b δ : ℝ} {k : ℕ}
structure TraceHost (s : Finset (ZMod N)) (d ρ Z b δ : ℝ) (k : ℕ) where
  nonempty : (ordinarySet s).Nonempty
  q : ℕ
  η : ℝ
  E : ℝ
  D : ℝ
  γ : ℝ
  a : ℝ
  ε : ℝ
  rate : 0 ≤ γ
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  horizon : 0 ≤ Z
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  cap : 0 < D
  error : 0 ≤ a
  absorb : 2*a ≤ (3*γ+3*((Z+1)/d^2)*D)*ε
  taylor : E*(12*((Z+1)/d)^2)+(D/2)*(20*((Z+1)/d)^3) ≤ a
  bias : η*(Z+1) + η*(Z+1)^2 ≤ a
  degrees : ∀ v ∈ ordinarySet s, graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D ∧
    |graphDegree s v/d - 1| ≤ η ∧ |tripleDegree s v/d^2 - ρ| ≤ η
  lower : 0 ≤ b
  upper : ℝ
  bound : 0 ≤ upper
  rows : ∀ i ∈ ordinarySet s, b ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ upper
  steps : 0 < k
  levels : ℕ
  scale : ℝ
  pos : 0 ≤ scale
  small : (4*upper)^q * δ^2 ≤ scale^(q+2)
  max_input : 3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * scale
  mixing : (2*upper+levels)*scale ≤ γ

namespace TraceHost
variable (B : TraceHost s d ρ Z b δ k)

def p : ℝ := ((B.q+2:ℕ):ℝ)
def κ := 3*B.γ+3*((Z+1)/d^2)*B.D
def radius := B.E*(2/d) + 4*((Z+1)/d^2)*(B.D/2) + 2*B.a

def spectral (h : graphTrace s d (2*k)-b^(2*k) ≤ δ^(2*k)) : SpectralHost s d ρ Z where
  p := B.p
  power := by unfold p;exact_mod_cast (show 1 ≤ B.q+2 by omega)
  nonempty := B.nonempty
  η := B.η
  E := B.E
  D := B.D
  γ := B.γ
  a := B.a
  ε := B.ε
  rate := B.rate
  noise := B.noise
  positive := B.positive
  mix := B.mix
  horizon := B.horizon
  slope := B.slope
  sparse := B.sparse
  cap := B.cap
  error := B.error
  absorb := B.absorb
  taylor := B.taylor
  bias := B.bias
  degrees := B.degrees
  graph := by
    intro x
    exact (centered_from_trace B.nonempty B.positive B.lower B.bound B.rows B.steps h B.pos
      B.small B.levels B.max_input x).trans
        (mul_le_mul_of_nonneg_right B.mixing (lpSize_nonneg _ _ _))

end TraceHost

end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter
noncomputable section

theorem bennett_of_expected_trace
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (htrace : Filter.Tendsto (fun k =>
      (restricted (trackingGuard r g k) (fun s => graphTrace s (d k) (2*w k)) (cutoff r k) 0 ∅ -
       b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
       δ k^(2*w k)) Filter.atTop (nhds 0))
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      4 ≤ Real.log (1+d k) ∧
      ∃ (ρ Z : ℝ) (B : TraceHost t (d k) ρ Z (b k) (δ k) (w k)),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        C k t = 2*Real.exp (2+B.radius) ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop, 0 < d k ∧
      restricted (trackingGuard r g k)
        (badRate (fun s => graphCharge (d k) (C k s) (M k) (depth k) s))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  classical
  let ok := fun k (s : Finset (Residues k)) =>
    graphTrace s (d k) (2*w k) - b k^(2*w k) ≤ δ k^(2*w k)
  let G := fun k i s => g k i s ∧ (i=cutoff r k → ok k s)
  have eg : ∀ k, trackingGuard r G k = fun i s =>
      trackingGuard r g k i s ∧ (i=cutoff r k → ok k s) := by
    intro k
    funext i s
    unfold trackingGuard G
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  refine bennett_of_weighted_patterns r p d G depth M C hr hsmall hscale hsize ?_ ?_ ?_
  · have hu := hbad.add htrace
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards with k
      have h := restricted_le (trackingGuard r G k) (fun _ => 1) (fun _ => 1)
        (fun _ => zero_le_one) (cutoff r k) 0 (fun _ _ => le_rfl) ∅
      rw [run_const] at h
      exact sub_nonneg.mpr h
    filter_upwards [hc,hl,hpar] with k hk hd hb
    simp only [eg k]
    have h := restricted_trace_guard (trackingGuard r g k) (d k) (b k) (δ k)
      (cutoff r k) (w k) hd.1 hb.1 hb.2 (by
        intro s hs
        obtain ⟨_,_,_,ρ,Z,B,_⟩ := hk s hs
        exact ⟨B.nonempty,fun i hi => (B.rows i hi).1⟩)
    dsimp only at h
    unfold ok
    linarith
  · filter_upwards [hc] with k hk
    intro s hs
    rw [eg k] at hs
    obtain ⟨hl,hq,hd,ρ,Z,B,hmesh,hz,hε,hC,hdepth⟩ := hk s hs.1
    exact ⟨hl,hq,hd,ρ,Z,B.spectral (hs.2 rfl),hmesh,hz,hε,hC,hdepth⟩
  filter_upwards [hl] with k hk
  refine ⟨hk.1,le_trans ?_ hk.2⟩
  rw [eg k,restrict_final _ _ _ _ _ _ (by omega)]
  apply restricted_mono
  intro s
  split
  · exact le_rfl
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  have hd := hk.1
  exact mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (pathSum_nonneg _ hd _ _ _ _ _ _)
      (pairSum_nonneg _ hd _ _ _ _ _)) (pathSum_nonneg _ hd _ _ _ _ _ _))

end
end Response.SumFree
