module

public import DotRegularSwitchCounts
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A two-socket repair for finding a simple blue 2-factor disjoint
from an arbitrary fixed red simple graph. A pairing is represented
as a fixed-point-free involutive permutation of the actual sockets. -/
open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter.Blue

abbrev Port (n : ℕ) := Fin n × Bool
def Pairing (n : ℕ) := {p : Perm (Port n) // Function.Involutive p ∧ ∀ x, p x ≠ x}
instance (n : ℕ) : Fintype (Pairing n) := by
  classical
  unfold Pairing
  exact Fintype.ofFinite _
instance (n : ℕ) : DecidableEq (Pairing n) := Classical.decEq _

abbrev mate {n : ℕ} (P : Pairing n) := P.val

@[simp] theorem mate_mate {n : ℕ} (P : Pairing n) (x : Port n) : mate P (mate P x) = x :=
  P.property.1 x

theorem mate_ne {n : ℕ} (P : Pairing n) (x : Port n) : mate P x ≠ x :=
  P.property.2 x

theorem eq_mate_iff {n : ℕ} (P : Pairing n) {x y : Port n} :
    x = mate P y ↔ mate P x = y := by
  constructor
  · rintro rfl
    simp
  · intro h
    rw [← h,mate_mate]

def other {n : ℕ} (x : Port n) : Port n := (x.1,!x.2)

@[simp] theorem other_other {n : ℕ} (x : Port n) : other (other x) = x := by
  cases x with
  | mk a b => cases b <;> rfl

@[simp] theorem other_fst {n : ℕ} (x : Port n) : (other x).1 = x.1 := rfl

theorem other_ne {n : ℕ} (x : Port n) : other x ≠ x := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [other]

theorem eq_or_eq_other {n : ℕ} {x y : Port n} (h : x.1 = y.1) :
    x = y ∨ x = other y := by
  rcases x with ⟨v,b⟩
  rcases y with ⟨w,c⟩
  change v = w at h
  subst w
  cases b <;> cases c <;> simp [other]

private def swapPairing {n : ℕ} (P : Pairing n) (s : Perm (Port n))
    (hs : Function.Involutive s) : Pairing n := by
  let q : Perm (Port n) := s.trans ((mate P).trans s)
  have form (x : Port n) : q x = s (mate P (s x)) := rfl
  refine ⟨q,?_,?_⟩
  · intro x
    simp only [form,hs _,mate_mate]
  · intro x h
    have h' := congrArg s h
    simp only [form,hs _] at h'
    exact mate_ne P (s x) h'

@[simp] private theorem swapPairing_mate {n : ℕ} (P : Pairing n) (s : Perm (Port n))
    (hs : Function.Involutive s) (x : Port n) :
    mate (swapPairing P s hs) x = s (mate P (s x)) := rfl

def swapPorts {n : ℕ} (P : Pairing n) (a b : Port n) : Pairing n :=
  swapPairing P (swap a b) (fun x => swap_apply_self a b x)

@[simp] theorem swapPorts_apply {n : ℕ} (P : Pairing n) (a b x : Port n) :
    mate (swapPorts P a b) x = swap a b (mate P (swap a b x)) := rfl

def repair {n : ℕ} (P : Pairing n) (a c : Port n) : Pairing n :=
  swapPorts P (mate P a) c

theorem donor_apart {n : ℕ} (P : Pairing n) {a c : Port n}
    (ac : a ≠ c) (bc : mate P a ≠ c) :
    a ≠ mate P c ∧ mate P a ≠ mate P c := by
  refine ⟨?_,fun r => ac ((mate P).injective r)⟩
  intro h
  exact bc (eq_mate_iff P |>.mp h)

theorem repair_a {n : ℕ} (P : Pairing n) {a c : Port n} (ac : a ≠ c) :
    mate (repair P a c) a = c := by
  have h : a ≠ mate P a := (mate_ne P a).symm
  simp [repair,swap_apply_of_ne_of_ne h ac]

theorem repair_c {n : ℕ} (P : Pairing n) {a c : Port n} (ac : a ≠ c) :
    mate (repair P a c) c = a := by
  calc
    _ = mate (repair P a c) (mate (repair P a c) a) :=
      congrArg (mate (repair P a c)) (repair_a P ac).symm
    _ = a := mate_mate _ _

theorem repair_b {n : ℕ} (P : Pairing n) {a c : Port n}
    (ac : a ≠ c) (bc : mate P a ≠ c) :
    mate (repair P a c) (mate P a) = mate P c := by
  have h : mate P c ≠ mate P a := (donor_apart P ac bc).2.symm
  simp [repair,swap_apply_of_ne_of_ne h (mate_ne P c)]

theorem repair_d {n : ℕ} (P : Pairing n) {a c : Port n}
    (ac : a ≠ c) (bc : mate P a ≠ c) :
    mate (repair P a c) (mate P c) = mate P a := by
  calc
    _ = mate (repair P a c) (mate (repair P a c) (mate P a)) :=
      congrArg (mate (repair P a c)) (repair_b P ac bc).symm
    _ = mate P a := mate_mate _ _

theorem repair_else {n : ℕ} (P : Pairing n) {a c x : Port n}
    (ha : x ≠ a) (hb : x ≠ mate P a) (hc : x ≠ c) (hd : x ≠ mate P c) :
    mate (repair P a c) x = mate P x := by
  have f : mate P x ≠ mate P a := fun h => ha ((mate P).injective h)
  have g : mate P x ≠ c := fun h => hd ((eq_mate_iff P).mpr h)
  simp [repair,swap_apply_of_ne_of_ne hb hc,swap_apply_of_ne_of_ne f g]

theorem repair_recover {n : ℕ} (P : Pairing n) {a c : Port n} (ac : a ≠ c) :
    let Q := repair P a c
    swapPorts Q (mate P a) (mate Q a) = P := by
  intro Q
  have e : mate Q a = c := repair_a P ac
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change mate (swapPorts Q _ _) x = mate P x
  rw [e,swapPorts_apply]
  simp only [Q,repair,swapPorts_apply,swap_apply_self]

variable {n : ℕ} (R : Fin n → Fin n → Prop)

def clash (P : Pairing n) (x : Port n) : Prop :=
  x.1 = (mate P x).1 ∨ R x.1 (mate P x).1 ∨ (mate P (other x)).1 = (mate P x).1

noncomputable def defect (P : Pairing n) : ℕ :=
  #(univ.filter (clash R P))

def around (P : Pairing n) (v : Fin n) : Finset (Fin n) :=
  insert v ((univ.filter (R v)) ∪ {(mate P (v,false)).1,(mate P (v,true)).1})

def eligible (P : Pairing n) (a c : Port n) : Prop :=
  ¬ clash R P c ∧ c.1 ∉ (around R P a.1 ∪ around R P (mate P a).1) ∧
    (mate P c).1 ∉ (around R P a.1 ∪ around R P (mate P a).1)

theorem around_self (P : Pairing n) (v : Fin n) : v ∈ around R P v := by simp [around]

theorem around_red (P : Pairing n) {v w : Fin n} (hw : R v w) : w ∈ around R P v := by
  simp [around,hw]

theorem around_mate (P : Pairing n) (x : Port n) : (mate P x).1 ∈ around R P x.1 := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [around]

theorem no_around_mate (P : Pairing n) {x y : Port n}
    (h : x.1 ∉ around R P y.1) : (mate P x).1 ≠ y.1 := by
  intro eq
  have f := around_mate R P (mate P x)
  rw [mate_mate,eq] at f
  exact h f

theorem clash_mate (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) (P : Pairing n) (x : Port n) :
    clash R P (mate P x) ↔ clash R P x := by
  have duplic {y : Port n} (h : (mate P (other y)).1 = (mate P y).1) :
      (mate P (other (mate P y))).1 = y.1 := by
    rcases eq_or_eq_other h with same|alt
    · exact (other_ne y ((mate P).injective same)).elim
    · rw [← alt,mate_mate,other_fst]
  constructor
  · intro h
    rcases h with l|r|m
    · exact Or.inl (by simpa only [mate_mate] using l.symm)
    · exact Or.inr (.inl (sym (by simpa only [mate_mate] using r)))
    · exact Or.inr (.inr (by simpa only [mate_mate] using duplic m))
  · intro h
    rcases h with l|r|m
    · exact Or.inl (by simpa only [mate_mate] using l.symm)
    · exact Or.inr (.inl (by simpa only [mate_mate] using sym r))
    · exact Or.inr (.inr (by simpa only [mate_mate] using duplic m))

private theorem head_clean {P Q : Pairing n} {a b c d : Port n}
    (qa : mate Q a = c) (qb : mate Q b = d)
    (cOut : c.1 ∉ around R P a.1) (dOut : d.1 ∉ around R P a.1)
    (sep : c.1 ≠ d.1)
    (untouched : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → mate Q x = mate P x) :
    ¬ clash R Q a := by
  rintro (loop|red|dup)
  · rw [qa] at loop
    exact cOut (loop ▸ around_self R P a.1)
  · rw [qa] at red
    exact cOut (around_red R P red)
  · rw [qa] at dup
    by_cases hab : other a = b
    · rw [hab,qb] at dup
      exact sep dup.symm
    · have oth : mate Q (other a) = mate P (other a) := by
        refine untouched _ (other_ne _) hab ?_ ?_
        · intro h
          exact cOut (by rw [← h,other_fst]; exact around_self R P _)
        · intro h
          exact dOut (by rw [← h,other_fst]; exact around_self R P _)
      rw [oth] at dup
      apply cOut
      rw [← dup]
      exact around_mate R P (other a)

theorem clean_moved (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) (P : Pairing n) {a c : Port n}
    (good : eligible R P a c) :
    let Q := repair P a c
    (¬ clash R Q a) ∧ (¬ clash R Q (mate P a)) ∧
    (¬ clash R Q c) ∧ (¬ clash R Q (mate P c)) := by
  intro Q
  let b := mate P a
  let d := mate P c
  have ha : c.1 ∉ around R P a.1 := fun h => good.2.1 (mem_union_left _ h)
  have hb : c.1 ∉ around R P b.1 := fun h => good.2.1 (mem_union_right _ h)
  have hd : d.1 ∉ around R P a.1 := fun h => good.2.2 (mem_union_left _ h)
  have he : d.1 ∉ around R P b.1 := fun h => good.2.2 (mem_union_right _ h)
  have ac : a ≠ c := by
    intro h
    exact ha (h ▸ around_self R P a.1)
  have bc : b ≠ c := by
    intro h
    exact hb (h ▸ around_self R P b.1)
  have sep : c.1 ≠ d.1 := fun h => good.1 (.inl h)
  have qa : mate Q a = c := repair_a P ac
  have qb : mate Q b = d := repair_b P ac bc
  have z₁ := head_clean R qa qb ha hd sep (fun _ h j r t => repair_else P h j r t)
  have z₂ := head_clean R qb qa he hb sep.symm (fun _ j h t r => repair_else P h j r t)
  refine ⟨z₁,z₂,?_,?_⟩
  · rw [← qa,clash_mate R sym]
    exact z₁
  · change ¬ clash R Q d
    rw [← qb,clash_mate R sym]
    exact z₂

theorem clash_subset_after (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) (P : Pairing n) {a c x : Port n}
    (good : eligible R P a c) :
    clash R (repair P a c) x → clash R P x := by
  let Q := repair P a c
  obtain ⟨za,zb,zc,zd⟩ := clean_moved R sym P good
  intro hx
  rcases (show x = a ∨ x = mate P a ∨ x = c ∨ x = mate P c ∨
    x ≠ a ∧ x ≠ mate P a ∧ x ≠ c ∧ x ≠ mate P c by tauto) with ha|hb|hc|hd|⟨ha,hb,hc,hd⟩
  · exact False.elim (za (ha ▸ hx))
  · exact False.elim (zb (hb ▸ hx))
  · exact False.elim (zc (hc ▸ hx))
  · exact False.elim (zd (hd ▸ hx))
  change clash R Q x at hx
  have qx : mate Q x = mate P x := repair_else P ha hb hc hd
  rcases hx with same | red | dup
  · exact .inl (by simpa only [qx] using same)
  · exact .inr (.inl (by simpa only [qx] using red))
  · have qother : clash R Q (other x) := .inr (.inr (by rwa [other_other,eq_comm]))
    rcases (show other x = a ∨ other x = mate P a ∨ other x = c ∨ other x = mate P c ∨
      other x ≠ a ∧ other x ≠ mate P a ∧ other x ≠ c ∧ other x ≠ mate P c by tauto)
      with ja|jb|jc|jd|⟨ja,jb,jc,jd⟩
    · rw [ja] at qother; exact False.elim (za qother)
    · rw [jb] at qother; exact False.elim (zb qother)
    · rw [jc] at qother; exact False.elim (zc qother)
    · rw [jd] at qother; exact False.elim (zd qother)
    · have qo : mate Q (other x) = mate P (other x) := repair_else P ja jb jc jd
      exact .inr (.inr (by simpa only [qx,qo] using dup))

theorem defect_drops (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) (P : Pairing n) {a c : Port n}
    (bad : clash R P a) (good : eligible R P a c) :
    defect R (repair P a c) < defect R P := by
  unfold defect
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,clash_subset_after R sym P good (mem_filter.mp hx).2⟩
  · intro h
    have pos : a ∈ univ.filter (clash R P) := mem_filter.mpr ⟨mem_univ _,bad⟩
    rw [← h] at pos
    exact (clean_moved R sym P good).1 (mem_filter.mp pos).2

theorem old_claim_visible (P : Pairing n) {a c : Port n}
    (bad : clash R P a) (good : eligible R P a c) :
    (mate P a).1 ∈ around R (repair P a c) a.1 := by
  let b := mate P a
  let d := mate P c
  change b.1 ∈ around R _ _
  rcases bad with same|red|dup
  · change a.1 = b.1 at same
    rw [← same]
    exact around_self R (repair P a c) a.1
  · exact around_red R (repair P a c) red
  by_cases ne : a.1 = b.1
  · rw [← ne]
    exact around_self R (repair P a c) a.1
  have cOutside : c.1 ∉ around R P a.1 := fun h => good.2.1 (mem_union_left _ h)
  have dOutside : d.1 ∉ around R P a.1 := fun h => good.2.2 (mem_union_left _ h)
  have qa : other a ≠ a := other_ne _
  have qb : other a ≠ b := fun e => ne (by simpa only [other_fst] using congrArg (fun u : Port n => u.1) e)
  have qc : other a ≠ c := fun e => cOutside (by rw [← e,other_fst]; exact around_self R P _)
  have qd : other a ≠ d := fun e => dOutside (by rw [← e,other_fst]; exact around_self R P _)
  have E := around_mate R (repair P a c) (other a)
  rwa [repair_else P qa qb qc qd,other_fst,dup] at E

theorem around_size (P : Pairing n) (d : ℕ)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) (v : Fin n) :
    #(around R P v) ≤ d+3 := by
  unfold around
  have h₁ := card_insert_le v ((univ.filter (R v)) ∪ {(mate P (v,false)).1,(mate P (v,true)).1})
  have h₂ := card_union_le (univ.filter (R v)) {(mate P (v,false)).1,(mate P (v,true)).1}
  have h₃ : #({(mate P (v,false)).1,(mate P (v,true)).1} : Finset (Fin n)) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  linarith only [h₁,h₂,h₃,reddeg v]

theorem port_preimage_card (S : Finset (Fin n)) :
    #(univ.filter (fun x : Port n => x.1 ∈ S)) = 2*#S := by
  have eq : univ.filter (fun x : Port n => x.1 ∈ S) = S.product (univ : Finset Bool) := by
    ext x
    simp
  rw [eq]
  change #((S : Finset (Fin n)) ×ˢ (univ : Finset Bool)) = _
  rw [card_product]
  simp [mul_comm]

private theorem port_mate_preimage_card (P : Pairing n) (S : Finset (Fin n)) :
    #(univ.filter (fun x : Port n => (mate P x).1 ∈ S)) = 2*#S := by
  have eq : #(univ.filter (fun x : Port n => (mate P x).1 ∈ S)) =
      #(univ.filter (fun x : Port n => x.1 ∈ S)) :=
    Finset.card_equiv (mate P) (by simp)
  rw [eq,port_preimage_card]

theorem eligible_count (P : Pairing n) (a : Port n) {d K : ℕ}
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d)
    (small : defect R P ≤ K) (hn : K+8*(d+3) ≤ n) :
    n ≤ #(univ.filter (eligible R P a)) := by
  let U := around R P a.1 ∪ around R P (mate P a).1
  let A : Finset (Port n) := univ.filter (clash R P)
  let B : Finset (Port n) := univ.filter (fun x => x.1 ∈ U)
  let C : Finset (Port n) := univ.filter (fun x => (mate P x).1 ∈ U)
  have uc : #U ≤ 2*(d+3) := by
    have b := card_union_le (around R P a.1) (around R P (mate P a).1)
    exact b.trans (by linarith only [around_size R P d reddeg a.1,around_size R P d reddeg (mate P a).1])
  have bB : #B = 2*#U := port_preimage_card U
  have bC : #C = 2*#U := port_mate_preimage_card P U
  have bA : #A ≤ K := small
  have cover : univ.filter (fun x => ¬eligible R P a x) ⊆ A ∪ B ∪ C := by
    intro x hx
    have e : ¬ (¬ clash R P x ∧ x.1 ∉ U ∧ (mate P x).1 ∉ U) := (mem_filter.mp hx).2
    simp only [mem_union,A,B,C,mem_filter,mem_univ,true_and]
    tauto
  have b₀ := (card_le_card cover).trans ((card_union_le (A ∪ B) C).trans
    (Nat.add_le_add_right (card_union_le A B) _))
  have tr := card_filter_add_card_filter_not (s:=univ) (p:=eligible R P a)
  have sz : #(univ : Finset (Port n)) = 2*n := by simp [mul_comm]
  rw [sz] at tr
  linarith only [b₀,tr,bA,bB,bC,uc,hn]

noncomputable def chosenBad (P : Pairing n) (h : 0 < defect R P) : Port n :=
  (card_pos.mp h).choose

theorem chosenBad_clash (P : Pairing n) (h : 0 < defect R P) :
    clash R P (chosenBad R P h) := (mem_filter.mp (card_pos.mp h).choose_spec).2

def Repairs (P Q : Pairing n) : Prop :=
  ∃ h : 0 < defect R P, ∃ c, eligible R P (chosenBad R P h) c ∧
    Q = repair P (chosenBad R P h) c

theorem repairs_decrease (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i)
    {P Q : Pairing n} (h : Repairs R P Q) : defect R Q < defect R P := by
  obtain ⟨pos,c,good,rfl⟩ := h
  exact defect_drops R sym P (chosenBad_clash R P pos) good

private theorem eligible_ne (P : Pairing n) {a c : Port n} (h : eligible R P a c) :
    a ≠ c := by
  intro e
  exact h.2.1 (mem_union_left _ (e ▸ around_self R P a.1))

theorem outgoing (P : Pairing n) {d K : ℕ}
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) (hn : K+8*(d+3) ≤ n)
    (pos : 0 < defect R P) (small : defect R P ≤ K) :
    n ≤ #(univ.filter (Repairs R P)) := by
  let a := chosenBad R P pos
  refine (eligible_count R P a reddeg small hn).trans ?_
  apply card_le_card_of_injOn (repair P a)
  · intro c hc
    have good : eligible R P a c := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,⟨pos,c,good,rfl⟩⟩
  · intro c hc y hy e
    have cgood : eligible R P a c := (mem_filter.mp hc).2
    have ygood : eligible R P a y := (mem_filter.mp hy).2
    simpa only [repair_a P (eligible_ne R P cgood),repair_a P (eligible_ne R P ygood)] using
      congrArg (fun Q : Pairing n => mate Q a) e

private def labelsBefore (Q : Pairing n) : Finset (Port n × Port n) :=
  univ.biUnion fun a => ({a} : Finset (Port n)).product
    (univ.filter fun b : Port n => b.1 ∈ around R Q a.1)

private theorem member_labelsBefore (Q : Pairing n) (a b : Port n) :
    (a,b) ∈ labelsBefore R Q ↔ b.1 ∈ around R Q a.1 := by
  simp [labelsBefore]

private theorem labelsBefore_size (Q : Pairing n) (d : ℕ)
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) :
    #(labelsBefore R Q) ≤ n*(4*(d+3)) := by
  unfold labelsBefore
  refine (card_biUnion_le).trans ?_
  calc
    ∑ a : Port n, #(({a} : Finset (Port n)).product
      (univ.filter (fun b : Port n => b.1 ∈ around R Q a.1)))
       ≤ ∑ _ : Port n, 2*(d+3) := by
         apply sum_le_sum
         intro a ha
         change #((({a} : Finset (Port n)) ×ˢ (univ.filter (fun b : Port n => b.1 ∈ around R Q a.1)))) ≤ _
         rw [card_product,card_singleton,one_mul,port_preimage_card]
         exact Nat.mul_le_mul_left _ (around_size R Q d reddeg a.1)
    _ = n*(4*(d+3)) := by simp [Fintype.card_prod]; ring

theorem incoming (Q : Pairing n) {d : ℕ}
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) :
    #(univ.filter (fun P => Repairs R P Q)) ≤ n*(4*(d+3)) := by
  let S := univ.filter (fun P => Repairs R P Q)
  -- The theorem's nontrivial case has a port. If n=0, the source is empty.
  by_cases N : n = 0
  · have emp : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp
      obtain ⟨h,_,_,_⟩ := (mem_filter.mp hp).2
      simp [defect,N] at h
    change #S ≤ _
    simp [emp]
  · have hN : 0 < n := Nat.pos_of_ne_zero N
    let name' : Pairing n → Port n × Port n := fun P =>
      if h : 0 < defect R P then
        (chosenBad R P h,mate P (chosenBad R P h))
      else ((⟨0,hN⟩,false),(⟨0,hN⟩,false))
    have recover (P : Pairing n) (hP : P ∈ S) :
        P = swapPorts Q (name' P).2 (mate Q (name' P).1) := by
      obtain ⟨pos,c,good,eq⟩ := (mem_filter.mp hP).2
      simp only [name',dite_eq_left pos]
      rw [eq]
      exact (repair_recover P (eligible_ne R P good)).symm
    refine (card_le_card_of_injOn name' ?_ ?_).trans (labelsBefore_size R Q d reddeg)
    · intro P hP
      obtain ⟨pos,c,good,eq⟩ := (mem_filter.mp hP).2
      change name' P ∈ labelsBefore R Q
      simp only [name',dite_eq_left pos,member_labelsBefore]
      rw [eq]
      exact old_claim_visible R P (chosenBad_clash R P pos) good
    · intro P hP T hT eq
      rw [recover P hP,recover T hT,eq]

theorem clean_from_mean
    (sym : ∀ ⦃i j : Fin n⦄, R i j → R j i) {d μ : ℕ}
    (reddeg : ∀ v, #(univ.filter (R v)) ≤ d) (hn : 2*μ+8*(d+3) ≤ n) (pos : 0 < n)
    (mean : ∑ P : Pairing n, defect R P ≤ μ * Fintype.card (Pairing n)) :
    Fintype.card (Pairing n) ≤
      (2*(4*(d+3)+1)^(2*μ)) * #(univ.filter (fun P : Pairing n => ∀ x, ¬clash R P x)) := by
  have filled : defectLayer (defect R) 0 = univ.filter (fun P : Pairing n => ∀ x, ¬clash R P x) := by
    ext P
    simp only [defectLayer,mem_filter,mem_univ,true_and,defect,card_eq_zero,filter_eq_empty_iff]
    simp
  rw [← filled]
  apply defectZero_positive_fraction (defect R) (Repairs R) (L:=n) (μ:=μ) pos (by omega) mean
  · exact fun h => repairs_decrease R sym h
  · exact fun P h ht => outgoing R P reddeg hn h ht
  · exact fun Q _ => incoming R Q reddeg

#print axioms clean_from_mean
end Response.Regular.DotOuter.Blue
