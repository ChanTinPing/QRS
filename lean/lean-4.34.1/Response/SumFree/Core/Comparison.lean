module

public import Response.SumFree.Core.Messages
@[expose] public section

namespace Response.SumFree
open Finset
noncomputable section
structure ReadBill (L : Type) where
  visits : L → ℝ
  mask : ℝ
  depth : ℝ
  collision : ℝ

namespace ReadBill
variable {L V : Type} [DecidableEq L] [Fintype V] [Nonempty V]

def total (a : ReadBill L) := a.mask+a.depth+a.collision

structure Covers (a : ReadBill L) (p : ClockRead L V (Option Bool)) : Prop where
  visit : ∀ y, p.visits y ≤ a.visits y
  loss : p.charge ≤ a.total

def stop (mask depth : ℝ) : ReadBill L := ⟨fun _ => 0,mask,depth,0⟩

def average (f : V → ReadBill L) : ReadBill L :=
  ⟨fun y => (∑ v, (f v).visits y) / Fintype.card V,
    (∑ v, (f v).mask) / Fintype.card V,
    (∑ v, (f v).depth) / Fintype.card V,
    (∑ v, (f v).collision) / Fintype.card V⟩

def record (x : L) (b : ReadBill L) : ReadBill L :=
  ⟨fun y => (if x = y then 1 else 0) + b.visits y,b.mask,b.depth,b.collision+b.visits x⟩

theorem record_covers (x : L) (p : V → ClockRead L V (Option Bool))
    (b : V → ReadBill L) (h : ∀ v, (b v).Covers (p v)) :
    (record x (average b)).Covers (.ask x p) := by
  constructor
  · intro y
    rw [ClockRead.visits]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (sum_le_sum (fun v _ => (h v).visit y)) (by positivity : 0 ≤ (Fintype.card V : ℝ))) _
  · rw [ClockRead.charge_ask]
    refine (div_le_div_of_nonneg_right (sum_le_sum
      (fun v _ => add_le_add (h v).loss ((h v).visit x))) (by positivity : 0 ≤ (Fintype.card V : ℝ))).trans_eq ?_
    simp [total,record,average,sum_add_distrib,add_div,add_assoc]

def loadBill (k : (L → V) → ReadBill L) : List L → (L → V) → ReadBill L
  | [], env => k env
  | x :: xs, env => record x (average (fun v => loadBill k xs (Function.update env x v)))

theorem load_covers (p : (L → V) → ClockRead L V (Option Bool))
    (b : (L → V) → ReadBill L) (xs : List L) (env : L → V)
    (h : ∀ r, (b r).Covers (p r)) :
    (loadBill b xs env).Covers (ClockRead.load p xs env) := by
  induction xs generalizing env with
  | nil => exact h _
  | cons x xs ih =>
    rw [loadBill,ClockRead.load]
    exact record_covers x _ _ (fun _ => ih _)

variable [Fintype L]

def sequence (a b : ReadBill L) (t : ℝ) : ReadBill L :=
  ⟨fun y => a.visits y+t*b.visits y,a.mask+t*b.mask,a.depth+t*b.depth,
    a.collision+t*b.collision+∑ y, a.visits y*b.visits y⟩

theorem sequence_covers (a b : ReadBill L) (p q : ClockRead L V (Option Bool))
    (ha : a.Covers p) (hb : b.Covers q) (t : ℝ) (ht : p.draw failed ≤ t) :
    (sequence a b t).Covers (p.continueWith (ClockRead.proceed q)) := by
  have hn := (p.draw_nonneg failed failure_nonneg).trans ht
  constructor
  · intro y
    rw [ClockRead.visits_continue]
    exact add_le_add (ha.visit y) (mul_le_mul ht (hb.visit y) (q.visits_nonneg y) hn)
  · have he : ∀ y : L, p.visits y * q.visits y ≤ a.visits y * b.visits y :=
      fun y => mul_le_mul (ha.visit y) (hb.visit y) (q.visits_nonneg y)
        ((p.visits_nonneg y).trans (ha.visit y))
    refine (p.charge_continue q).trans ?_
    refine (add_le_add (add_le_add ha.loss (mul_le_mul ht hb.loss q.charge_nonneg hn))
      (sum_le_sum (fun y _ => he y))).trans_eq ?_
    unfold total sequence
    dsimp
    ring

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace ReadBill
variable {H : Type} [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def agendaBill (b : Event H → ReadBill H) (q : Event H → ℝ) : List (Event H) → ReadBill H
  | [] => stop 0 0
  | e :: es => sequence (b e) (agendaBill b q es) (1-q e)

theorem agenda_covers (child : Event H → ClockRead H (Fin m) (Option Bool))
    (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H))
    (h : ∀ e ∈ es, (b e).Covers (child e) ∧ Bracket (child e) (q e)) :
    (agendaBill b q es).Covers (runAgenda child es) := by
  induction es with
  | nil =>
    constructor <;> simp [agendaBill,runAgenda,total,stop,ClockRead.visits,
      ClockRead.charge,ClockRead.pairs,ClockRead.draw,aborted]
  | cons e es ih =>
    obtain ⟨ha,hh⟩ := h e (by simp)
    rw [agendaBill,runAgenda]
    exact sequence_covers _ _ _ _ ha (ih (fun a ha => h a (by simp [ha]))) _ hh.reject

variable [AddCommGroup H]

def tests (s : Finset H) :
    ℕ → Finset H → Finset H → (H → Fin m) → ReadBill H
  | 0, _, _, _ => stop 0 1
  | k+1, T, P, env =>
    if safeMask s T P then
      loadBill (fun r => agendaBill
        (fun e => tests s k e.2 (insert e.1 e.2) r)
        (childMass (idealMessage m s) r) (agenda s r T)) (slots s T P) env
    else stop 1 0

theorem tests_covers (s T P : Finset H) (env : H → Fin m) (k : ℕ) :
    (tests s k T P env).Covers (adaptive s (safeMask s) k T P env) := by
  induction k generalizing T P env with
  | zero =>
    constructor <;> simp [tests,adaptive,total,stop,ClockRead.visits,ClockRead.charge,
      ClockRead.pairs,ClockRead.draw,aborted]
  | succ k ih =>
    rw [tests,adaptive]
    split
    case isFalse =>
      constructor <;> simp [total,stop,ClockRead.visits,ClockRead.charge,
        ClockRead.pairs,ClockRead.draw,aborted]
    apply load_covers
    intro r
    apply agenda_covers
    intro e he
    have ha := ((mem_agenda _ _ _ _).mp he).2
    exact ⟨ih _ _ _,adaptive_bracket s _ _ r _ (tree_valid s _ (ideal_rows s))
      (.inr fun y hy => ⟨e.1,mem_insert_self _ _,ha y hy⟩) k⟩

def root (m k : ℕ) (s : Finset H) (x : H) :=
  record x (average (fun u : Fin m => tests s k {x} ∅ (fun _ => u)))

theorem grid_bound (k : ℕ) (s : Finset H) (x : H) :
    gridLoss m k s x ≤ (root m k s x).total := by
  unfold gridLoss gridPay gridTree
  refine (ClockRead.prune_charge _ ∅).trans ?_
  rw [sum_empty,add_zero]
  exact (record_covers x _ _ (fun v => tests_covers s {x} ∅ (fun _ => v) k)).loss

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def readRate (m depth : ℕ) (guard : ℕ → Finset H → Prop) (j : ℕ) (f : ReadBill H → ℝ) :=
  restricted guard (badRate (fun s x => f (ReadBill.root m depth s x))) j 0 ∅

theorem readRate_add (m depth : ℕ) (guard : ℕ → Finset H → Prop) (j : ℕ)
    (f g : ReadBill H → ℝ) :
    readRate m depth guard j (fun b => f b+g b) =
      readRate m depth guard j f + readRate m depth guard j g := by
  let a := badRate (fun s x => f (ReadBill.root m depth s x))
  let b := badRate (fun s x => g (ReadBill.root m depth s x))
  have he : badRate (fun s x => f (ReadBill.root m depth s x)+g (ReadBill.root m depth s x)) =
      fun s => a s+1*b s := by
    funext s
    simp [a,b,badRate,sum_add_distrib,add_div]
  unfold readRate
  rw [he,restricted_linear,one_mul]

theorem rate_of_read_counts {m : ℕ} [NeZero m] (depth : ℕ)
    (guard : ℕ → Finset H → Prop) (j : ℕ) :
    restricted guard (badRate (gridLoss m depth)) j 0 ∅ ≤
      readRate m depth guard j ReadBill.mask + readRate m depth guard j ReadBill.depth +
        readRate m depth guard j ReadBill.collision := by
  rw [← readRate_add,← readRate_add]
  apply restricted_mono
  intro t
  exact div_le_div_of_nonneg_right (sum_le_sum
    (fun x _ => ReadBill.grid_bound depth t x)) (by positivity)

theorem bennett_of_read_counts
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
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
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1)
    (hl : ∀ᶠ k in Filter.atTop,
      let r₀ := readRate (M k) (depth k) (trackingGuard r g k) (cutoff r k)
      r₀ ReadBill.mask ≤ 1/(16*d k) ∧ r₀ ReadBill.depth ≤ 1/(16*d k) ∧
        r₀ ReadBill.collision ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_spectral_host r p d g depth M hr hsmall hscale hsize hbad hc ?_
  filter_upwards [hl,hsize] with k hk hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  refine (rate_of_read_counts (depth k) _ _).trans ?_
  obtain ⟨h₁,h₂,h₃⟩ := hk
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  ring

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ}

def cascade (q f : Event H → ℝ) : List (Event H) → ℝ
  | [] => 0
  | e :: es => f e + (1-q e)*cascade q f es

def earlierProduct (r : H → Fin m) (q : Event H → ℝ)
    (S : Finset (Event H)) (e : Event H) :=
  ∏ a ∈ S, if activation r a < activation r e then 1-q a else 1

theorem cascade_bound (r : H → Fin m) (q f : Event H → ℝ) (es : List (Event H))
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1) (hf : ∀ e ∈ es, 0 ≤ f e)
    (hn : es.Nodup) (ho : es.Pairwise (fun a b => activation r a ≤ activation r b)) :
    cascade q f es ≤ ∑ e ∈ es.toFinset, earlierProduct r q es.toFinset e * f e := by
  induction es with
  | nil => simp [cascade]
  | cons e es ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hord,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨ha,hb⟩ := hq e (by simp)
    have hh := ih (fun a h => hq a (by simp [h])) (fun a h => hf a (by simp [h])) hn ho
    have he : e ∉ es.toFinset := by simpa using hne
    have ht : earlierProduct r q (insert e es.toFinset) e = 1 := by
      apply prod_eq_one
      intro a h
      split
      · rename_i hlt
        exfalso
        rcases mem_insert.mp h with rfl | h
        · exact lt_irrefl _ hlt
        exact not_lt.mpr (hord _ (List.mem_toFinset.mp h)) hlt
      · rfl
    rw [cascade,List.toFinset_cons,sum_insert he,ht,one_mul]
    apply add_le_add_right
    apply (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro a h
    have hp : 0 ≤ earlierProduct r q es.toFinset a := by
      apply prod_nonneg
      intro b h'
      split
      · exact sub_nonneg.mpr (hq b (List.mem_cons_of_mem _ (List.mem_toFinset.mp h'))).2
      · norm_num
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf a (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
    unfold earlierProduct
    rw [prod_insert he]
    apply mul_le_mul_of_nonneg_right _ hp
    split
    · exact le_rfl
    exact sub_le_self _ ha

namespace ReadBill
variable [Fintype H]

omit [DecidableEq H] in
theorem agenda_mask (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) :
    (agendaBill b q es).mask = cascade q (fun e => (b e).mask) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

omit [DecidableEq H] in
theorem agenda_depth (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) :
    (agendaBill b q es).depth = cascade q (fun e => (b e).depth) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

omit [DecidableEq H] in
theorem agenda_visits (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H)) (y : H) :
    (agendaBill b q es).visits y = cascade q (fun e => (b e).visits y) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [agendaBill,sequence,cascade,ih]

end ReadBill

variable [Fintype H] [AddCommGroup H]

theorem active_rows (s T P : Finset H) (r : H → Fin m) (h : Ready T P r) :
    (agenda s r T).toFinset = (rows s T P).filter (fun e => ∀ y ∈ e.2, r y < r e.1) := by
  classical
  ext e
  rw [List.mem_toFinset,mem_agenda,mem_filter,rows,mem_filter,possibilities,mem_filter]
  constructor
  · rintro ⟨⟨hx,hc⟩,hlt⟩
    refine ⟨⟨⟨mem_univ _,hx,hc⟩,?_⟩,hlt⟩
    intro eq
    rcases h with rfl | h
    · exact ((insert_nonempty _ _).ne_empty) eq
    obtain ⟨y,hy,hl⟩ := h _ hx
    rw [← eq] at hy
    rcases mem_insert.mp hy with e'|hy
    · exact lt_irrefl _ (by rwa [e'] at hl)
    · exact (not_lt.mpr hl.le) (hlt _ hy)
  exact fun h' => ⟨h'.1.1.2,h'.2⟩

theorem agenda_nodup (s T : Finset H) (r : H → Fin m) : (agenda s r T).Nodup := by
  classical
  unfold agenda
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ}

def clampRank (r : H → Fin m) (t : ℕ) (x : H) : Fin m :=
  ⟨min t (r x).val,(min_le_right _ _).trans_lt (r x).isLt⟩

theorem earlier_factor (s T P : Finset H) (r env : H → Fin m) (M : Message H m)
    (h : Ready T P r) (he : ∀ x ∈ T, r x = env x) (e : Event H) :
    earlierProduct r (childMass M r) (agenda s r T).toFinset e =
      ∏ a ∈ rows s T P, rawGate M (clampRank env (activation r e) a.1) a r := by
  classical
  rw [earlierProduct,active_rows s T P r h,prod_filter]
  apply prod_congr rfl
  intro a ha
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp ha).1).2
  have hi : (∀ y ∈ a.2, r y < clampRank env (activation r e) a.1) ↔
      activation r a < activation r e ∧ ∀ y ∈ a.2, r y < r a.1 := by
    have hl : activation r a < activation r e ↔ ∀ y ∈ a.2, (r y).val < activation r e := by
      constructor
      · intro h y hy
        exact lt_of_le_of_lt (Finset.le_sup (f := fun y => (r y).val) hy) h
      intro h
      obtain ⟨y,hy,heq⟩ := exists_mem_eq_sup a.2 hc.nonempty (fun y => (r y).val)
      exact heq.trans_lt (h y hy)
    rw [he a.1 hx,hl]
    simp only [Fin.lt_def,clampRank,lt_min_iff,forall_and]
  unfold rawGate
  by_cases hm : ∀ y ∈ a.2, r y < clampRank env (activation r e) a.1
  · obtain ⟨h₁,h₂⟩ := hi.mp hm
    rw [prod_ite_of_true hm]
    simp only [h₁,ite_true,childMass]
    split
    · rfl
    · contradiction
  have hh := mt hi.mpr hm
  push Not at hm
  obtain ⟨y,hy,hl⟩ := hm
  rw [prod_eq_zero hy (by simp [not_lt.mpr hl]),sub_zero]
  split
  next h => simp [show ¬ activation r a < activation r e from fun h' => hh ⟨h',h⟩]
  rfl

theorem local_average (s T P : Finset H) (env : H → Fin m)
    (F : Event H → (H → Fin m) → ℝ) (hd : (slots s T P).Nodup)
    (h : ∀ e ∈ rows s T P, ∀ t u, (∀ y ∈ e.2, t y = u y) → F e t = F e u) :
    batch (fun r => ∏ e ∈ rows s T P, F e r) (slots s T P) env =
      ∏ e ∈ rows s T P, batch (F e) e.2.toList env := by
  let E := (rows s T P).toList
  have he : ∀ e ∈ E, ∀ t u, (∀ y ∈ e.2.toList, t y = u y) → F e t = F e u := by
    intro e hm t u hu
    exact h _ (mem_toList.mp hm) t u (fun y hy => hu _ (mem_toList.mpr hy))
  have h' := batch_product E (fun e => e.2.toList) F
    (fun e => batch (F e) e.2.toList env) he
    (fun e hm r => batch_fresh _ _ _ _ (he e hm)) hd env
  simpa [E,slots,rows] using h'

variable [NeZero m]

theorem batch_marked (s T P : Finset H) (env time : H → Fin m) (M : Message H m)
    (e : Event H) (he : e ∈ rows s T P) (hd : (slots s T P).Nodup)
    (f : (H → Fin m) → ℝ) (hf : ∀ t u, (∀ y ∈ e.2, t y = u y) → f t = f u) :
    batch (fun r => f r * ∏ a ∈ (rows s T P).erase e, rawGate M (time a.1) a r)
      (slots s T P) env =
      batch f e.2.toList env * ∏ a ∈ (rows s T P).erase e, gate M (time a.1) a := by
  let F := fun a : Event H => if a = e then f else rawGate M (time a.1) a
  have hh : ∀ a ∈ rows s T P, ∀ t u, (∀ y ∈ a.2, t y = u y) → F a t = F a u := by
    intro a _ t u h
    by_cases ha : a = e
    · subst a
      simpa [F] using hf t u h
    simp [F,ha,rawGate]
    apply prod_congr rfl
    intro y hy
    rw [h y hy]
  have hi : ∀ r, (∏ a ∈ rows s T P, F a r) =
      f r * ∏ a ∈ (rows s T P).erase e, rawGate M (time a.1) a r := by
    intro r
    rw [← mul_prod_erase _ _ he]
    simp only [F,ite_true]
    congr 1
    apply prod_congr rfl
    intro a ha
    simp [(mem_erase.mp ha).1]
  have hc := local_average s T P env F hd hh
  simp only [hi] at hc
  rw [hc,← mul_prod_erase _ _ he]
  congr 1
  · simp [F]
  apply prod_congr rfl
  intro a ha
  simp [F,(mem_erase.mp ha).1]
  unfold rawGate gate
  rw [batch_complement]
  congr 1
  exact batch_singletons a.2 (fun y v => if v < time a.1 then M (insert a.1 a.2) y v else 0) env

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem batch_sum {L V A : Type} [DecidableEq L] [Fintype V] (S : Finset A)
    (F : A → (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun r => ∑ a ∈ S, F a r) xs env = ∑ a ∈ S, batch (F a) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    simp only [batch,ih,← sum_div]
    rw [sum_comm]

variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ} [NeZero m]

def markedValue (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ)
    (e : Event H) (t : ℕ) (r : H → Fin m) :=
  if activation r e = t ∧ t < (env e.1).val then f e r else 0

def markedTerm (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (e : Event H) (t : ℕ) (r : H → Fin m) :=
  markedValue env f e t r * ∏ a ∈ (rows s T P).erase e, rawGate M (clampRank env t a.1) a r

omit [NeZero m] [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem marked_local (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ)
    (e : Event H) (t : ℕ)
    (hf : ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (a b : H → Fin m) (h : ∀ y ∈ e.2, a y = b y) :
    markedValue env f e t a = markedValue env f e t b := by
  have he : activation a e = activation b e := by
    apply Finset.sup_congr rfl
    intro y hy
    rw [h y hy]
  simp [markedValue,he,hf a b h]

omit [NeZero m] in
theorem marked_row (s T P : Finset H) (env r : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (e : Event H) (he : e ∈ rows s T P)
    (h : Ready T P r) (hr : ∀ x ∈ T, r x = env x) :
    (∑ t ∈ range m, markedTerm s T P env M f e t r) =
      if ∀ y ∈ e.2, r y < r e.1 then
        earlierProduct r (childMass M r) (agenda s r T).toFinset e * f e r else 0 := by
  classical
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  obtain ⟨y,hy,hh⟩ := exists_mem_eq_sup e.2 hc.nonempty (fun y => (r y).val)
  change activation r e = (r y).val at hh
  have ht : activation r e ∈ range m := mem_range.mpr (hh.trans_lt (r y).isLt)
  rw [sum_eq_single_of_mem _ ht]
  · have hi : activation r e < (env e.1).val ↔ ∀ z ∈ e.2, r z < r e.1 := by
      rw [← hr _ hx]
      constructor
      · intro h z hz
        change (r z).val < (r e.1).val
        exact lt_of_le_of_lt (Finset.le_sup (f := fun z => (r z).val) hz) h
      intro h
      exact hh.trans_lt (h y hy)
    have hg : rawGate M (clampRank env (activation r e) e.1) e r = 1 := by
      have hn : ¬ r y < clampRank env (activation r e) e.1 := by
        rw [Fin.lt_def,hh]
        exact not_lt.mpr (min_le_left _ _)
      unfold rawGate
      rw [prod_eq_zero hy (by simp [hn]),sub_zero]
    rw [earlier_factor s T P r env M h hr,← mul_prod_erase _ _ he,hg,one_mul]
    unfold markedTerm markedValue
    simp only [true_and,hi]
    split
    · exact mul_comm _ _
    · exact zero_mul _
  · intro t _ hne
    simp [markedTerm,markedValue,Ne.symm hne]

omit [NeZero m] in
theorem cascade_pointwise (s T P : Finset H) (env r : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, 0 ≤ f e r) (h : Ready T P r) (hr : ∀ x ∈ T, r x = env x) :
    cascade (childMass M r) (fun e => f e r) (agenda s r T) ≤
      ∑ e ∈ rows s T P, ∑ t ∈ range m, markedTerm s T P env M f e t r := by
  classical
  have hq : ∀ e ∈ agenda s r T, 0 ≤ childMass M r e ∧ childMass M r e ≤ 1 :=
    fun e _ => unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)
  have hfn : ∀ e ∈ agenda s r T, 0 ≤ f e r := by
    intro e he
    rw [← List.mem_toFinset,active_rows s T P r h] at he
    exact hf e (mem_filter.mp he).1
  refine (cascade_bound r _ _ _ hq hfn (agenda_nodup _ _ _) (agenda_ordered _ _ _)).trans_eq ?_
  symm
  refine (sum_congr rfl (fun e he => marked_row s T P env r M f e he h hr)).trans ?_
  rw [← sum_filter,← active_rows s T P r h]

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [AddCommGroup H] [Fintype H] {m : ℕ} [NeZero m]

def raceKernel (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) :=
  ∑ e ∈ rows s T P, ∑ t ∈ range m, batch (markedValue env f e t) e.2.toList env *
    ∏ a ∈ (rows s T P).erase e, gate M (clampRank env t a.1) a

theorem batch_cascade (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r)
    (hlocal : ∀ e ∈ rows s T P, ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (h : Ready T P env) (hd : (slots s T P).Nodup)
    (hs : ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P) :
    batch (fun r => cascade (childMass M r) (fun e => f e r) (agenda s r T)) (slots s T P) env ≤
      raceKernel s T P env M f := by
  trans batch (fun r => ∑ e ∈ rows s T P, ∑ t ∈ range m, markedTerm s T P env M f e t r)
    (slots s T P) env
  · apply batch_mono
    intro r hr
    have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hs y h).1 hy
    have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hs y h).2 hy
    have hready : Ready T P r := by
      rcases h with he|he
      · exact .inl he
      right
      intro x hx
      obtain ⟨y,hy,hl⟩ := he _ hx
      exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
    exact cascade_pointwise s T P env r M f hM (fun e he => hf e he r) hready ht
  apply le_of_eq
  unfold raceKernel
  rw [batch_sum]
  apply sum_congr rfl
  intro e he
  rw [batch_sum]
  apply sum_congr rfl
  intro t _
  exact batch_marked s T P env (clampRank env t) M e he hd _
    (marked_local env f e t (hlocal e he))

theorem raceKernel_drop (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (f : Event H → (H → Fin m) → ℝ) (hM : ValidMessage s M)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r) (hs : SafeRows s T)
    (hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ gate M u e) :
    raceKernel s T P env M f ≤
      ∑ e ∈ rows s T P, ∑ t ∈ range m, batch (markedValue env f e t) e.2.toList env *
        (2*∏ x ∈ T, M P x (clampRank env t x)) := by
  apply sum_le_sum
  intro e he
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left
  · rw [← message_rows s T P (clampRank env t) M hM hs,← mul_prod_erase _ _ he]
    have hp : 0 ≤ ∏ a ∈ (rows s T P).erase e, gate M (clampRank env t a.1) a :=
      prod_nonneg (fun a _ => (gate_bounds M _ a hM.bounds).1)
    nlinarith [mul_le_mul_of_nonneg_right (hg e he (clampRank env t e.1)) hp]
  rw [← batch_const (0 : ℝ) e.2.toList env]
  apply batch_mono
  intro r _
  unfold markedValue
  split
  · exact hf _ he _
  · exact le_rfl

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} {m : ℕ}

theorem cascade_mono (q f g : Event H → ℝ) (es : List (Event H))
    (hq : ∀ e ∈ es, q e ≤ 1) (h : ∀ e ∈ es, f e ≤ g e) :
    cascade q f es ≤ cascade q g es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [cascade,cascade]
    exact add_le_add (h _ (by simp)) (mul_le_mul_of_nonneg_left
      (ih (fun a ha => hq a (by simp [ha])) (fun a ha => h a (by simp [ha])))
      (sub_nonneg.mpr (hq e (by simp))))

namespace ReadBill
variable [DecidableEq H]

theorem load_depth {V : Type} [Fintype V] (b : (H → V) → ReadBill H) (xs : List H) (env : H → V) :
    (loadBill b xs env).depth = batch (fun r => (b r).depth) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp [loadBill,record,average,batch,ih]

theorem load_mask {V : Type} [Fintype V] (b : (H → V) → ReadBill H) (xs : List H) (env : H → V) :
    (loadBill b xs env).mask = batch (fun r => (b r).mask) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp [loadBill,record,average,batch,ih]

variable [AddCommGroup H] [Fintype H] [NeZero m]

theorem depth_step (s T P : Finset H) (env : H → Fin m) (k : ℕ)
    (f : Event H → (H → Fin m) → ℝ)
    (hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e r)
    (hl : ∀ e ∈ rows s T P, ∀ a b, (∀ y ∈ e.2, a y = b y) → f e a = f e b)
    (h : Ready T P env) (hs : safeMask s T P = true)
    (hh : ∀ e ∈ rows s T P, ∀ r, (∀ y ∈ e.2, r y < r e.1) →
      (tests s k e.2 (insert e.1 e.2) r).depth ≤ f e r) :
    (tests s (k+1) T P env).depth ≤ raceKernel s T P env (idealMessage m s) f := by
  classical
  rw [tests]
  split
  case isFalse => contradiction
  rw [load_depth]
  simp only [safeMask,decide_eq_true_eq] at hs
  obtain ⟨_,hd,hf'⟩ := hs
  have hM := tree_valid (m := m) s _ (ideal_rows s)
  refine le_trans ?_ (batch_cascade s T P env _ f hM hf hl h hd hf')
  apply batch_mono
  intro r hr
  rw [agenda_depth]
  apply cascade_mono
  · intro e _
    exact (unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)).2
  intro e he
  have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf' y h).1 hy
  have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf' y h).2 hy
  have hready : Ready T P r := by
    rcases h with he|he
    · exact .inl he
    right
    intro x hx
    obtain ⟨y,hy,hl⟩ := he _ hx
    exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
  rw [← List.mem_toFinset,active_rows s T P r hready] at he
  exact hh e (mem_filter.mp he).1 r (mem_filter.mp he).2

end ReadBill
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

def weight (h : ℝ) (i : ℕ) := 1+h*i

theorem weight_pos {h : ℝ} (hh : 0 ≤ h) (i : ℕ) : 0 < weight h i := by
  unfold weight
  positivity

theorem weight_mono {h : ℝ} (hh : 0 ≤ h) : Monotone (weight h) :=
  fun _ _ hij => add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hh) _

theorem scalar_lower {h ρ : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ ρ) (i : ℕ) :
    weight h i ≤ exp (scalarGrid ρ h i + ρ*(scalarGrid ρ h i)^2) := by
  induction i with
  | zero => simp [weight,scalarGrid]
  | succ i ih =>
    let z := scalarGrid ρ h i
    let t := h * flux ρ z
    have hz : 0 ≤ z := scalar_increase hh _
    have ht : 0 ≤ t := mul_nonneg hh (exp_pos _).le
    have he : exp (z+ρ*z^2)*t = h := by
      unfold t flux
      rw [mul_left_comm,← exp_add]
      ring_nf
      simp
    have hc : z+ρ*z^2 + t ≤ z+t+ρ*(z+t)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz (le_add_of_nonneg_right ht) 2) hr]
    rw [scalarGrid]
    refine le_trans ?_ (exp_le_exp.mpr hc)
    rw [exp_add (z+ρ*z^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
    rw [mul_add,he,mul_one]
    change weight h i ≤ exp (z+ρ*z^2) at ih
    unfold weight at *
    rw [Nat.cast_succ]
    linarith

theorem scalar_survival {h ρ : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ ρ) (i : ℕ) :
    flux ρ (scalarGrid ρ h i) ≤ 1 / weight h i := by
  rw [flux,← neg_add',exp_neg,← one_div]
  exact one_div_le_one_div_of_le (weight_pos hh i) (scalar_lower hh hr i)

theorem weight_harmonic {h : ℝ} (hh : 0 ≤ h) (i : ℕ) :
    h * (∑ j ∈ range (i+1), 1 / weight h j) ≤ h + log (weight h i) := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    have hp := weight_pos hh i
    have hq := weight_pos hh (i+1)
    have he := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at he
    have hd : weight h i / weight h (i+1) - 1 = -h/weight h (i+1) := by
      field_simp
      unfold weight
      push_cast
      ring
    rw [hd,neg_div] at he
    rw [sum_range_succ _ (i+1),mul_add,← mul_div_assoc,mul_one]
    linarith

theorem weight_power {h : ℝ} (hh : 0 ≤ h) (i a : ℕ) :
    ((a:ℝ)+1)*h * (∑ j ∈ range i, weight h j ^ a) ≤ weight h i^(a+1)-1 := by
  have hi : ∀ j, ((a:ℝ)+1)*h * weight h j ^ a ≤ weight h (j+1)^(a+1)-weight h j^(a+1) := by
    intro j
    have hp := weight_pos hh j
    have ht := one_add_mul_le_pow (show -2 ≤ h / weight h j by
      linarith [div_nonneg hh hp.le]) (a+1)
    have hc := mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le (a+1))
    rw [← mul_pow] at hc
    have he : (1+h/weight h j)*weight h j = weight h (j+1) := by
      rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
      unfold weight
      push_cast
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul,pow_succ (weight h j)] at hc
    have haux : ((a:ℝ)+1) * (h/weight h j) * (weight h j^a*weight h j) =
        ((a:ℝ)+1)*h*weight h j^a := by field_simp
    rw [haux] at hc
    rw [pow_succ (weight h j)]
    linarith
  rw [mul_sum]
  refine (sum_le_sum (fun j _ => hi j)).trans_eq ?_
  rw [sum_range_sub (fun j => weight h j^(a+1))]
  simp [weight]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

structure PathHost (s : Finset H) (m : ℕ) (d E D C : ℝ) : Prop where
  positive : 0 < d
  binary : 0 ≤ E
  triple : 0 ≤ D
  factor : 1 ≤ C
  degrees : ∀ v ∈ ordinarySet s, graphDegree s v ≤ E ∧ 2*tripleDegree s v ≤ D
  gate : ∀ x e, e ∈ idealHost s ∅ x → ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e
  survival : ∀ x ∈ ordinarySet s, ∀ P u,
    idealMessage m s P x u ≤ C/weight (d/m) u.val

namespace HostBounds
variable {s : Finset H} {O : Oscillation (ordinarySet s)} {d ρ Z : ℝ}
variable (B : HostBounds s O d ρ Z)

theorem survival (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z)
    (hm : |O.mean (δrow (idealMessage m s) d ρ u.val)| ≤ 1)
    (hx : ∀ v ∈ ordinarySet s, |δrow (idealMessage m s) d ρ u.val v| ≤ 1)
    (v : H) (hv : v ∈ ordinarySet s) :
    idealMessage m s ∅ v u ≤ exp (2+B.R)/weight (d/m) u.val := by
  let z := scalarGrid ρ (d/m) u.val
  let x := δrow (idealMessage m s) d ρ u.val
  let μ := O.mean x
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hs : -μ*(1+2*ρ*z+ρ*μ) ≤ 2 := by
    have ht : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
    obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
    have h : 0 ≤ 1+2*ρ*z+ρ*μ ∧ 1+2*ρ*z+ρ*μ ≤ 2 := by
      constructor <;> nlinarith [mul_nonneg B.mix hz,
        mul_le_mul_of_nonneg_left ha B.mix,mul_le_mul_of_nonneg_left hb B.mix]
    exact (mul_le_of_le_one_left h.1 (by linarith)).trans h.2
  obtain ⟨hp,hlog⟩ := B.profile_error u hZ hx v hv
  have hdeg := B.degree v hv z μ hz hZ hm
  have hl := profile_sum (d := d) s v hz hZ hx hm
  have hr := (B.centered x hm hx).2 v hv
  apply le_trans _ (show exp (2+B.R)*flux ρ z ≤ exp (2+B.R)/weight (d/m) u.val by
    simpa [div_eq_mul_inv,z] using mul_le_mul_of_nonneg_left
      (scalar_survival (show 0 ≤ d/m by positivity) B.mix u.val) (exp_pos (2+B.R)).le)
  rw [flux,← exp_add,← log_le_iff_le_exp hp]
  have hg := neg_le_abs (hostSum s (centeredGraph d μ x) v)
  rw [abs_le] at hlog hdeg hl
  change |hostSum s (centeredGraph d μ x) v| + hostSum s (tripleEnvelope d Z μ x) v + 2*B.a ≤ B.R at hr
  change -(B.a) ≤ log _ + hostSum s (profile d z x) v ∧ log _ + hostSum s (profile d z x) v ≤ B.a at hlog
  linarith

end HostBounds
namespace SpectralHost
variable {s : Finset H} {d ρ Z : ℝ} (B : SpectralHost s d ρ Z)

theorem path_host (mesh : d/m * exp 2 * 2 ≤ 1)
    (hZ : scalarGrid ρ (d/m) m ≤ Z)
    (small : (((ordinarySet s).card : ℝ)^B.p⁻¹+1) *
      (B.ε * exp ((3*exp (2+B.radius)*B.κ)*Z)) ≤ 1) :
    PathHost s m d B.E B.D (2*exp (2+B.radius)) := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  have hz := B.horizon
  have he : 0 ≤ B.E := by
    obtain ⟨v,hv⟩ := B.nonempty
    exact (show 0 ≤ graphDegree s v from Nat.cast_nonneg _).trans (B.degrees v hv).1
  have hr : 0 ≤ B.radius := by
    have := B.error
    have := B.cap
    unfold radius
    positivity
  let b := B.bounds.toBudget mesh hZ small
  let M := idealMessage m s
  have hg : ∀ x e, e ∈ idealHost s ∅ x → ∀ u, 1/2 ≤ gate M u e := by
    intro x e he u
    have hu := b.inside u.val u.isLt.le (b.propagate _ u.isLt.le)
    have ht := (scalar_mono (ρ := ρ) hh u.isLt.le).trans hZ
    have hc : ∀ v ∈ ordinarySet s, cumulative M ∅ v u.val ≤ (Z+1)/d := by
      intro v hv
      rw [le_div_iff₀ hd]
      have h : |d * cumulative M ∅ v u.val - scalarGrid ρ (d/m) u.val| ≤ 1 := hu.2 v hv
      linarith [(abs_le.mp h).2]
    have hb : 0 ≤ (Z+1)/d := by positivity
    have hv := small_gate s x u (by positivity : 0 ≤ 2*((Z+1)/d)) (by linarith [B.sparse])
      (fun P y hy => (parent_integral s hb B.sparse _ u.isLt.le hc P y hy).2.2) e he
    exact (show 1/2 ≤ 1-2*((Z+1)/d) by linarith [B.sparse]).trans hv
  refine ⟨hd,he,B.cap.le,by linarith [one_le_exp (show 0 ≤ 2+B.radius by linarith)],
    fun v hv => ⟨(B.degrees v hv).1,(B.degrees v hv).2.1⟩,hg,?_⟩
  intro x hx P u
  have hu := b.inside u.val u.isLt.le (b.propagate _ u.isLt.le)
  have ht := (scalar_mono (ρ := ρ) hh u.isLt.le).trans hZ
  have hs : M ∅ x u ≤ exp (2+B.radius)/weight (d/m) u.val :=
    B.bounds.survival u ht hu.1 hu.2 x hx
  have hp : (1-1/2) * M P x u ≤ M ∅ x u :=
    (parent_comparison s P x u (by norm_num : (0 : ℝ) ≤ 1/2)
      (fun e he => (by norm_num : (1:ℝ)-1/2 ≤ 1/2).trans (hg x e he u))).1
  rw [mul_div_assoc]
  change M P x u ≤ _
  linarith

end SpectralHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ}

def topRank (T : Finset H) (r : H → Fin m) := T.sup (fun x => (r x).val)

def potential (h : ℝ) (a : ℕ) (T : Finset H) (r : H → Fin m) :=
  weight h (topRank T r)^(a+3) / ∏ y ∈ T, weight h (r y).val

omit [DecidableEq H] in
theorem potential_pos {h : ℝ} (hh : 0 ≤ h) (a : ℕ) (T : Finset H) (r : H → Fin m) :
    0 < potential h a T r := by
  exact div_pos (pow_pos (weight_pos hh _) _) (prod_pos (fun y _ => weight_pos hh _))

omit [DecidableEq H] in
theorem potential_local (h : ℝ) (a : ℕ) (T : Finset H) (r r' : H → Fin m)
    (he : ∀ y ∈ T, r y = r' y) : potential h a T r = potential h a T r' := by
  have ht : topRank T r = topRank T r' := by
    apply Finset.sup_congr rfl
    intro y hy
    rw [he y hy]
  unfold potential
  rw [ht]
  congr 1
  apply prod_congr rfl
  intro y hy
  rw [he y hy]

omit [DecidableEq H] in
theorem weight_upper {h : ℝ} (hh : 0 ≤ h) (T : Finset H) (r : H → Fin m) :
    (∏ y ∈ T, weight h (r y).val) ≤ weight h (topRank T r)^T.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun y _ => (weight_pos hh _).le)
    (fun y hy => weight_mono hh (le_sup (f := fun x => (r x).val) hy))

omit [DecidableEq H] in
theorem potential_unit {h : ℝ} (hh : 0 ≤ h) (a : ℕ) (T : Finset H) (r : H → Fin m)
    (ht : T.card ≤ 2) : 1 ≤ potential h a T r := by
  rw [potential,le_div_iff₀ (prod_pos (fun y _ => weight_pos hh _)),one_mul]
  apply (weight_upper hh T r).trans
  apply pow_le_pow_right₀ _ (by omega)
  exact le_add_of_nonneg_right (by positivity)

def atom (h : ℝ) (i : ℕ) (x y : H) (u : Fin m) : ℝ :=
  if x = y then (if u.val = i then 1 else 0)
  else if u.val ≤ i then 1/weight h u.val else 0

theorem atom_nonneg {h : ℝ} (hh : 0 ≤ h) (i : ℕ) (x y : H) (u : Fin m) :
    0 ≤ atom h i x y u := by
  unfold atom
  split
  · split <;> norm_num
  split
  · exact one_div_nonneg.mpr (weight_pos hh _).le
  exact le_rfl

theorem potential_atom (h : ℝ) (hh : 0 ≤ h) (a : ℕ) (e : Event H)
    (r : H → Fin m) (x : H) (hx : x ∈ e.2) (hm : activation r e = (r x).val) :
    potential h a e.2 r = weight h (activation r e)^(a+2) *
      ∏ y ∈ e.2, atom h (activation r e) x y (r y) := by
  let t := activation r e
  have ht : topRank e.2 r = t := rfl
  have he : (∏ y ∈ e.2, atom h t x y (r y)) =
      1 / (∏ y ∈ e.2.erase x, weight h (r y).val) := by
    rw [← mul_prod_erase _ _ hx]
    have ha : atom h t x x (r x) = 1 := by simp [atom,show (r x).val = t from hm.symm]
    rw [ha,one_mul,one_div,← prod_inv_distrib]
    apply prod_congr rfl
    intro y hy
    have hxy := (mem_erase.mp hy).1.symm
    have hu : (r y).val ≤ t := le_sup (f := fun y => (r y).val) (mem_erase.mp hy).2
    simp [atom,hxy,hu]
  change potential h a e.2 r = weight h t ^ (a+2) * _
  rw [potential,ht,he,← mul_prod_erase _ _ hx,← hm]
  have hw := weight_pos hh t
  change weight h t ^ (a+3) / (weight h t * _) = _
  rw [pow_succ _ (a+2),mul_comm _ (weight h t),mul_div_mul_left _ _ hw.ne',← mul_div_assoc,mul_one]

theorem marked_potential {h : ℝ} (hh : 0 ≤ h) (a k : ℕ) (e : Event H)
    (he : e.2.Nonempty) (env : H → Fin m) (i : ℕ) (r : H → Fin m) :
    markedValue env (fun e r => (1/2:ℝ)^k * potential h a e.2 r) e i r ≤
      (1/2:ℝ)^k * weight h i^(a+2) * ∑ x ∈ e.2, ∏ y ∈ e.2, atom h i x y (r y) := by
  have hn : ∀ x ∈ e.2, 0 ≤ ∏ y ∈ e.2, atom h i x y (r y) :=
    fun _ _ => prod_nonneg (fun _ _ => atom_nonneg hh _ _ _ _)
  have hp := weight_pos hh i
  unfold markedValue
  split
  next hi =>
    obtain ⟨x,hx,hm⟩ := exists_mem_eq_sup e.2 he (fun y => (r y).val)
    dsimp only
    rw [potential_atom h hh a e r x hx hm,hi.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hx) (by positivity)
  exact mul_nonneg (by positivity) (sum_nonneg hn)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ} [NeZero m]

def beta (d : ℝ) (m : ℕ) := (d/m + log (1+d))/d

omit [NeZero m] in
theorem atom_self (h : ℝ) (i : ℕ) (hi : i < m) (x : H) :
    (∑ u : Fin m, atom h i x x u)/(Fintype.card (Fin m) : ℝ) = 1/(m:ℝ) := by
  have he : ∀ u : Fin m, atom h i x x u = if u = ⟨i,hi⟩ then 1 else 0 := by
    intro u
    simp [atom,Fin.ext_iff]
  simp [he]

theorem atom_other {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : i < m) (x y : H) (hne : x ≠ y) :
    (∑ u : Fin m, atom (d/m) i x y u)/(Fintype.card (Fin m) : ℝ) ≤ beta d m := by
  let h := d / m
  have hh : 0 ≤ h := by unfold h; positivity
  have he : (∑ u : Fin m, atom h i x y u) = ∑ j ∈ range (i+1), 1 / weight h j := by
    simp only [atom,hne,ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i then 1 / weight h j else 0),
      ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega
  have hm : weight h m = 1+d := by
    unfold weight h
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have ht := log_le_log (weight_pos hh i) ((weight_mono hh hi.le).trans_eq hm)
  rw [Fintype.card_fin,he,beta,le_div_iff₀ hd]
  have he' : (∑ j ∈ range (i+1), 1 / weight h j)/(m:ℝ)*d =
      h * (∑ j ∈ range (i+1), 1 / weight h j) := by unfold h;ring
  rw [he']
  exact (weight_harmonic hh i).trans (add_le_add_right ht _)

theorem atom_batch {d : ℝ} (hd : 0 < d) (i : ℕ) (hi : i < m) (x : H)
    (S : Finset H) (hx : x ∈ S) (env : H → Fin m) :
    batch (fun r => ∏ y ∈ S, atom (d/m) i x y (r y)) S.toList env ≤
      (1/(m:ℝ)) * beta d m ^ (S.card-1) := by
  rw [batch_singletons S (atom (d/m) i x),← mul_prod_erase _ _ hx,atom_self _ i hi x]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : 0 ≤ d/m := by positivity
  have he := prod_le_prod₀ (s := S.erase x)
    (f := fun y => (∑ u : Fin m, atom (d/m) i x y u)/(Fintype.card (Fin m) : ℝ))
    (fun y _ => div_nonneg (sum_nonneg (fun u _ => atom_nonneg hh i x y u)) (by positivity))
    (g := fun _ => beta d m)
    (fun y hy => atom_other hd i hi x y (mem_erase.mp hy).1.symm)
  simpa [prod_const,card_erase_of_mem hx] using he

def perEvent (d : ℝ) (m : ℕ) (e : Event H) :=
  (e.2.card:ℝ)*((1/(m:ℝ))*beta d m^(e.2.card-1))

def leafBound (d : ℝ) (m a k : ℕ) (e : Event H) (r : H → Fin m) :=
  (1/2:ℝ)^k * potential (d/m) a e.2 r

theorem event_batch {d : ℝ} (hd : 0 < d) (a k : ℕ) (e : Event H) (he : e.2.Nonempty)
    (env : H → Fin m) (i : ℕ) (hi : i < m) :
    batch (markedValue env (leafBound d m a k) e i) e.2.toList env ≤
      (1/2:ℝ)^k * weight (d/m) i^(a+2) * perEvent d m e := by
  have hh : 0 ≤ d/m := by positivity
  refine (batch_mono _ _ _ _ (fun r _ => marked_potential hh a k e he env i r)).trans ?_
  rw [batch_scale,batch_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (pow_nonneg (weight_pos hh _).le _))
  exact (sum_le_sum (fun x hx => atom_batch hd i hi x e.2 hx env)).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; rfl)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
variable {s : Finset H} {d E D C : ℝ}

theorem row_ideal {T P : Finset H} (hs : SafeRows s T)
    (e : Event H) (he : e ∈ rows s T P) :
    e.1 ∈ T ∧ e ∈ idealHost s ∅ e.1 := by
  classical
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  have ha : SafeRows s {e.1} := fun y hy => hs y ((singleton_subset_iff.mpr hx) hy)
  rw [ideal_rows _ _ _ ha]
  exact ⟨hx,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,hc⟩,(insert_nonempty _ _).ne_empty⟩⟩

omit [NeZero m] in
theorem beta_nonneg (hd : 0 < d) (m : ℕ) : 0 ≤ beta d m :=
  div_nonneg (add_nonneg (by positivity) (log_nonneg (by linarith))) hd.le

omit [DecidableEq H] [Fintype H] [AddCommGroup H] [NeZero m] in
theorem perEvent_nonneg (hd : 0 < d) (m : ℕ) (e : Event H) : 0 ≤ perEvent d m e := by
  have := beta_nonneg hd m
  unfold perEvent
  positivity

namespace PathHost
variable (B : PathHost s m d E D C)

include B in
omit [NeZero m] in
theorem row_total {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2) :
    ∑ e ∈ rows s T P, perEvent d m e ≤ 2*(E+D*beta d m)/m := by
  have hd := B.positive
  have he := B.binary
  have hD := B.triple
  have hb := beta_nonneg hd m
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e h => (row_ideal hs e h).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  have hv : ∀ v ∈ T, ∑ e ∈ (rows s T P).filter (fun e => e.1 = v), perEvent d m e ≤
      (E+D*beta d m)/m := by
    intro v hx
    have hh : (rows s T P).filter (fun e => e.1 = v) ⊆ idealHost s ∅ v := by
      intro e h
      obtain ⟨hm,heq⟩ := mem_filter.mp h
      rw [← heq]
      exact (row_ideal hs _ hm).2
    obtain ⟨hg,ht'⟩ := B.degrees v (ht hx)
    refine (sum_le_sum_of_subset_of_nonneg hh (fun e _ _ => perEvent_nonneg hd _ e)).trans ?_
    change hostSum s (perEvent d m) v ≤ _
    rw [host_count s v _ (1/m) (2*((1/m)*beta d m))]
    · have hf : graphDegree s v*(1/m)+tripleDegree s v*(2*((1/m)*beta d m)) =
          (graphDegree s v+2*tripleDegree s v*beta d m)/m := by ring
      rw [hf]
      exact div_le_div_of_nonneg_right
        (add_le_add hg (mul_le_mul_of_nonneg_right ht' hb)) (by positivity)
    · intro e _ h; simp [perEvent,h]
    · intro e _ h; norm_num [perEvent,h]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hn : (T.card:ℝ) ≤ 2) (by positivity)) (by positivity)

include B in
theorem targets {T : Finset H} (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2) (P : Finset H)
    (env : H → Fin m) (i : ℕ) (hi : i ≤ topRank T env) :
    (∏ y ∈ T, idealMessage m s P y (clampRank env i y)) ≤
      (C * weight (d/m) (topRank T env) / weight (d/m) i)^2 /
        ∏ y ∈ T, weight (d/m) (env y).val := by
  let h := d/m
  let U := topRank T env
  have hd := B.positive
  have hh : 0 ≤ h := by unfold h; positivity
  have hw := weight_pos hh
  have hc := B.factor
  have hU : 1 ≤ C * weight h U / weight h i := by
    rw [le_div_iff₀ (hw i),one_mul]
    exact (weight_mono hh hi).trans (le_mul_of_one_le_left (hw _).le hc)
  rw [le_div_iff₀ (prod_pos (fun _ _ => (hw _))),← prod_mul_distrib]
  refine le_trans ?_ (pow_le_pow_right₀ hU hn)
  rw [← prod_const]
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  apply prod_le_prod₀
  · exact fun y _ => mul_nonneg (hm _ _ _).1 (hw _).le
  intro y hy
  apply (mul_le_mul_of_nonneg_right (B.survival _ (ht hy) P _) (hw _).le).trans
  have hu : (env y).val ≤ U := le_sup (f := fun y => (env y).val) hy
  change C / weight h (min i (env y).val) * weight h (env y).val ≤ C * weight h U / weight h i
  rcases le_total i (env y).val with h'|h'
  · rw [min_eq_left h',div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_mono hh hu)
      (by linarith)) (hw _).le
  rw [min_eq_right h',div_mul_cancel₀ _ (hw _).ne',le_div_iff₀ (hw _)]
  exact mul_le_mul_of_nonneg_left (weight_mono hh hi) (by linarith)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem cost_factor {w u C B L : ℝ} (hw : 0 < w) (a k : ℕ) :
    ((1/2:ℝ)^k * w^(a+2)*B) * (2*((C*u/w)^2 / L)) =
      ((1/2:ℝ)^k * 2 * (C*u)^2 / L) * B * w^a := by
  rw [pow_add,div_pow]
  field_simp

variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

omit [Fintype H] [AddCommGroup H] in
theorem marked_zero (env : H → Fin m) (f : Event H → (H → Fin m) → ℝ) (e : Event H)
    (i : ℕ) (hi : (env e.1).val ≤ i) : batch (markedValue env f e i) e.2.toList env = 0 := by
  have he : markedValue env f e i = fun _ => 0 := by
    funext r
    simp [markedValue,not_lt.mpr hi]
  rw [he,batch_const]

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

def shell (C h : ℝ) (k : ℕ) (T : Finset H) (env : H → Fin m) :=
  ((1/2:ℝ)^k * 2 * (C*weight h (topRank T env))^2 / ∏ y ∈ T, weight h (env y).val)

include B in
theorem kernel_row {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (a k : ℕ) (e : Event H) (he : e ∈ rows s T P) :
    (∑ i ∈ range m, batch (markedValue env (leafBound d m a k) e i) e.2.toList env *
      (2*∏ y ∈ T, idealMessage m s P y (clampRank env i y))) ≤
      shell C (d/m) k T env * perEvent d m e * (∑ i ∈ range (topRank T env), weight (d/m) i^a) := by
  let U := topRank T env
  have hU : U < m := (Finset.sup_lt_iff (show ⊥ < m from NeZero.pos _)).mpr (fun _ _ => Fin.isLt _)
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  obtain ⟨hx,hc⟩ := row_ideal hs e he
  have hp := (ideal_member s _ hc).2.2.1
  have hu : (env e.1).val ≤ U := le_sup (f := fun y => (env y).val) hx
  rw [← sum_subset (range_mono hU.le),mul_sum]
  · apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    apply le_trans _ (cost_factor (w := weight (d/m) i) (C := C)
      (u := weight (d/m) U) (B := perEvent d m e)
      (L := ∏ y ∈ T, weight (d/m) (env y).val) (weight_pos hh i) a k).le
    apply mul_le_mul (event_batch hd a k e hp env i (h.trans hU))
    · exact mul_le_mul_of_nonneg_left (B.targets ht hn P env i h.le) (by norm_num)
    · exact mul_nonneg (by norm_num) (prod_nonneg (fun _ _ => (hm _ _ _).1))
    · have := perEvent_nonneg hd m e
      have := weight_pos hh i
      positivity
  intro i _ hi
  rw [marked_zero env _ e i (hu.trans (not_lt.mp (mt mem_range.mpr hi))),zero_mul]

include B in
theorem kernel_bound {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (a k : ℕ) :
    raceKernel s T P env (idealMessage m s) (leafBound d m a k) ≤
      shell C (d/m) k T env * (2*(E+D*beta d m)/m) *
        (∑ i ∈ range (topRank T env), weight (d/m) i^a) := by
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hp : 0 ≤ shell C (d/m) k T env := div_nonneg (by positivity)
    (prod_nonneg (fun _ _ => (weight_pos hh _).le))
  have hf : ∀ e ∈ rows s T P, ∀ r, 0 ≤ leafBound d m a k e r := fun _ _ _ =>
    mul_nonneg (by positivity) (potential_pos hh _ _ _).le
  have hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e :=
    fun e he => B.gate _ _ (row_ideal hs e he).2
  refine (raceKernel_drop s T P env _ _ (tree_valid s _ (ideal_rows s)) hf hs hg).trans ?_
  refine (sum_le_sum (B.kernel_row hs ht hn env a k)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B.row_total hs ht hn) hp)
    (sum_nonneg (fun i _ => pow_nonneg (weight_pos hh i).le _))

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem scalar_kernel {m a : ℕ} [NeZero m] {d E D C L : ℝ} (hd : 0 < d) (hl : 0 < L)
    (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d) (k i : ℕ) :
    ((1/2:ℝ)^k*2*(C*weight (d/m) i)^2/L) * (2*(E+D*beta d m)/m) *
        (∑ j ∈ range i, weight (d/m) j ^ a) ≤
      (1/2:ℝ)^(k+1) * (weight (d/m) i ^ (a+3) / L) := by
  let w := weight (d/m) i
  let c := (1/2:ℝ)^(k+1)*w^2/L
  let S := ∑ j ∈ range i, weight (d/m) j ^ a
  have hh : 0 ≤ d/m := by positivity
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => pow_nonneg (weight_pos hh _).le _)
  have hc : 0 ≤ c := by unfold c;positivity
  have h1 : (8*C^2*(E+D*beta d m)/m) * S ≤ w^(a+1) := by
    have he := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ))
    rw [mul_div_assoc ((a:ℝ)+1)] at he
    exact (mul_le_mul_of_nonneg_right he hs).trans
      ((weight_power hh i a).trans (sub_le_self _ (by norm_num)))
  calc
    _ = c * ((8*C^2*(E+D*beta d m)/m)*S) := by
      unfold c w S
      rw [pow_succ (1/2:ℝ)]
      ring
    _ ≤ c * w^(a+1) := mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by
      unfold c w
      ring

variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem depth_induction {a : ℕ} (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d)
    (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    (ReadBill.tests s k T P env).depth ≤ (1/2:ℝ)^k * potential (d/m) a T env := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  induction k generalizing T P env with
  | zero => simpa [ReadBill.tests,ReadBill.stop] using potential_unit hh a T env hn
  | succ k ih =>
    by_cases hs : safeMask s T P = true
    · have hm := hs
      simp only [safeMask,decide_eq_true_eq] at hm
      have ha := hm.1
      have ht' : T ⊆ ordinarySet s := by
        classical
        intro y hy
        obtain ⟨hc,_⟩ := ha y hy
        exact mem_filter.mpr ⟨ht hy,hc.1,hc.2.1⟩
      have hg : ∀ e ∈ rows s T P, ∀ r, 0 ≤ leafBound d m a k e r := fun _ _ _ =>
        mul_nonneg (by positivity) (potential_pos hh _ _ _).le
      have hl : ∀ e ∈ rows s T P, ∀ t u, (∀ y ∈ e.2, t y = u y) →
          leafBound d m a k e t = leafBound d m a k e u :=
        fun e _ t u he => congrArg (fun b => (1/2:ℝ)^k*b) (potential_local _ _ e.2 t u he)
      refine (ReadBill.depth_step s T P env k _ hg hl hr hs ?_).trans ?_
      · intro e he r her
        obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal ha _ he).2
        have hav : e.2 ⊆ available s := by
          classical
          exact fun _ hy => (mem_filter.mp (hsub hy)).1
        exact ih e.2 (insert e.1 e.2) r hav (by omega)
          (.inr fun y hy => ⟨e.1,mem_insert_self _ _,her y hy⟩)
      exact (B.kernel_bound ha ht' hn env a k).trans
        (scalar_kernel hd (prod_pos (fun y _ => weight_pos hh _)) h k _)
    rw [ReadBill.tests]
    split
    · contradiction
    exact mul_nonneg (by positivity) (potential_pos hh _ _ _).le

include B in
theorem depth_root {a : ℕ} (h : 8*C^2*(E+D*beta d m) ≤ ((a:ℝ)+1)*d)
    (k : ℕ) (x : H) (hx : x ∈ available s) :
    (ReadBill.root m k s x).depth ≤ (1/2:ℝ)^k * (1+d)^(a+2) := by
  have hd := B.positive
  have hh : 0 ≤ d/m := by positivity
  have hw : weight (d/m) m = 1+d := by
    unfold weight
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have he : ∀ u : Fin m, (ReadBill.tests s k {x} ∅ (fun _ => u)).depth ≤
      (1/2:ℝ)^k * (1+d)^(a+2) := by
    intro u
    refine (B.depth_induction h k {x} ∅ _ (singleton_subset_iff.mpr hx) (by simp)
      (.inl rfl)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [potential,topRank,sup_singleton,prod_singleton]
    rw [pow_succ _ (a+2),mul_div_cancel_right₀ _ (weight_pos hh _).ne']
    exact pow_le_pow_left₀ (weight_pos hh _).le ((weight_mono hh u.isLt.le).trans_eq hw) _
  have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
  change (∑ u : Fin m, (ReadBill.tests s k {x} ∅ (fun _ => u)).depth) /
      (Fintype.card (Fin m) : ℝ) ≤ _
  rw [div_le_iff₀ hc,mul_comm _ (Fintype.card (Fin m) : ℝ)]
  simpa using sum_le_sum (s := univ) (fun u _ => he u)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

theorem restricted_depth (m k j : ℕ) (guard : ℕ → Finset H → Prop) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s, guard j s → ∀ x ∈ available s, (ReadBill.root m k s x).depth ≤ b) :
    readRate m k guard j ReadBill.depth ≤ b := by
  refine le_trans ?_ (run_const b j (∅ : Finset H)).le
  apply restricted_le _ _ _ (fun _ => hb)
  intro s hs
  rw [zero_add] at hs
  unfold badRate
  by_cases he : (available s).card = 0
  · simpa [he] using hb
  have hc : 0 < ((available s).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [div_le_iff₀ hc,mul_comm]
  simpa using sum_le_sum (s := available s) (fun x hx => h s hs x hx)

theorem bennett_of_collisions
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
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
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (((ordinarySet t).card : ℝ)^B.p⁻¹+1) *
          (B.ε * Real.exp ((3*Real.exp (2+B.radius)*B.κ)*Z)) ≤ 1 ∧
        ∃ a : ℕ, 8*(2*Real.exp (2+B.radius))^2*(B.E+B.D*beta (d k) (M k)) ≤ ((a:ℝ)+1)*d k ∧
          (1/2:ℝ)^(depth k) * (1+d k)^(a+2) ≤ 1/(16*d k))
    (hl : ∀ᶠ k in Filter.atTop,
      let r₀ := readRate (M k) (depth k) (trackingGuard r g k) (cutoff r k)
      r₀ ReadBill.mask ≤ 1/(16*d k) ∧ 0 < d k ∧
        r₀ ReadBill.collision ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_read_counts r p d g depth M hr hsmall hscale hsize hbad ?_ ?_
  · filter_upwards [hc] with k hk
    intro t ht
    obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,_⟩ := hk t ht
    exact ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε⟩
  filter_upwards [hc,hl,hsize] with k hk hs hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  obtain ⟨hmask,hd,hcol⟩ := hs
  refine ⟨hmask,restricted_depth _ _ _ _ _ (by positivity) ?_,hcol⟩
  intro t ht x hx
  obtain ⟨_,_,_,ρ,Z,B,hmesh,hZ,hε,a,ha,hdepth⟩ := hk t ht
  exact ((B.path_host hmesh hZ hε).depth_root ha (depth k) x hx).trans hdepth

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

def pathWeight (d C : ℝ) (m : ℕ) (e : Event H) := 2*C^2*(m:ℝ)/d*perEvent d m e

omit [DecidableEq H] [Fintype H] [AddCommGroup H] [NeZero m] in
theorem pathWeight_nonneg {d : ℝ} (hd : 0 < d) (C : ℝ) (m : ℕ) (e : Event H) :
    0 ≤ pathWeight d C m e := mul_nonneg (by positivity) (perEvent_nonneg hd m e)

omit [DecidableEq H] [Fintype H] [AddCommGroup H] in
theorem pathWeight_eq {d : ℝ} (C : ℝ) (e : Event H) :
    pathWeight d C m e = 2*C^2 * e.2.card/d * beta d m^(e.2.card-1) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  unfold pathWeight perEvent
  field_simp

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem kernel_cost {T P : Finset H} (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) (hn : T.card ≤ 2)
    (env : H → Fin m) (f : Event H → ℝ) (hf : ∀ e ∈ rows s T P, 0 ≤ f e) :
    raceKernel s T P env (idealMessage m s) (fun e r => f e*leafBound d m 0 0 e r) ≤
      potential (d/m) 0 T env * (∑ e ∈ rows s T P, pathWeight d C m e * f e) := by
  have hd := B.positive
  have hh : 0 ≤ d /m := by positivity
  have hg : ∀ e ∈ rows s T P, ∀ u, 1/2 ≤ Response.SumFree.gate (idealMessage m s) u e :=
    fun e he => B.gate _ _ (row_ideal hs e he).2
  have hu : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e * leafBound d m 0 0 e r :=
    fun e he _ => mul_nonneg (hf _ he) (mul_nonneg (by positivity) (potential_pos hh _ _ _).le)
  refine (raceKernel_drop s T P env _ _ (tree_valid s _ (ideal_rows s)) hu hs hg).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have ha : ∀ i, batch (markedValue env (fun a r => f a*leafBound d m 0 0 a r) e i)
      e.2.toList env = f e * batch (markedValue env (leafBound d m 0 0) e i) e.2.toList env := by
    intro i
    rw [← batch_scale]
    apply batch_congr
    intro r _
    simp [markedValue,mul_ite]
  simp only [ha,mul_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (B.kernel_row hs ht hn env 0 0 e he) (hf e he)).trans ?_
  let w := weight (d/m) (topRank T env)
  let Z := ∏ y ∈ T, weight (d/m) (env y).val
  have hz : 0 < Z := prod_pos (fun _ _ => weight_pos hh _)
  have hw : 0 < w := weight_pos hh _
  have hi : (topRank T env:ℝ) ≤ (m:ℝ)/d * w := by
    have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
    unfold w weight
    field_simp
    linarith
  simp only [pow_zero,sum_const,nsmul_eq_mul,card_range,mul_one]
  have hpos : 0 ≤ shell C (d/m) 0 T env * perEvent d m e :=
    mul_nonneg (div_nonneg (by positivity) hz.le) (perEvent_nonneg hd _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hpos) (hf _ he)).trans_eq ?_
  unfold shell potential pathWeight
  simp only [pow_zero]
  ring

include B in
theorem weighted_cascade {T P : Finset H} (ht : T ⊆ available s) (hn : T.card ≤ 2)
    (env : H → Fin m) (h : Ready T P env) (hs : safeMask s T P = true)
    (g : Event H → (H → Fin m) → ℝ) (f : Event H → ℝ) (hf : ∀ e ∈ rows s T P, 0 ≤ f e)
    (hc : ∀ e ∈ rows s T P, ∀ r, (∀ y ∈ e.2, r y < r e.1) →
      g e r ≤ potential (d/m) 0 e.2 r * f e) :
    batch (fun r => cascade (childMass (idealMessage m s) r) (fun e => g e r) (agenda s r T))
        (slots s T P) env ≤
      potential (d/m) 0 T env * (∑ e ∈ rows s T P, pathWeight d C m e * f e) := by
  classical
  simp only [safeMask,decide_eq_true_eq] at hs
  obtain ⟨ha,hd,hf'⟩ := hs
  have ht' : T ⊆ ordinarySet s := by
    intro y hy
    obtain ⟨hy',_⟩ := ha y hy
    exact mem_filter.mpr ⟨ht hy,hy'.1,hy'.2.1⟩
  have hM := tree_valid (m := m) s _ (ideal_rows s)
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  have hu : ∀ e ∈ rows s T P, ∀ r, 0 ≤ f e * leafBound d m 0 0 e r :=
    fun e he _ => mul_nonneg (hf _ he) (mul_nonneg (by positivity) (potential_pos hh _ _ _).le)
  refine le_trans ?_ (B.kernel_cost ha ht' hn env f hf)
  refine le_trans ?_ (batch_cascade s T P env _ _ hM hu ?_ h hd hf')
  · apply batch_mono
    intro r hr
    apply cascade_mono
    · intro e _
      exact (unit_product e.2 _ (fun _ _ => hM.bounds _ _ _)).2
    intro e he
    have hr₁ : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf' y h).1 hy
    have hr₂ : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf' y h).2 hy
    have hready : Ready T P r := by
      rcases h with he|he
      · exact .inl he
      right
      intro x hx
      obtain ⟨y,hy,hl⟩ := he _ hx
      exact ⟨y,hy,by rwa [hr₁ _ hx,hr₂ _ hy]⟩
    rw [← List.mem_toFinset,active_rows s T P r hready] at he
    simpa [leafBound,mul_comm] using hc e (mem_filter.mp he).1 r (mem_filter.mp he).2
  intro e _ r u he
  simp only [leafBound,potential_local _ _ _ r u he]

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] {m : ℕ} [NeZero m]

def request (target : Option H) (bill : ReadBill H) : ℝ :=
  match target with
  | none => bill.mask
  | some x => bill.visits x

def immediate (t : Option H) (xs : List H) : ℝ :=
  match t with
  | none => 0
  | some x => xs.count x

def blockedRequest (t : Option H) : ℝ :=
  match t with
  | none => 1
  | some _ => 0

omit [NeZero m] in
theorem immediate_nonneg (t : Option H) (xs : List H) : 0 ≤ immediate t xs := by
  cases t <;> simp [immediate]

theorem load_visits (x : H) (b : (H → Fin m) → ReadBill H) (xs : List H) (env : H → Fin m) :
    (ReadBill.loadBill b xs env).visits x = immediate (some x) xs +
      batch (fun r => (b r).visits x) xs env := by
  induction xs generalizing env with
  | nil => simp [immediate,ReadBill.loadBill,batch]
  | cons y ys ih =>
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [ReadBill.loadBill,ReadBill.record,ReadBill.average,ih,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc,batch]
    by_cases h : y = x
    · simp [h,immediate,add_left_comm,add_assoc]
    simp [h,immediate]

variable [Fintype H] [AddCommGroup H]

def pathSum (s : Finset H) (d C : ℝ) (m : ℕ) (t : Option H) :
    ℕ → Finset H → Finset H → ℝ
  | 0, _, _ => 0
  | k+1, T, P => if safeMask s T P then
      immediate t (slots s T P) + ∑ e ∈ rows s T P,
        pathWeight d C m e * pathSum s d C m t k e.2 (insert e.1 e.2)
    else blockedRequest t

omit [NeZero m] in
theorem pathSum_nonneg (s : Finset H) {d : ℝ} (hd : 0 < d) (C : ℝ) (m : ℕ) (t : Option H)
    (k : ℕ) (T P : Finset H) : 0 ≤ pathSum s d C m t k T P := by
  induction k generalizing T P with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pathSum]
    split
    · exact add_nonneg (immediate_nonneg _ _) (sum_nonneg (fun e _ =>
        mul_nonneg (pathWeight_nonneg hd _ _ _) (ih _ _)))
    cases t <;> norm_num [blockedRequest]

theorem tested_request (s : Finset H) (t : Option H) (k : ℕ) (T P : Finset H)
    (env : H → Fin m) (hs : safeMask s T P = true) :
    request t (ReadBill.tests s (k+1) T P env) = immediate t (slots s T P) +
      batch (fun r => cascade (childMass (idealMessage m s) r)
        (fun e => request t (ReadBill.tests s k e.2 (insert e.1 e.2) r)) (agenda s r T))
        (slots s T P) env := by
  rw [ReadBill.tests]
  split
  case isFalse => contradiction
  cases t with
  | none => simp [request,immediate,ReadBill.load_mask,ReadBill.agenda_mask]
  | some x => simp only [request,load_visits,ReadBill.agenda_visits]

namespace PathHost
variable {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)

include B in
theorem request_bound (t : Option H) (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    request t (ReadBill.tests s k T P env) ≤ potential (d/m) 0 T env * pathSum s d C m t k T P := by
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  induction k generalizing T P env with
  | zero => cases t <;> simp [ReadBill.tests,request,ReadBill.stop,pathSum]
  | succ k ih =>
    have hp := potential_unit hh 0 T env hn
    by_cases hs : safeMask s T P = true
    · rw [tested_request s t k T P env hs,pathSum]
      split
      case isFalse => contradiction
      rw [mul_add]
      apply add_le_add (le_mul_of_one_le_left (immediate_nonneg _ _) hp)
      refine B.weighted_cascade ht hn env hr hs _ _ (fun e _ => pathSum_nonneg _ B.positive _ _ _ _ _ _) ?_
      intro e he r h
      have hm := hs
      simp only [safeMask,decide_eq_true_eq] at hm
      obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hm.1 _ he).2
      have hav : e.2 ⊆ available s := by
        classical
        exact fun _ hy => (mem_filter.mp (hsub hy)).1
      exact ih e.2 (insert e.1 e.2) r hav (by omega)
        (.inr fun y hy => ⟨e.1,mem_insert_self _ _,h y hy⟩)
    cases t <;> simp [request,ReadBill.tests,pathSum,ReadBill.stop,hs,blockedRequest,hp]

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H]

def forkTerm (S : Finset (Event H)) (F : Event H → H → ℝ) (e : Event H) :=
  ∑ y, F e y*(∑ a ∈ S.erase e, F a y)

theorem fork_nonneg (S : Finset (Event H)) (F : Event H → H → ℝ)
    (hf : ∀ e y, 0 ≤ F e y) (e : Event H) : 0 ≤ forkTerm S F e :=
  sum_nonneg (fun y _ => mul_nonneg (hf e y) (sum_nonneg (fun a _ => hf a y)))

theorem agenda_visit_sum (b : Event H → ReadBill H) (q : Event H → ℝ) (es : List (Event H))
    (F : Event H → H → ℝ) (hn : es.Nodup)
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1)
    (hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y) (y : H) :
    0 ≤ (ReadBill.agendaBill b q es).visits y ∧
      (ReadBill.agendaBill b q es).visits y ≤ ∑ e ∈ es.toFinset, F e y := by
  induction es with
  | nil => simp [ReadBill.agendaBill,ReadBill.stop]
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h₁,h₂⟩ := ih hn (fun a ha => hq a (by simp [ha])) (fun a ha => hb a (by simp [ha]))
    obtain ⟨ha,hc⟩ := hq e (by simp)
    obtain ⟨hd,hf⟩ := hb e (by simp) y
    rw [List.toFinset_cons,sum_insert (by simpa using he)]
    simp only [ReadBill.agendaBill,ReadBill.sequence]
    exact ⟨add_nonneg hd (mul_nonneg (sub_nonneg.mpr hc) h₁),add_le_add hf
      ((mul_le_of_le_one_left h₁ (sub_le_self _ ha)).trans h₂)⟩

theorem agenda_collision (S : Finset (Event H)) (b : Event H → ReadBill H)
    (q : Event H → ℝ) (es : List (Event H)) (F : Event H → H → ℝ)
    (hn : es.Nodup) (hs : es.toFinset ⊆ S)
    (hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1) (hf : ∀ e y, 0 ≤ F e y)
    (hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y) :
    (ReadBill.agendaBill b q es).collision ≤ cascade q (fun e => (b e).collision) es +
      ∑ e ∈ S, forkTerm S F e := by
  refine le_trans ?_ (add_le_add_right (sum_le_sum_of_subset_of_nonneg hs
    (fun e _ _ => fork_nonneg S F hf e)) _)
  induction es with
  | nil => simp [ReadBill.agendaBill,ReadBill.stop,cascade]
  | cons e es ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have hs' : es.toFinset ⊆ S := fun _ ha =>
      hs (List.mem_toFinset.mpr (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hq' : ∀ a ∈ es, 0 ≤ q a ∧ q a ≤ 1 := fun a ha => hq a (by simp [ha])
    have hb' : ∀ a ∈ es, ∀ y, 0 ≤ (b a).visits y ∧ (b a).visits y ≤ F a y :=
      fun a ha => hb a (by simp [ha])
    have ih' := ih hn hs' hq' hb'
    obtain ⟨ha,hc⟩ := hq e (by simp)
    have hcross : ∑ y, (b e).visits y * (ReadBill.agendaBill b q es).visits y ≤
        forkTerm S F e := by
      apply sum_le_sum
      intro y _
      obtain ⟨hp,hu⟩ := agenda_visit_sum b q es F hn hq' hb' y
      have hsub : es.toFinset ⊆ S.erase e := fun a h => mem_erase.mpr
        ⟨fun eq => he (eq ▸ List.mem_toFinset.mp h),hs' h⟩
      exact mul_le_mul (hb _ (by simp) y).2
        (hu.trans (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hf a y))) hp (hf e y)
    have hnn : 0 ≤ ∑ a ∈ es.toFinset, forkTerm S F a := sum_nonneg (fun _ _ => fork_nonneg _ _ hf _)
    rw [List.toFinset_cons,sum_insert (by simpa using he),cascade]
    simp only [ReadBill.agendaBill,ReadBill.sequence]
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hc),mul_nonneg ha hnn]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] {m : ℕ} [NeZero m]

omit [Fintype H] in
theorem batch_add_const (F : (H → Fin m) → ℝ) (c : ℝ) (xs : List H) (env : H → Fin m) :
    batch (fun r => F r + c) xs env = batch F xs env + c := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc]

omit [Fintype H] in
theorem load_collision (b : (H → Fin m) → ReadBill H) (xs : List H) (env : H → Fin m)
    (F : H → ℝ) (hn : xs.Nodup)
    (hb : ∀ r, (∀ y ∉ xs, r y = env y) → ∀ y, (b r).visits y ≤ F y) :
    (ReadBill.loadBill b xs env).collision ≤
      batch (fun r => (b r).collision) xs env + ∑ y ∈ xs.toFinset, F y := by
  induction xs generalizing env with
  | nil => simp [ReadBill.loadBill,batch]
  | cons x xs ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hn
    have hc : (Fintype.card (Fin m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh : ∀ v r, (∀ y ∉ xs, r y = Function.update env x v y) → ∀ y, (b r).visits y ≤ F y := by
      intro v r hr
      apply hb r
      intro y hy
      simp only [List.mem_cons,not_or] at hy
      rw [hr y hy.2,Function.update_of_ne hy.1]
    have hv : ∀ v, (ReadBill.loadBill b xs (Function.update env x v)).visits x ≤ F x := by
      intro v
      rw [load_visits]
      have hz : immediate (some x) xs = 0 := by simp [immediate,List.count_eq_zero_of_not_mem he]
      rw [hz,zero_add,← batch_const (F x) xs (Function.update env x v)]
      exact batch_mono _ _ _ _ (fun r hr => hh v r hr x)
    simp only [ReadBill.loadBill,ReadBill.record,ReadBill.average,List.toFinset_cons]
    rw [← add_div,← sum_add_distrib,sum_insert (by simpa using he)]
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun v _ =>
      add_le_add (ih (Function.update env x v) hn (hh v)) (hv v))) (by positivity :
        0 ≤ (Fintype.card (Fin m) : ℝ))).trans_eq ?_
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hc,batch]
    ring

variable [AddCommGroup H]

def expansion (s : Finset H) (m k : ℕ) (T : Finset H) (r : H → Fin m) :=
  ReadBill.agendaBill (fun e => ReadBill.tests s k e.2 (insert e.1 e.2) r)
    (childMass (idealMessage m s) r) (agenda s r T)

def arm (s : Finset H) (d C : ℝ) (m k : ℕ) (e : Event H) (y : H) :=
  (1+d)^3 * pathSum s d C m (some y) k e.2 (insert e.1 e.2)

def junction (s : Finset H) (d C : ℝ) (m k : ℕ) (T P : Finset H) :=
  let S := rows s T P
  let F := arm s d C m k
  (∑ e ∈ S, forkTerm S F e) + ∑ y ∈ (slots s T P).toFinset, ∑ e ∈ S, F e y

def pairSum (s : Finset H) (d C : ℝ) (m : ℕ) :
    ℕ → Finset H → Finset H → ℝ
  | 0, _, _ => 0
  | k+1, T, P => if safeMask s T P then
      junction s d C m k T P + ∑ e ∈ rows s T P,
        pathWeight d C m e * pairSum s d C m k e.2 (insert e.1 e.2)
    else 0

theorem pairSum_nonneg (s : Finset H) {d : ℝ} (hd : 0 < d) (C : ℝ) (m k : ℕ) (T P : Finset H) :
    0 ≤ pairSum s d C m k T P := by
  induction k generalizing T P with
  | zero => exact le_rfl
  | succ k ih =>
    have hf : ∀ e y, 0 ≤ arm s d C m k e y := fun _ _ =>
      mul_nonneg (by positivity) (pathSum_nonneg s hd C _ _ _ _ _)
    rw [pairSum]
    split
    · exact add_nonneg (add_nonneg (sum_nonneg (fun _ _ => fork_nonneg _ _ hf _))
        (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hf _ _))))
        (sum_nonneg (fun _ _ => mul_nonneg (pathWeight_nonneg hd _ _ _) (ih _ _)))
    exact le_rfl

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]
variable {s : Finset H} {d E D C : ℝ}

omit [Fintype H] [AddCommGroup H] [DecidableEq H] in
theorem potential_upper (hd : 0 < d) (T : Finset H) (r : H → Fin m) :
    potential (d/m) 0 T r ≤ (1+d)^3 := by
  have hh : 0 ≤ d/m := by positivity
  have ht : topRank T r < m :=
    (Finset.sup_lt_iff (show ⊥ < m from NeZero.pos _)).mpr (fun _ _ => Fin.isLt _)
  have hw : weight (d/m) m = 1+d := by
    unfold weight
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have he : 1 ≤ ∏ y ∈ T, weight (d/m) (r y).val :=
    by
      have hl := prod_le_prod₀ (s := T) (f := fun _ => (1:ℝ)) (g := fun y => weight (d/m) (r y).val)
        (fun _ _ => by norm_num) (fun _ _ => le_add_of_nonneg_right (by positivity))
      simpa using hl
  refine (div_le_self (pow_nonneg (weight_pos hh _).le _) he).trans ?_
  exact pow_le_pow_left₀ (weight_pos hh _).le ((weight_mono hh ht.le).trans_eq hw) 3

omit [NeZero m] in
theorem outside_ready {T P : Finset H} (env r : H → Fin m) (h : Ready T P env)
    (hs : safeMask s T P = true) (hr : ∀ y ∉ slots s T P, r y = env y) :
    Ready T P r := by
  simp only [safeMask,decide_eq_true_eq] at hs
  have h₁ : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hs.2.2 y h).1 hy
  have h₂ : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hs.2.2 y h).2 hy
  rcases h with he|he
  · exact .inl he
  right
  intro x hx
  obtain ⟨y,hy,hl⟩ := he _ hx
  exact ⟨y,hy,by rwa [h₁ _ hx,h₂ _ hy]⟩

namespace PathHost
variable (B : PathHost s m d E D C)

include B in
theorem split_cost {T P : Finset H} (r : H → Fin m) (k : ℕ) (hr : Ready T P r)
    (hs : safeMask s T P = true) :
    let F := arm s d C m k
    let S := rows s T P
    (∀ y, (expansion s m k T r).visits y ≤ ∑ e ∈ S, F e y) ∧
    (expansion s m k T r).collision ≤
      cascade (childMass (idealMessage m s) r)
        (fun e => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision)
        (agenda s r T) + ∑ e ∈ S, forkTerm S F e := by
  classical
  intro F S
  let b := fun e : Event H => ReadBill.tests s k e.2 (insert e.1 e.2) r
  let q := childMass (idealMessage m s) r
  let es := agenda s r T
  have hn := agenda_nodup s T r
  have hs' : es.toFinset ⊆ S := by
    unfold es S
    rw [active_rows s T P r hr]
    exact filter_subset _ _
  have hq : ∀ e ∈ es, 0 ≤ q e ∧ q e ≤ 1 := fun e _ =>
    unit_product e.2 _ (fun _ _ => (tree_valid (m := m) s _ (ideal_rows s)).bounds _ _ _)
  have hf : ∀ e y, 0 ≤ F e y := fun _ _ =>
    mul_nonneg (pow_nonneg (by linarith [B.positive]) 3)
      (pathSum_nonneg s B.positive C _ _ _ _ _)
  have hb : ∀ e ∈ es, ∀ y, 0 ≤ (b e).visits y ∧ (b e).visits y ≤ F e y := by
    intro e he y
    have hact := ((mem_agenda s r T e).mp he).2
    have he' := hs' (List.mem_toFinset.mpr he)
    simp only [safeMask,decide_eq_true_eq] at hs
    obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hs.1 _ he').2
    have ha : e.2 ⊆ available s := fun _ hy => (mem_filter.mp (hsub hy)).1
    have hu := B.request_bound (some y) k e.2 (insert e.1 e.2) r ha (by omega)
      (.inr fun z hz => ⟨e.1,mem_insert_self _ _,hact z hz⟩)
    exact ⟨(ClockRead.visits_nonneg _ y).trans ((ReadBill.tests_covers s _ _ r k).visit y),
      hu.trans (mul_le_mul_of_nonneg_right (potential_upper B.positive e.2 r)
        (pathSum_nonneg s B.positive _ _ _ _ _ _))⟩
  refine ⟨?_,agenda_collision S b q es F hn hs' hq hf hb⟩
  intro y
  exact (agenda_visit_sum b q es F hn hq hb y).2.trans
    (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => hf _ _))

include B in
theorem collision_bound (k : ℕ) (T P : Finset H) (env : H → Fin m)
    (ht : T ⊆ available s) (hn : T.card ≤ 2) (hr : Ready T P env) :
    (ReadBill.tests s k T P env).collision ≤ potential (d/m) 0 T env * pairSum s d C m k T P := by
  have hh : 0 ≤ d/m := div_nonneg B.positive.le (by positivity)
  induction k generalizing T P env with
  | zero => simp [ReadBill.tests,ReadBill.stop,pairSum]
  | succ k ih =>
    rw [ReadBill.tests,pairSum]
    split
    case isFalse => simp [ReadBill.stop]
    rename_i hs
    let F := arm s d C m k
    let S := rows s T P
    let X := slots s T P
    have hm := hs
    simp only [safeMask,decide_eq_true_eq] at hm
    have hload := load_collision (expansion s m k T) X env
      (fun y => ∑ e ∈ S, F e y) hm.2.1
      (fun r h => (B.split_cost r k (outside_ready env r hr hs h) hs).1)
    refine hload.trans ?_
    have hj : ∀ r, (∀ y ∉ X, r y = env y) → (expansion s m k T r).collision ≤
        cascade (childMass (idealMessage m s) r)
          (fun e => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision) (agenda s r T)
          + ∑ e ∈ S, forkTerm S F e :=
      fun r h => (B.split_cost r k (outside_ready env r hr hs h) hs).2
    refine (add_le_add_left (batch_mono _ _ _ _ hj) _).trans ?_
    rw [batch_add_const,mul_add]
    have hf : ∀ e y, 0 ≤ F e y := fun _ _ =>
      mul_nonneg (pow_nonneg (by linarith [B.positive]) 3)
        (pathSum_nonneg s B.positive C _ _ _ _ _)
    have hp : 0 ≤ junction s d C m k T P := add_nonneg
      (sum_nonneg (fun _ _ => fork_nonneg S F hf _))
      (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hf _ _)))
    rw [add_assoc,add_comm]
    apply add_le_add (le_mul_of_one_le_left hp (potential_unit hh 0 T env hn))
    refine B.weighted_cascade ht hn env hr hs
      (fun e r => (ReadBill.tests s k e.2 (insert e.1 e.2) r).collision) _
      (fun e _ => pairSum_nonneg _ B.positive _ _ _ _ _) ?_
    intro e he r h
    obtain ⟨_,_,_,hsub,hcard⟩ := ideal_member s _ (row_ideal hm.1 _ he).2
    have hav : e.2 ⊆ available s := by
      classical
      exact fun _ hy => (mem_filter.mp (hsub hy)).1
    exact ih e.2 (insert e.1 e.2) r hav (by omega)
      (.inr fun y hy => ⟨e.1,mem_insert_self _ _,h y hy⟩)

end PathHost
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [DecidableEq H] [Fintype H] [AddCommGroup H] {m : ℕ} [NeZero m]

def graphCharge (d C : ℝ) (m k : ℕ) (s : Finset H) (x : H) :=
  (1+d)^3*(pathSum s d C m none k {x} ∅ +
    pairSum s d C m k {x} ∅ + pathSum s d C m (some x) k {x} ∅)

omit [DecidableEq H] [Fintype H] [AddCommGroup H] in
theorem uniform_bound (f : Fin m → ℝ) (z : ℝ) (h : ∀ u, f u ≤ z) :
    (∑ u, f u)/(Fintype.card (Fin m) : ℝ) ≤ z := by
  have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc,mul_comm _ (Fintype.card (Fin m) : ℝ)]
  simpa using sum_le_sum (s := univ) (fun u _ => h u)

theorem PathHost.graph_charge {s : Finset H} {d E D C : ℝ} (B : PathHost s m d E D C)
    (k : ℕ) (x : H) (hx : x ∈ available s) :
    (ReadBill.root m k s x).mask ≤ graphCharge d C m k s x ∧
      (ReadBill.root m k s x).collision ≤ graphCharge d C m k s x := by
  let r := fun u : Fin m => ReadBill.tests s k {x} ∅ (fun _ => u)
  have hs : ({x} : Finset H) ⊆ available s := singleton_subset_iff.mpr hx
  have ht : ∀ t : Option H, (∑ u, request t (r u)) / (Fintype.card (Fin m) : ℝ) ≤
      (1+d)^3 * pathSum s d C m t k {x} ∅ := by
    intro t
    apply uniform_bound
    intro u
    exact (B.request_bound t k {x} ∅ (fun _ => u) hs (by simp) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_right (potential_upper B.positive _ _)
        (pathSum_nonneg s B.positive _ _ _ _ _ _))
  have hc : (∑ u, (r u).collision) / (Fintype.card (Fin m) : ℝ) ≤
      (1+d)^3 * pairSum s d C m k {x} ∅ := by
    apply uniform_bound
    intro u
    exact (B.collision_bound k {x} ∅ (fun _ => u) hs (by simp) (.inl rfl)).trans
      (mul_le_mul_of_nonneg_right (potential_upper B.positive _ _)
        (pairSum_nonneg s B.positive _ _ _ _ _))
  have hn : 0 ≤ (1+d)^3 := pow_nonneg (by linarith [B.positive]) _
  have h₁ := mul_nonneg hn (pathSum_nonneg s B.positive C m none k {x} ∅)
  have h₂ := mul_nonneg hn (pairSum_nonneg s B.positive C m k {x} ∅)
  have h₃ := mul_nonneg hn (pathSum_nonneg s B.positive C m (some x) k {x} ∅)
  unfold graphCharge
  constructor
  · exact (ht none).trans (by linarith)
  · exact (add_le_add hc (ht (some x))).trans (by linarith)

theorem static_readRate (m k j : ℕ) (guard : ℕ → Finset H → Prop)
    (d : ℝ) (C : Finset H → ℝ) (f : ReadBill H → ℝ)
    (h : ∀ s, guard j s → ∀ x ∈ available s, f (ReadBill.root m k s x) ≤ graphCharge d (C s) m k s x) :
    readRate m k guard j f ≤
      restricted guard (badRate (fun s => graphCharge d (C s) m k s)) j 0 ∅ := by
  apply restricted_last
  intro s hs
  rw [zero_add] at hs
  exact div_le_div_of_nonneg_right (sum_le_sum (h s hs)) (by positivity)

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_weighted_patterns
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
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
      ∃ (ρ Z : ℝ) (B : SpectralHost t (d k) ρ Z),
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
  refine bennett_of_collisions r p d g depth M hr hsmall hscale hsize hbad ?_ ?_
  · filter_upwards [hc] with k hk
    intro t ht
    obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,_,hdepth⟩ := hk t ht
    exact ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε,hdepth⟩
  filter_upwards [hc,hl,hsize] with k hk hs hm
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  have h : ∀ t, trackingGuard r g k (cutoff r k) t → ∀ x ∈ available t,
      (ReadBill.root (M k) (depth k) t x).mask ≤ graphCharge (d k) (C k t) (M k) (depth k) t x ∧
      (ReadBill.root (M k) (depth k) t x).collision ≤ graphCharge (d k) (C k t) (M k) (depth k) t x := by
    intro t ht x hx
    obtain ⟨_,_,_,ρ,Z,B,hmesh,hZ,hε,hC,_⟩ := hk t ht
    rw [hC]
    exact (B.path_host hmesh hZ hε).graph_charge (depth k) x hx
  exact ⟨(static_readRate _ _ _ _ _ _ _ (fun s ht x hx => (h s ht x hx).1)).trans hs.2,hs.1,
    (static_readRate _ _ _ _ _ _ _ (fun s ht x hx => (h s ht x hx).2)).trans hs.2⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected

def exponent (r : ℕ) (b τ τend ν : ℝ) : ℝ := r*ν + b*τ + (3*(r:ℝ)-b)*τend

def value (n r : ℕ) (b τ τend ν : ℝ) := (n:ℝ)^r * exp (exponent r b τ τend ν)

def bonus (n r : ℕ) (b τ τend ν : ℝ) :=
  (n:ℝ)^(r-1) * exp (exponent r b τ τend ν - 3*τ - ν)

theorem bonus_bound {r n : ℕ} {b b' τ τend ν : ℝ} (hr : 0 < r)
    (ht : τ ≤ τend) (hb : b ≤ b' + 3) :
    value n (r-1) b' τ τend ν ≤ bonus n r b τ τend ν := by
  unfold value bonus
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  unfold exponent
  rw [Nat.cast_sub hr,Nat.cast_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht)]

theorem schedule_power (n r : ℕ) :
    (n:ℝ)^r + r * (n:ℝ)^(r-1) ≤ ((n:ℝ)+1)^r := by
  by_cases hn : n = 0
  · subst n
    match r with
    | 0 => norm_num
    | 1 => norm_num
    | r+2 => simp
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show -2 ≤ 1/(n:ℝ) by linarith [one_div_pos.mpr hp]) r)
    (pow_nonneg hp.le r)
  rw [← mul_pow,add_mul _ _ (n:ℝ),one_mul,div_mul_cancel₀ _ hp.ne'] at h
  cases r with
  | zero => simp
  | succ r =>
    rw [add_mul,one_mul,pow_succ (n:ℝ)] at h
    have he : ((r+1:ℕ):ℝ)*(1/(n:ℝ))*((n:ℝ)^r*n) = ((r+1:ℕ):ℝ)*(n:ℝ)^r := by field_simp
    rw [he] at h
    simpa [pow_succ] using h

theorem scalar_step {n r : ℕ} {b τ τ' τend ν u v ε : ℝ}
    (hs : u ≤ exp (ε-b*(τ'-τ)))
    (hp : v * exp (b*(τ'-τ)-3*τ'-ν) ≤ exp ε) :
    u * value n r b τ' τend ν + r * v * bonus n r b τ' τend ν ≤
      exp ε * value (n+1) r b τ τend ν := by
  have h₁ : u * value n r b τ' τend ν ≤
      (n:ℝ)^r * (exp ε * exp (exponent r b τ τend ν)) := by
    unfold value
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    unfold exponent
    congr 1
    ring
  have h₂ : r * v * bonus n r b τ' τend ν ≤
      (r:ℝ)*(n:ℝ)^(r-1) * (exp ε * exp (exponent r b τ τend ν)) := by
    have he : exponent r b τ' τend ν - 3*τ' - ν =
        (b*(τ'-τ)-3*τ'-ν) + exponent r b τ τend ν := by unfold exponent;ring
    rw [bonus,he,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (exp_pos _).le) (by positivity))
    exact (by ring : _ = _).le
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul,value,Nat.cast_succ,mul_left_comm (exp ε)]
  exact mul_le_mul_of_nonneg_right (schedule_power n r) (by positivity)

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
namespace Protected
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def pending (X Y s : Finset G) := X \ s ∪ Y

def viable (X Y Z s : Finset G) := pending X Y s ⊆ available s ∧ Disjoint s Z

def meets (X Y Z s : Finset G) := X ⊆ s ∧ Y ⊆ available s ∧ Disjoint s Z

open scoped Classical in
def pay (X Y Z : Finset G) (b : Finset G → ℝ) (n : ℕ) (τ τend ν : ℝ) (s : Finset G) :=
  if viable X Y Z s then value n (X \ s).card (b s) τ τend ν else 0

theorem pay_nonneg (X Y Z : Finset G) (b : Finset G → ℝ) (n : ℕ) (τ τend ν : ℝ) (s : Finset G) :
    0 ≤ pay X Y Z b n τ τend ν s := by
  unfold pay value
  split <;> positivity

theorem pay_end (X Y Z : Finset G) (b : Finset G → ℝ) (τend ν : ℝ) (s : Finset G) :
    indicator (meets X Y Z) s ≤ pay X Y Z b 0 τend τend ν s := by
  classical
  unfold indicator
  split
  next h =>
    have he : X \ s = ∅ := sdiff_eq_empty_iff_subset.mpr h.1
    have hv : viable X Y Z s := ⟨by simpa [pending,he] using h.2.1,h.2.2⟩
    simp [pay,hv,he,value,exponent]
  exact pay_nonneg _ _ _ _ _ _ _ _ _

theorem viable_pred {X Y Z s : Finset G} {x : G} (hx : x ∈ available s)
    (h : viable X Y Z (insert x s)) : viable X Y Z s := by
  refine ⟨?_,Disjoint.mono_left (subset_insert x s) h.2⟩
  intro y hy
  by_cases he : y = x
  · exact he.symm ▸ hx
  apply available_anti (subset_insert x s)
  apply h.1
  simpa [pending,he] using hy

theorem choice_sum (X s : Finset G) (F : Finset G) (u v : ℝ) (g : Finset G → ℝ)
    (hq : available s ≠ ∅) (hp : F ⊆ available s) (ha : X \ s ⊆ available s)
    (h : ∀ x ∈ available s, g (insert x s) ≤
      u * indicator (fun t => F ⊆ available t) (insert x s) + if x ∈ X \ s then v else 0) :
    step s g ≤ (1 - (danger s F).card / ((available s).card : ℝ))*u +
      ((X \ s).card : ℝ) * (1 / ((available s).card : ℝ)) * v := by
  have he : (available s).filter (fun x => x ∈ X \ s) = X \ s := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => ha h))
  rw [← one_step_survival hq hp]
  simp only [step,hq,↓reduceIte]
  refine (div_le_div_of_nonneg_right (sum_le_sum h) (by positivity :
    0 ≤ ((available s).card : ℝ))).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,he,sum_const,nsmul_eq_mul]
  ring

theorem pay_step (X Y Z : Finset G) (b : Finset G → ℝ) (s : Finset G)
    (n : ℕ) (τ τ' τend ν ε : ℝ) (ht : τ' ≤ τend)
    (hq : available s ≠ ∅)
    (hc : viable X Y Z s →
      (1 - (danger s (pending X Y s)).card / ((available s).card : ℝ)
          ≤ exp (ε-b s*(τ'-τ))) ∧
      ((1 / ((available s).card : ℝ))*exp (b s*(τ'-τ)-3*τ'-ν) ≤ exp ε) ∧
      ∀ x ∈ available s, viable X Y Z (insert x s) →
        (x ∈ X \ s → b s ≤ b (insert x s)+3) ∧ (x ∉ X \ s → b (insert x s) = b s)) :
    step s (pay X Y Z b n τ' τend ν) ≤ exp ε * pay X Y Z b (n+1) τ τend ν s := by
  classical
  by_cases hv : viable X Y Z s
  case neg =>
    have he : step s (pay X Y Z b n τ' τend ν) = step s (fun _ => 0) := by
      apply average_congr hq
      intro x hx
      simp [pay,show ¬ viable X Y Z (insert x s) from fun h => hv (viable_pred hx h)]
    rw [he,step_const]
    exact mul_nonneg (exp_pos _).le (pay_nonneg _ _ _ _ _ _ _ _ _)
  obtain ⟨hs,hp,hb⟩ := hc hv
  have ha : X \ s ⊆ available s := fun _ h => hv.1 (mem_union_left _ h)
  have he : pay X Y Z b (n+1) τ τend ν s = value (n+1) (X \ s).card (b s) τ τend ν := by
    simp [pay,hv]
  rw [he]
  refine le_trans ?_ (scalar_step hs hp)
  apply choice_sum X s (pending X Y s) _ _ _ hq hv.1 ha
  intro x hx
  by_cases h : viable X Y Z (insert x s)
  case neg =>
    simp only [pay,h,ite_false]
    apply add_nonneg
    · apply mul_nonneg
      · unfold value; positivity
      · unfold indicator;split <;> norm_num
    split
    · unfold bonus; positivity
    exact le_rfl
  obtain ⟨h1,h2⟩ := hb x hx h
  by_cases hx' : x ∈ X \ s
  · have hX : X \ insert x s = (X \ s).erase x := by
      ext y; simp;tauto
    have hcard := card_pos.mpr (show (X \ s).Nonempty from ⟨x,hx'⟩)
    simp only [pay,h,ite_true,hX,card_erase_of_mem hx',hx']
    exact (bonus_bound hcard ht (h1 hx')).trans (le_add_of_nonneg_left
      (mul_nonneg (by unfold value;positivity) (by unfold indicator;split <;> norm_num)))
  · have hX : X \ insert x s = X \ s := by
      ext y
      by_cases he : y = x
      · subst y; simp [hx']
      simp [he]
    have hv' : pending X Y s ⊆ available (insert x s) := by simpa [pending,hX] using h.1
    simp [pay,h,h2 hx',hx',hX,indicator,hv']

end Protected
end
end Response.SumFree
