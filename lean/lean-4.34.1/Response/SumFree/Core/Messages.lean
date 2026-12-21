module

public import Response.SumFree.Core.Queries
@[expose] public section

namespace Response.SumFree
open Finset
noncomputable section
variable {L V : Type*} [DecidableEq L] [Fintype V] [Nonempty V]

def batch (F : (L → V) → ℝ) : List L → (L → V) → ℝ
  | [], env => F env
  | x :: xs, env => (∑ u, batch F xs (Function.update env x u)) / Fintype.card V

omit [Nonempty V] in
theorem batch_append (F : (L → V) → ℝ) (xs ys : List L) (env : L → V) :
    batch F (xs ++ ys) env = batch (batch F ys) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,batch,ih]

omit [Nonempty V] in
theorem batch_mono (F H : (L → V) → ℝ) (xs : List L) (env : L → V)
    (h : ∀ t, (∀ y ∉ xs, t y = env y) → F t ≤ H t) :
    batch F xs env ≤ batch H xs env := by
  induction xs generalizing env with
  | nil => exact h env (fun _ _ => rfl)
  | cons x xs ih =>
    rw [batch,batch]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro u _
    apply ih
    intro t ht
    apply h
    intro y hy
    simp only [List.mem_cons,not_or] at hy
    rw [ht y hy.2,Function.update_of_ne hy.1]

omit [Nonempty V] in
theorem batch_congr (F H : (L → V) → ℝ) (xs : List L) (env : L → V)
    (h : ∀ t, (∀ y ∉ xs, t y = env y) → F t = H t) :
    batch F xs env = batch H xs env :=
  (batch_mono _ _ _ _ fun t ht => (h t ht).le).antisymm
    (batch_mono _ _ _ _ fun t ht => (h t ht).symm.le)

theorem batch_const (a : ℝ) (xs : List L) (env : L → V) :
    batch (fun _ => a) xs env = a := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hc]

omit [Nonempty V] in
theorem batch_scale (a : ℝ) (F : (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun t => a * F t) xs env = a * batch F xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [batch,ih,← mul_sum,mul_div_assoc]

theorem batch_complement (F : (L → V) → ℝ) (xs : List L) (env : L → V) :
    batch (fun t => 1 - F t) xs env = 1 - batch F xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [batch,ih,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      sub_div,mul_one,div_self hc]

omit [Nonempty V] in
theorem batch_fresh (F : (L → V) → ℝ) (xs : List L) (env env' : L → V)
    (h : ∀ t u, (∀ y ∈ xs, t y = u y) → F t = F u) :
    batch F xs env = batch F xs env' := by
  suffices H : ∀ pre : List L, ∀ a b : L → V,
      (∀ t u, (∀ y ∈ pre, t y = u y) → (∀ y ∉ pre, t y = a y ∧ u y = b y) → F t = F u) →
      batch F pre a = batch F pre b from H xs env env' (fun t u ht _ => h t u ht)
  intro pre
  induction pre with
  | nil => exact fun a b hab => hab a b (by simp) (by simp)
  | cons x tail ih =>
    intro a b hab
    rw [batch,batch]
    congr 1
    apply sum_congr rfl
    intro v _
    apply ih
    intro t u ht hu
    apply hab
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · by_cases hmem : y ∈ tail
        · exact ht y hmem
        · obtain ⟨h1,h2⟩ := hu y hmem
          simpa using h1.trans (by rw [Function.update_self,← Function.update_self y v b,← h2])
      · exact ht y hm
    · intro y hy
      simp only [List.mem_cons,not_or] at hy
      simpa [Function.update_of_ne hy.1] using hu y hy.2

omit [Nonempty V] in
theorem batch_product {E : Type*} (es : List E) (slots : E → List L)
    (F : E → (L → V) → ℝ) (q : E → ℝ)
    (hdep : ∀ e ∈ es, ∀ t u, (∀ y ∈ slots e, t y = u y) → F e t = F e u)
    (havg : ∀ e ∈ es, ∀ env, batch (F e) (slots e) env = q e)
    (hn : (es.flatMap slots).Nodup) (env : L → V) :
    batch (fun t => (es.map (fun e => F e t)).prod) (es.flatMap slots) env =
      (es.map q).prod := by
  induction es generalizing env with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,List.nodup_append] at hn
    obtain ⟨_,ht,hd⟩ := hn
    let rest := fun t => (es.map (fun a => F a t)).prod
    have hr : ∀ t, batch (fun u => F e u * rest u) (es.flatMap slots) t =
        (es.map q).prod * F e t := by
      intro t
      have h1 := ih (fun a ha => hdep a (List.mem_cons_of_mem _ ha))
        (fun a ha => havg a (List.mem_cons_of_mem _ ha)) ht t
      trans batch (fun u => F e t * rest u) (es.flatMap slots) t
      · apply batch_congr
        intro u hu
        rw [hdep e (by simp) u t (fun y hy => hu y (fun hm => hd y hy y hm rfl))]
      · rw [batch_scale, mul_comm]
        unfold rest
        rw [h1]
    simp only [List.map_cons,List.prod_cons,List.flatMap_cons]
    rw [batch_append]
    change batch (batch (fun u => F e u * rest u) (es.flatMap slots)) (slots e) env = _
    rw [funext hr,batch_scale,havg e (by simp),mul_comm]

omit [Nonempty V] in
theorem batch_singletons (B : Finset L) (F : L → V → ℝ) (env : L → V) :
    batch (fun t => ∏ y ∈ B, F y (t y)) B.toList env =
      ∏ y ∈ B, ((∑ u, F y u) / Fintype.card V) := by
  have h := batch_product B.toList (fun y => [y]) (fun y t => F y (t y))
    (fun y => (∑ u, F y u) / Fintype.card V)
    (by intro e _ t u he; rw [he e (by simp)])
    (by intro e _ t; simp [batch])
    (by simpa using B.nodup_toList) env
  simpa [prod_toList] using h

omit [Nonempty V] in
theorem draw_load (xs : List L) (next : (L → V) → ClockRead L V (Option Bool))
    (env : L → V) (pay : Option Bool → ℝ) :
    (ClockRead.load next xs env).draw pay =
      batch (fun t => (next t).draw pay) xs env := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih => simp only [ClockRead.load,ClockRead.draw,batch,ih]

end
end Response.SumFree

/-! ## Independent occurrence messages for the actual residual host -/

namespace Response.SumFree
open Finset
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

abbrev Message (H : Type) (m : ℕ) := Finset H → H → Fin m → ℝ

def rows (s T P : Finset H) :=
  (possibilities s T).filter (fun e => insert e.1 e.2 ≠ P)

def childMass (M : Message H m) (r : H → Fin m) (e : Event H) :=
  ∏ y ∈ e.2, M (insert e.1 e.2) y (r y)

def rawGate (M : Message H m) (u : Fin m) (e : Event H) (r : H → Fin m) :=
  1 - ∏ y ∈ e.2, if r y < u then M (insert e.1 e.2) y (r y) else 0

def gate (M : Message H m) (u : Fin m) (e : Event H) :=
  1 - ∏ y ∈ e.2,
    ((∑ v : Fin m, if v < u then M (insert e.1 e.2) y v else 0) / Fintype.card (Fin m))

def Ready (T P : Finset H) (r : H → Fin m) : Prop :=
  P = ∅ ∨ ∀ x ∈ T, ∃ y ∈ P, r x < r y

structure ValidMessage (s : Finset H) (M : Message H m) : Prop where
  bounds : ∀ P x u, 0 ≤ M P x u ∧ M P x u ≤ 1
  equation : ∀ P x u, SafeRows s {x} →
    M P x u = ∏ e ∈ rows s {x} P, gate M u e

omit [NeZero m] in
theorem message_rows (s T P : Finset H) (r : H → Fin m) (M : Message H m)
    (h : ValidMessage s M) (hs : SafeRows s T) :
    (∏ e ∈ rows s T P, gate M (r e.1) e) = ∏ x ∈ T, M P x (r x) := by
  classical
  have hm : ∀ e ∈ rows s T P, e.1 ∈ T := by
    intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).2.1
  rw [← prod_fiberwise_of_maps_to (g := Prod.fst) hm]
  apply prod_congr rfl
  intro x hx
  have h1 : SafeRows s {x} := by
    intro y hy
    exact hs y ((singleton_subset_iff.mpr hx) hy)
  rw [h.equation P x (r x) h1]
  have he : (rows s T P).filter (fun e => e.1 = x) = rows s {x} P := by
    classical
    ext e
    simp only [rows,possibilities,mem_filter,mem_singleton]
    grind
  rw [he]
  apply prod_congr rfl
  intro e he'
  have hh : e.1 = x := mem_singleton.mp (mem_filter.mp (mem_filter.mp he').1).2.1
  rw [hh]

omit [NeZero m] in
theorem agenda_gate (s T P : Finset H) (r env : H → Fin m) (M : Message H m)
    (h : Ready T P r) (he : ∀ x ∈ T, r x = env x) :
    ((agenda s r T).map (fun e => 1 - childMass M r e)).prod =
      ∏ e ∈ rows s T P, rawGate M (env e.1) e r := by
  classical
  let A := (possibilities s T).filter fun e => ∀ y ∈ e.2, r y < r e.1
  have h1 : ((agenda s r T).map (fun e => 1 - childMass M r e)).prod =
      ∏ e ∈ A, (1 - childMass M r e) := by
    have hh : (agenda s r T).Perm A.toList := List.mergeSort_perm _ _
    rw [(hh.map (fun e => 1 - childMass M r e)).prod_eq]
    simp
  have hs : A ⊆ rows s T P := by
    intro e hm
    obtain ⟨hp,hlt⟩ := mem_filter.mp hm
    obtain ⟨_,hx,hc⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨hp,?_⟩
    intro eq
    rcases h with rfl | h
    · exact ((insert_nonempty _ _).ne_empty) eq
    obtain ⟨y,hy,hl⟩ := h _ hx
    rw [← eq] at hy
    rcases mem_insert.mp hy with e'|hy
    · exact lt_irrefl _ (by rwa [e'] at hl)
    · exact (not_lt.mpr hl.le) (hlt _ hy)
  rw [h1]
  trans ∏ e ∈ A, rawGate M (env e.1) e r
  · apply prod_congr rfl
    intro e hm
    obtain ⟨hp,hlt⟩ := mem_filter.mp hm
    have hx := (mem_filter.mp hp).2.1
    rw [← he e.1 hx]
    unfold childMass rawGate
    rw [prod_ite_of_true hlt]
  · apply prod_subset hs
    intro e hr hn
    have hp := (mem_filter.mp hr).1
    have hx := (mem_filter.mp hp).2.1
    have hf : ¬ ∀ y ∈ e.2, r y < r e.1 := fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
    push Not at hf
    obtain ⟨y,hy,hl⟩ := hf
    rw [← he e.1 hx]
    unfold rawGate
    rw [prod_eq_zero hy (by simp [not_lt.mpr hl]),sub_zero]

theorem batch_gates (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) (hs : SafeRows s T) (hd : (slots s T P).Nodup) :
    batch (fun r => ∏ e ∈ rows s T P, rawGate M (env e.1) e r) (slots s T P) env =
      ∏ x ∈ T, M P x (env x) := by
  let es := (rows s T P).toList
  let F := fun e : Event H => rawGate M (env e.1) e
  let q := fun e : Event H => gate M (env e.1) e
  have hdep : ∀ e ∈ es, ∀ t u, (∀ y ∈ e.2.toList, t y = u y) → F e t = F e u := by
    intro e _ t u he
    unfold F rawGate
    congr 1
    apply prod_congr rfl
    intro y hy
    rw [he y (mem_toList.mpr hy)]
  have havg : ∀ e ∈ es, ∀ r, batch (F e) e.2.toList r = q e := by
    intro e _ r
    unfold F rawGate q gate
    rw [batch_complement]
    congr 1
    exact batch_singletons e.2
      (fun y v => if v < env e.1 then M (insert e.1 e.2) y v else 0) r
  have he := batch_product es (fun e => e.2.toList) F q hdep havg hd env
  rw [← message_rows s T P env M hM hs]
  simp only [es,F,q] at he
  simpa [slots,rows] using he

omit [NeZero m] in
theorem target_bounds (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) :
    0 ≤ (∏ x ∈ T, M P x (env x)) ∧ (∏ x ∈ T, M P x (env x)) ≤ 1 := by
  constructor
  · exact prod_nonneg fun _ _ => (hM.bounds _ _ _).1
  · have hh := prod_le_prod₀ (s := T) (f := fun x => M P x (env x)) (g := fun _ => 1)
      (fun _ _ => (hM.bounds _ _ _).1) (fun _ _ => (hM.bounds _ _ _).2)
    simpa using hh

theorem adaptive_bracket (s T P : Finset H) (env : H → Fin m) (M : Message H m)
    (hM : ValidMessage s M) (hready : Ready T P env) (k : ℕ) :
    Bracket (adaptive s (safeMask s) k T P env) (∏ x ∈ T, M P x (env x)) := by
  induction k generalizing T P env with
  | zero =>
    have h := target_bounds s T P env M hM
    exact ⟨h.1,sub_nonneg.mpr h.2⟩
  | succ k ih =>
    rw [adaptive]
    split
    case isFalse =>
      have h := target_bounds s T P env M hM
      exact ⟨h.1,sub_nonneg.mpr h.2⟩
    rename_i mask
    simp only [safeMask,decide_eq_true_eq] at mask
    obtain ⟨hs,hd,hf⟩ := mask
    let child := fun (r : H → Fin m) (e : Event H) => adaptive s (safeMask s) k e.2 (insert e.1 e.2) r
    let next := fun r => runAgenda (child r) (agenda s r T)
    let F := fun r => ∏ e ∈ rows s T P, rawGate M (env e.1) e r
    have hstep : ∀ r, (∀ y ∉ slots s T P, r y = env y) → Bracket (next r) (F r) := by
      intro r hr
      have ht : ∀ y ∈ T, r y = env y := fun y hy => hr y fun h => (hf y h).1 hy
      have hp : ∀ y ∈ P, r y = env y := fun y hy => hr y fun h => (hf y h).2 hy
      have hready' : Ready T P r := by
        rcases hready with he|he
        · exact .inl he
        right
        intro x hx
        obtain ⟨y,hy,hl⟩ := he _ hx
        exact ⟨y,hy,by rwa [ht _ hx,hp _ hy]⟩
      unfold next F
      rw [← agenda_gate s T P r env M hready' ht]
      apply agenda_bracket
      intro e he
      have ha := ((mem_agenda _ _ _ _).mp he).2
      exact ih _ _ r (.inr fun y hy => ⟨e.1,mem_insert_self _ _,ha _ hy⟩)
    have hprod : batch F (slots s T P) env = ∏ x ∈ T, M P x (env x) :=
      batch_gates s T P env M hM hs hd
    change Bracket (ClockRead.load next (slots s T P) env) _
    rw [← hprod]
    constructor
    · rw [draw_load]
      exact batch_mono _ _ _ _ (fun r hr => (hstep r hr).accept)
    · rw [draw_load,← batch_complement]
      exact batch_mono _ _ _ _ (fun r hr => (hstep r hr).reject)

def rootMean (M : Message H m) (x : H) : ℝ :=
  (∑ u : Fin m, M ∅ x u) / Fintype.card (Fin m)

theorem independent_success (s : Finset H) (x : H) (k : ℕ) (M : Message H m)
    (hM : ValidMessage s M) :
    gridPay m s x k successful ≤ rootMean M x := by
  unfold gridPay gridTree
  refine (ClockRead.prune_le _ _ _ success_nonneg rfl).trans ?_
  rw [ClockRead.draw]
  unfold rootMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  simpa using (adaptive_bracket s {x} ∅ (fun _ => u) M hM (.inl rfl) k).accept

omit [NeZero m] in
theorem unit_product {α : Type*} (a : Finset α) (f : α → ℝ)
    (h : ∀ x ∈ a, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∏ x ∈ a, f x) ∧ (∏ x ∈ a, f x) ≤ 1 := by
  refine ⟨prod_nonneg (fun x hx => (h x hx).1),?_⟩
  have he := prod_le_prod₀ (s := a) (f := f) (g := fun _ => 1)
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
  simpa using he

omit [AddCommGroup H] [Fintype H] in
theorem gate_bounds (M : Message H m) (u : Fin m) (e : Event H)
    (h : ∀ P x v, 0 ≤ M P x v ∧ M P x v ≤ 1) :
    0 ≤ gate M u e ∧ gate M u e ≤ 1 := by
  let f := fun y v => if v < u then M (insert e.1 e.2) y v else 0
  have hf : ∀ y v, 0 ≤ f y v ∧ f y v ≤ 1 := by
    intro y v
    unfold f
    split
    · exact h _ _ _
    · norm_num
  have hg : ∀ y, 0 ≤ (∑ v, f y v) / Fintype.card (Fin m) ∧
      (∑ v, f y v) / Fintype.card (Fin m) ≤ 1 := by
    intro y
    have hc : 0 < (Fintype.card (Fin m) : ℝ) := by exact_mod_cast Fintype.card_pos
    refine ⟨div_nonneg (sum_nonneg (fun v _ => (hf y v).1)) hc.le,?_⟩
    rw [div_le_iff₀ hc]
    simpa using (sum_le_sum (s := univ) (f := f y) (g := fun _ => 1)
      (fun v _ => (hf y v).2))
  have hprod := unit_product e.2 (fun y => (∑ v, f y v) / Fintype.card (Fin m)) (fun y _ => hg y)
  exact ⟨sub_nonneg.mpr hprod.2,sub_le_self _ hprod.1⟩

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem gate_congr {M M' : Message H m} (u : Fin m) (e : Event H)
    (he : ∀ P x v, v < u → M P x v = M' P x v) : gate M u e = gate M' u e := by
  unfold gate
  congr 1
  apply prod_congr rfl
  intro y _
  congr 1
  apply sum_congr rfl
  intro v _
  split
  · exact he _ _ _ (by assumption)
  · rfl

def iterMessage (host : Finset H → H → Finset (Event H)) : ℕ → Message H m
  | 0, _, _, _ => 0
  | k+1, P, x, u => ∏ e ∈ host P x, gate (iterMessage host k) u e

omit [AddCommGroup H] [Fintype H] in
theorem iter_bounds (host : Finset H → H → Finset (Event H)) (k : ℕ) :
    ∀ P x (u : Fin m), 0 ≤ iterMessage host k P x u ∧ iterMessage host k P x u ≤ 1 := by
  induction k with
  | zero => intros; simp [iterMessage]
  | succ k ih =>
    intro P x u
    rw [iterMessage]
    exact unit_product _ _ (fun e _ => gate_bounds _ u e ih)

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem iter_stable (host : Finset H → H → Finset (Event H)) (k : ℕ) :
    ∀ P x (u : Fin m), u.val < k → iterMessage host (k+1) P x u = iterMessage host k P x u := by
  induction k with
  | zero => intro P x u hu; omega
  | succ k ih =>
    intro P x u hu
    rw [iterMessage]
    conv_rhs => rw [iterMessage]
    apply prod_congr rfl
    intro e _
    apply gate_congr
    intro Q y v hv
    exact ih Q y v (by have : v.val < u.val := hv; omega)

def treeMessage (host : Finset H → H → Finset (Event H)) : Message H m :=
  iterMessage host m

omit [NeZero m] [AddCommGroup H] [Fintype H] in
theorem tree_equation (host : Finset H → H → Finset (Event H))
    (P : Finset H) (x : H) (u : Fin m) :
    treeMessage host P x u = ∏ e ∈ host P x, gate (treeMessage host) u e := by
  unfold treeMessage
  exact (iter_stable host m P x u u.isLt).symm

theorem tree_valid (s : Finset H) (host : Finset H → H → Finset (Event H))
    (h : ∀ P x, SafeRows s {x} → host P x = rows s {x} P) :
    ValidMessage (m := m) s (treeMessage host) := by
  refine ⟨iter_bounds host m,?_⟩
  intro P x u hx
  rw [tree_equation,h _ _ hx]

def ordinary (s : Finset H) (x : H) : Prop := x ≠ -x ∧ -x ∉ s

open scoped Classical in
def idealHost (s P : Finset H) (x : H) :=
  (rows s {x} P).filter fun e =>
    ordinary s x ∧ (∀ y ∈ e.2, ordinary s y) ∧
    (∀ y, e.2 = {y} → x + y ∈ s ∨ x - y ∈ s ∨ y - x ∈ s)

omit [NeZero m] in
theorem ideal_rows (s P : Finset H) (x : H) (h : SafeRows s {x}) :
    idealHost s P x = rows s {x} P := by
  classical
  apply filter_eq_self.mpr
  rintro ⟨z,B⟩ he
  obtain ⟨hz,hb⟩ := (mem_filter.mp (mem_filter.mp he).1).2
  change z ∈ ({x} : Finset H) at hz
  obtain rfl := mem_singleton.mp hz
  obtain ⟨hx,hc,ha⟩ := h z (by simp)
  refine ⟨⟨hx.1,hx.2.1⟩,fun y hy => ⟨(hc B hb y hy).1,(hc B hb y hy).2.1⟩,?_⟩
  intro y heq
  change B = {y} at heq
  subst B
  rcases hb with ⟨u,hu,hzu,hu',he⟩ | ⟨u,_,v,_,_,_,huv,_,he⟩
  · have : y = u := singleton_inj.mp he
    subst y
    obtain ⟨h₁,h₂,_⟩ := ha u hu hzu hu'
    rcases hu' with h'|h'|h'|h'|h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact (h₁ h').elim
    · exact (h₂ h').elim
  · change ({y} : Finset H) = {u,v} at he
    have hu : u = y := mem_singleton.mp (he.symm ▸ (show u ∈ ({u,v} : Finset H) by simp))
    have hv : v = y := mem_singleton.mp (he.symm ▸ (show v ∈ ({u,v} : Finset H) by simp))
    exact (huv (hu.trans hv.symm)).elim

open scoped Classical in
def maskedMean (m : ℕ) (s : Finset H) (x : H) :=
  if clean s x then rootMean (m := m) (treeMessage (idealHost s)) x else 0

theorem grid_success_le (s : Finset H) (x : H) (k : ℕ) :
    gridPay m s x k successful ≤ maskedMean m s x := by
  classical
  unfold maskedMean
  split
  · exact independent_success s x k _ (tree_valid s _ (ideal_rows s))
  next hx =>
    have hh : safeMask s {x} ∅ = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      exact hx ((of_decide_eq_true he).1 x (mem_singleton_self x)).1
    unfold gridPay gridTree
    refine (ClockRead.prune_le _ _ _ success_nonneg rfl).trans ?_
    cases k <;> simp [ClockRead.draw,adaptive,hh,successful]



theorem bennett_of_tree_messages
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
      ∀ x ∈ available t, maskedMean (M k) t x ≤ 3*Real.log (1+d k)/(2*d k))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_iid_grid r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hi⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  exact (grid_success_le t x (depth k)).trans (hi x hx)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

def flux (ρ z : ℝ) := exp (-z - ρ*z^2)

def scalarGrid (ρ h : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => scalarGrid ρ h i + h * flux ρ (scalarGrid ρ h i)

theorem scalar_increase {ρ h : ℝ} (hh : 0 ≤ h) (i : ℕ) :
    0 ≤ scalarGrid ρ h i := by
  induction i with
  | zero => simp [scalarGrid]
  | succ i ih =>
    rw [scalarGrid]
    exact add_nonneg ih (mul_nonneg hh (exp_pos _).le)

theorem scalar_exp {ρ h : ℝ} (hr : 0 ≤ ρ) (hh : 0 ≤ h) (ht : h ≤ 1/2) (i : ℕ) :
    exp (scalarGrid ρ h i) ≤ 1 + 2*h*i := by
  induction i with
  | zero => simp [scalarGrid]
  | succ i ih =>
    let z := scalarGrid ρ h i
    have hz : 0 ≤ z := scalar_increase hh i
    have hf : flux ρ z ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr (sq_nonneg z)])
    have hu : 0 ≤ h * flux ρ z := mul_nonneg hh (exp_pos _).le
    have hv : h * flux ρ z ≤ 1/2 := (mul_le_of_le_one_right hh hf).trans ht
    have he : exp (h * flux ρ z) ≤ 1 + 2*(h * flux ρ z) := by
      apply (exp_bound_div_one_sub_of_interval hu (by linarith)).trans
      rw [div_le_iff₀ (by linarith : 0 < 1 - h * flux ρ z)]
      nlinarith
    have hk : exp z * flux ρ z ≤ 1 := by
      rw [flux,← exp_add,exp_le_one_iff]
      linarith [mul_nonneg hr (sq_nonneg z)]
    rw [scalarGrid,exp_add,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left he (exp_pos z).le).trans ?_
    change exp z ≤ _ at ih
    nlinarith [mul_le_mul_of_nonneg_left hk hh]

theorem scalar_endpoint {ρ d : ℝ} {m : ℕ} [NeZero m] (hr : 0 ≤ ρ) (hd : 0 < d)
    (hm : d / m ≤ 1/2) (hl : 4 ≤ log (1+d)) :
    scalarGrid ρ (d / m) m + 1 ≤ 3*log (1+d)/2 := by
  have h := scalar_exp hr (by positivity) hm m
  have he : 1 + 2*(d / m)*m = 1 + 2*d := by
    rw [mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  rw [he] at h
  have hu : scalarGrid ρ (d / m) m ≤ log (1+d)+1 := by
    rw [← exp_le_exp,exp_add,exp_log (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (show 0 ≤ 1+d by positivity)]
  linarith

variable {H : Type} {m : ℕ}

def cumulative (M : Message H m) (P : Finset H) (x : H) (i : ℕ) :=
  (∑ u : Fin m, if u.val < i then M P x u else 0) / Fintype.card (Fin m)

theorem cumulative_zero (M : Message H m) (P : Finset H) (x : H) :
    cumulative M P x 0 = 0 := by simp [cumulative]

theorem cumulative_succ (M : Message H m) (P : Finset H) (x : H) (u : Fin m) :
    cumulative M P x (u.val+1) = cumulative M P x u.val + M P x u / m := by
  have he : ∀ v : Fin m, (if v.val < u.val+1 then M P x v else 0) =
      (if v.val < u.val then M P x v else 0) + (if v = u then M P x v else 0) := by
    intro v
    by_cases h : v = u
    · simp [h]
    have : v.val ≠ u.val := fun a => h (Fin.ext a)
    simp [h,show v.val < u.val+1 ↔ v.val < u.val by omega]
  simp only [cumulative,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Fintype.card_fin,add_div]

theorem cumulative_full (M : Message H m) (x : H) :
    cumulative M ∅ x m = rootMean M x := by
  simp [cumulative,rootMean]

def deviation (M : Message H m) (d ρ : ℝ) (x : H) (i : ℕ) :=
  d * cumulative M ∅ x i - scalarGrid ρ (d/m) i

theorem deviation_succ (M : Message H m) (d ρ : ℝ) (x : H) (u : Fin m) :
    deviation M d ρ x (u.val+1) = deviation M d ρ x u.val +
      (d/m)*(M ∅ x u - flux ρ (scalarGrid ρ (d/m) u.val)) := by
  unfold deviation
  rw [cumulative_succ,scalarGrid]
  ring

theorem root_mean_bound [NeZero m] (M : Message H m) (x : H)
    {ρ d : ℝ} (hr : 0 ≤ ρ) (hd : 0 < d) (hm : d / m ≤ 1/2)
    (hl : 4 ≤ log (1+d)) (hx : deviation M d ρ x m ≤ 1) :
    rootMean M x ≤ 3*log (1+d)/(2*d) := by
  rw [deviation,cumulative_full] at hx
  rw [le_div_iff₀ (by positivity : 0 < 2*d)]
  linarith [scalar_endpoint hr hd hm hl]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem exp_minus_one {x a : ℝ} (ha : 0 ≤ a) (hx : x ≤ a) :
    |exp x - 1| ≤ exp a * |x| := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr (one_le_exp hp))]
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) hp]
  · rw [abs_of_nonpos hn,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr hn))]
    nlinarith [add_one_le_exp x,mul_le_mul_of_nonneg_right (one_le_exp ha) (neg_nonneg.mpr hn)]

theorem scalar_contract {μ a t : ℝ} (hm : |μ| ≤ 1) (ha : 0 ≤ a) (hb : a ≤ 2)
    (ht : 0 ≤ t) (hu : t * exp 2 * 2 ≤ 1) :
    |μ + t * (exp (-μ*a)-1)| ≤ |μ| := by
  have hh : |-μ*a| ≤ 2*|μ| := by
    rw [abs_mul,abs_neg,abs_of_nonneg ha,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have he := exp_minus_one (by norm_num : (0 : ℝ) ≤ 2)
    (show -μ*a ≤ 2 by linarith [le_abs_self (-μ*a)])
  have h : |t * (exp (-μ*a)-1)| ≤ |μ| := by
    rw [abs_mul,abs_of_nonneg ht]
    calc
      _ ≤ t * (exp 2 * (2*|μ|)) := mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le)) ht
      _ = (t*exp 2*2)*|μ| := by ring
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hu
  rcases le_total 0 μ with hp | hn
  · have hs := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ha)))
    rw [abs_of_nonneg hp] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith
  · have hs := mul_nonneg ht (sub_nonneg.mpr
      (one_le_exp (mul_nonneg (neg_nonneg.mpr hn) ha)))
    rw [abs_of_nonpos hn] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith

variable {H : Type}

/-- On a finite support take absolute mean plus a norm of the centered vector. -/
structure Oscillation (A : Finset H) where
  mean : (H → ℝ) → ℝ
  energy : (H → ℝ) → ℝ
  cost : ℝ
  cost_pos : 0 ≤ cost
  zero : energy (fun _ => 0) = 0
  nonneg : ∀ x, 0 ≤ energy x
  mean_le : ∀ x, |mean x| ≤ energy x
  control : ∀ x v, v ∈ A → |x v| ≤ cost * energy x
  shift : ∀ x a, energy (fun v => x v + a) = energy x - |mean x| + |mean x + a|
  perturb : ∀ x y t, 0 ≤ t → energy (fun v => x v + t*y v) ≤ energy x + t*energy y

def discrepancy (M : Message H m) (d ρ μ : ℝ) (u : Fin m) (x : H) :=
  let z := scalarGrid ρ (d/m) u.val
  M ∅ x u / flux ρ z - exp (-μ*(1 + 2*ρ*z + ρ*μ))

def δrow (M : Message H m) (d ρ : ℝ) (i : ℕ) (x : H) := deviation M d ρ x i

theorem osc_step {A : Finset H} (O : Oscillation A) (M : Message H m)
    (d ρ : ℝ) (u : Fin m)
    (hm : |O.mean (δrow M d ρ u.val)| ≤ 1)
    (ha : let μ := O.mean (δrow M d ρ u.val)
          let z := scalarGrid ρ (d/m) u.val
          0 ≤ 1 + 2*ρ*z + ρ*μ ∧ 1 + 2*ρ*z + ρ*μ ≤ 2)
    (ht : 0 ≤ d / m * flux ρ (scalarGrid ρ (d/m) u.val))
    (hu : d / m * flux ρ (scalarGrid ρ (d/m) u.val) * exp 2 * 2 ≤ 1) :
    O.energy (δrow M d ρ (u.val+1)) ≤ O.energy (δrow M d ρ u.val) +
      (d/m * flux ρ (scalarGrid ρ (d/m) u.val)) *
        O.energy (discrepancy M d ρ (O.mean (δrow M d ρ u.val)) u) := by
  let x := δrow M d ρ u.val
  let z := scalarGrid ρ (d/m) u.val
  let μ := O.mean x
  let a := 1 + 2*ρ*z + ρ*μ
  let t := d/m * flux ρ z
  let c := t * (exp (-μ*a)-1)
  let y := discrepancy M d ρ μ u
  have hid : δrow M d ρ (u.val+1) = fun v => x v + c + t * y v := by
    funext v
    change deviation _ _ _ _ _ = _
    rw [deviation_succ]
    change x v + (d/m)*(M ∅ v u - flux ρ z) =
      x v + t * (exp (-μ*a)-1) + t * (M ∅ v u / flux ρ z - exp (-μ*a))
    unfold t
    have hp : flux ρ z ≠ 0 := (exp_pos _).ne'
    field_simp
    ring
  rw [hid]
  refine (O.perturb (fun v => x v + c) y t ht).trans ?_
  rw [O.shift]
  have hc : |O.mean x + c| ≤ |O.mean x| := scalar_contract hm ha.1 ha.2 ht hu
  exact add_le_add_left (by linarith : O.energy x - |O.mean x| + |O.mean x + c| ≤ O.energy x) _

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem scalar_mono {h ρ : ℝ} (hh : 0 ≤ h) : Monotone (scalarGrid ρ h) := by
  apply monotone_nat_of_le_succ
  intro i
  conv_rhs => rw [scalarGrid]
  exact le_add_of_nonneg_right (mul_nonneg hh (exp_pos _).le)

theorem iteration_barrier {a b r rateK ε z t : ℝ} (hε : 0 ≤ ε)
    (hl : 0 ≤ rateK) (ht : 0 ≤ t)
    (ha : a + ε ≤ ε * exp (rateK*z))
    (hr : r ≤ rateK * (a+ε)) (hb : b ≤ a + t*r) :
    b + ε ≤ ε * exp (rateK*(z+t)) := by
  calc
    _ ≤ (a+ε) * (rateK*t+1) := by nlinarith [mul_le_mul_of_nonneg_left hr ht]
    _ ≤ ε * exp (rateK*z) * (rateK*t+1) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ ε * exp (rateK*z) * exp (rateK*t) := mul_le_mul_of_nonneg_left
        (add_one_le_exp _) (by positivity)
    _ = _ := by rw [mul_assoc,← exp_add,mul_add]

variable {H : Type} {m : ℕ} {A : Finset H}

structure GridBudget (O : Oscillation A) (M : Message H m) (d ρ : ℝ) where
  rateK : ℝ
  ε : ℝ
  rate : 0 ≤ rateK
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  mesh : d / m * exp 2 * 2 ≤ 1
  slope : ρ*(2*scalarGrid ρ (d/m) m + 1) ≤ 1
  small : (O.cost + 1) * (ε * exp (rateK * scalarGrid ρ (d/m) m)) ≤ 1
  local_bound : ∀ u : Fin m, let x := δrow M d ρ u.val
    |O.mean x| ≤ 1 → (∀ v ∈ A, |x v| ≤ 1) →
      O.energy (discrepancy M d ρ (O.mean x) u) ≤ rateK * (O.energy x + ε)

namespace GridBudget
variable {O : Oscillation A} {M : Message H m} {d ρ : ℝ}
variable (b : GridBudget O M d ρ)

theorem inside (i : ℕ) (hi : i ≤ m)
    (h : O.energy (δrow M d ρ i) + b.ε ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) i)) :
    |O.mean (δrow M d ρ i)| ≤ 1 ∧ ∀ v ∈ A, |δrow M d ρ i v| ≤ 1 := by
  have hh : 0 ≤ d / m := div_nonneg b.positive.le (by positivity)
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (scalar_mono (ρ := ρ) hh hi) b.rate)) b.noise
  have hx : O.energy (δrow M d ρ i) ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) m) :=
    (le_add_of_nonneg_right b.noise).trans (h.trans he)
  have hh' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ O.cost+1 by linarith [O.cost_pos])).trans b.small
  have hz := O.nonneg (δrow M d ρ i)
  constructor
  · exact (O.mean_le _).trans (by nlinarith [mul_nonneg O.cost_pos hz])
  intro v hv
  exact (O.control _ v hv).trans (by linarith)

theorem propagate (i : ℕ) (hi : i ≤ m) :
    O.energy (δrow M d ρ i) + b.ε ≤ b.ε * exp (b.rateK * scalarGrid ρ (d/m) i) := by
  induction i with
  | zero =>
    have he : δrow M d ρ 0 = fun _ => 0 := by
      funext x
      simp [δrow,deviation,cumulative_zero,scalarGrid]
    rw [he,O.zero]
    simp [scalarGrid]
  | succ i ih =>
    let u : Fin m := ⟨i,hi⟩
    have hi' : i ≤ m := by omega
    have he := ih hi'
    obtain ⟨hm,hx⟩ := b.inside i hi' he
    have hh : 0 ≤ d/m := div_nonneg b.positive.le (by positivity)
    let z := scalarGrid ρ (d/m) i
    let μ := O.mean (δrow M d ρ i)
    have hz : 0 ≤ z := scalar_increase hh _
    have ht : 0 ≤ d/m * flux ρ z := mul_nonneg hh (exp_pos _).le
    have hp : flux ρ z ≤ 1 := exp_le_one_iff.mpr (by linarith [mul_nonneg b.mix (sq_nonneg z)])
    have hu : d/m * flux ρ z * exp 2 * 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh hp)
        (exp_pos _).le) (by norm_num : (0 : ℝ) ≤ 2)).trans b.mesh
    have H : z ≤ scalarGrid ρ (d/m) m := scalar_mono hh hi'
    have hs : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) b.mix).trans b.slope
    have ha : 0 ≤ 1+2*ρ*z+ρ*μ ∧ 1+2*ρ*z+ρ*μ ≤ 2 := by
      obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
      constructor <;> nlinarith [mul_nonneg b.mix hz,
        mul_le_mul_of_nonneg_left ha b.mix,mul_le_mul_of_nonneg_left hb b.mix]
    rw [scalarGrid]
    exact iteration_barrier b.noise b.rate ht he (b.local_bound u hm hx)
      (osc_step O M d ρ u hm ha ht hu)

include b in
theorem conclusion (x : H) (hx : x ∈ A) : |deviation M d ρ x m| ≤ 1 :=
  (b.inside m le_rfl (b.propagate m le_rfl)).2 x hx

include b in
theorem endpoint [NeZero m] (hl : 4 ≤ log (1+d)) (x : H) (hx : x ∈ A) :
    rootMean M x ≤ 3*log (1+d)/(2*d) := by
  have hh : 0 ≤ d/m := div_nonneg b.positive.le (by positivity)
  have hm : d/m ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_exp (by norm_num : (0 : ℝ) ≤ 2)) hh,b.mesh]
  exact root_mean_bound M x b.mix b.positive hm hl (le_trans (le_abs_self _) (b.conclusion x hx))

end GridBudget
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

open scoped Classical in
def ordinarySet {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] (s : Finset H) :=
  (available s).filter (ordinary s)

theorem bennett_of_local_grid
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
      ∃ (ρ : ℝ) (O : Oscillation (ordinarySet t)),
        Nonempty (GridBudget O (treeMessage (m := M k) (idealHost t)) (d k) ρ))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_tree_messages r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,O,⟨b⟩⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  classical
  unfold maskedMean
  split
  next h => exact b.endpoint hlog x (mem_filter.mpr ⟨hx,h.1,h.2.1⟩)
  next =>
    have := b.positive
    have : 0 < Real.log (1+d k) := by linarith
    positivity

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ}

theorem ideal_erase (s P : Finset H) (x : H) :
    idealHost s P x = (idealHost s ∅ x).filter (fun e => insert e.1 e.2 ≠ P) := by
  classical
  ext e
  simp only [idealHost,rows,mem_filter,ne_empty_iff_nonempty,insert_nonempty,ne_eq,and_true]
  tauto

theorem ideal_member (s : Finset H) (x : H) {e : Event H} (he : e ∈ idealHost s ∅ x) :
    e.1 = x ∧ x ∉ e.2 ∧ e.2.Nonempty ∧ e.2 ⊆ ordinarySet s ∧
      (e.2.card = 1 ∨ e.2.card = 2) := by
  classical
  obtain ⟨h,_,ho,_⟩ := mem_filter.mp he
  obtain ⟨hx,hc⟩ := (mem_filter.mp (mem_filter.mp h).1).2
  have ha := candidate_available hc
  have hx' := mem_singleton.mp hx
  refine ⟨hx',?_,hc.nonempty,fun y hy => mem_filter.mpr ⟨ha hy,ho y hy⟩,?_⟩
  · rw [← hx']
    rcases hc with ⟨y,_,hxy,_,he'⟩ | ⟨y,_,z,_,hxy,hxz,_,_,he'⟩
    · simp [he',hxy]
    · simp [he',hxy,hxz]
  · rcases hc with ⟨y,_,_,_,he'⟩ | ⟨y,_,z,_,_,_,hyz,_,he'⟩
    · simp [he']
    · simp [he',hyz]

theorem ideal_injective (s : Finset H) (x : H) (e f : Event H)
    (he : e ∈ idealHost s ∅ x) (hf : f ∈ idealHost s ∅ x)
    (h : insert e.1 e.2 = insert f.1 f.2) : e = f := by
  obtain ⟨he₁,he₂,_⟩ := ideal_member s x he
  obtain ⟨hf₁,hf₂,_⟩ := ideal_member s x hf
  rw [he₁,hf₁] at h
  apply Prod.ext (he₁.trans hf₁.symm)
  simpa [erase_insert he₂,erase_insert hf₂] using congrArg (fun T : Finset H => T.erase x) h

variable [NeZero m]

abbrev idealMessage (m : ℕ) (s : Finset H) : Message H m :=
  treeMessage (idealHost s)

theorem parent_comparison (s P : Finset H) (x : H) (u : Fin m)
    {b : ℝ} (hb : 0 ≤ b)
    (hg : ∀ e ∈ idealHost s ∅ x, 1-b ≤ gate (idealMessage m s) u e) :
    let M := idealMessage m s
    (1-b)*M P x u ≤ M ∅ x u ∧ M ∅ x u ≤ M P x u := by
  let M := idealMessage m s
  let F := fun e => gate M u e
  let S := idealHost s ∅ x
  let T := S.filter (fun e => ¬ insert e.1 e.2 ≠ P)
  have he : M P x u * (∏ e ∈ T, F e) = M ∅ x u := by
    unfold M idealMessage
    rw [tree_equation,ideal_erase,tree_equation _ ∅]
    exact prod_filter_mul_prod_filter_not S (fun e => insert e.1 e.2 ≠ P) F
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  have hh : 1-b ≤ (∏ e ∈ T, F e) ∧ (∏ e ∈ T, F e) ≤ 1 := by
    rcases T.eq_empty_or_nonempty with h | ⟨e,h⟩
    · simp [h,hb]
    obtain ⟨he',hp⟩ := mem_filter.mp h
    rw [prod_eq_single_of_mem e h]
    · exact ⟨hg e he',(gate_bounds M u e hm).2⟩
    intro f hf hne
    obtain ⟨hf',hq⟩ := mem_filter.mp hf
    exact (hne (ideal_injective s x f e hf' he'
      ((not_not.mp hq).trans (not_not.mp hp).symm))).elim
  change (1-b)*M P x u ≤ M ∅ x u ∧ M ∅ x u ≤ M P x u
  rw [← he,mul_comm (M P x u)]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 (hm P x u).1,
    mul_le_of_le_one_left (hm P x u).1 hh.2⟩

theorem small_gate (s : Finset H) (x : H) (u : Fin m) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1)
    (h : ∀ P y, y ∈ ordinarySet s → cumulative (idealMessage m s) P y u.val ≤ b)
    (e : Event H) (he : e ∈ idealHost s ∅ x) :
    1-b ≤ gate (idealMessage m s) u e := by
  obtain ⟨_,_,_,hs,hc⟩ := ideal_member s x he
  let M := idealMessage m s
  let P := insert e.1 e.2
  have hm := (tree_valid (m := m) s _ (ideal_rows s)).bounds
  apply sub_le_sub_left
  change (∏ y ∈ e.2, cumulative M P y u.val) ≤ b
  have hn : ∀ y ∈ e.2, 0 ≤ cumulative M P y u.val := by
    intro y _
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro v _
    split
    · exact (hm P y v).1
    · exact le_rfl
  refine (prod_le_prod₀ (g := fun _ => b) hn (fun y hy => h P y (hs hy))).trans ?_
  rw [prod_const]
  rcases hc with hc | hc <;> rw [hc] <;> nlinarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

theorem cumulative_mono (s P : Finset H) (x : H) :
    Monotone (cumulative (idealMessage m s) P x) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro v _
  by_cases h : v.val < i
  · simp [h,lt_of_lt_of_le h hij]
  simp only [ite_eq_right h]
  split
  · exact ((tree_valid (m := m) s _ (ideal_rows s)).bounds P x v).1
  · exact le_rfl

theorem parent_integral (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (n : ℕ) (hn : n ≤ m)
    (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x n ≤ b) :
    ∀ P x, x ∈ ordinarySet s →
      let M := idealMessage m s
      (1-2*b)*cumulative M P x n ≤ cumulative M ∅ x n ∧
      cumulative M ∅ x n ≤ cumulative M P x n ∧ cumulative M P x n ≤ 2*b := by
  induction n with
  | zero => simp [cumulative_zero,hb]
  | succ n ih =>
    let u : Fin m := ⟨n,hn⟩
    let M := idealMessage m s
    have hh : ∀ x ∈ ordinarySet s, cumulative M ∅ x n ≤ b := fun x hx =>
      (cumulative_mono s ∅ x (Nat.le_succ n)).trans (h x hx)
    have hprev := ih (by omega) hh
    intro P x hx
    obtain ⟨ha,hc,_⟩ := hprev P x hx
    have hg := small_gate s x u (by linarith : 0 ≤ 2*b) (by linarith)
      (fun Q y hy => (hprev Q y hy).2.2)
    obtain ⟨hs,hr⟩ := parent_comparison s P x u (by linarith : 0 ≤ 2*b) hg
    have hd : 0 ≤ (m : ℝ) := by positivity
    have ha' : (1-2*b)*cumulative M P x (n+1) ≤ cumulative M ∅ x (n+1) := by
      rw [cumulative_succ _ _ _ u,cumulative_succ _ _ _ u,mul_add,← mul_div_assoc]
      exact add_le_add ha (div_le_div_of_nonneg_right hs hd)
    refine ⟨ha',?_,?_⟩
    · rw [cumulative_succ _ _ _ u,cumulative_succ _ _ _ u]
      exact add_le_add hc (div_le_div_of_nonneg_right hr hd)
    · have h0 : 0 ≤ cumulative M P x (n+1) :=
        (cumulative_zero M P x).symm.le.trans (cumulative_mono s P x (Nat.zero_le _))
      nlinarith [ha'.trans (h x hx)]

theorem parent_error (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (n : ℕ) (hn : n ≤ m)
    (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x n ≤ b)
    (P : Finset H) (x : H) (hx : x ∈ ordinarySet s) :
    |cumulative (idealMessage m s) P x n - cumulative (idealMessage m s) ∅ x n| ≤ 4*b^2 := by
  obtain ⟨hl,hr,hu⟩ := parent_integral s hb ht n hn h P x hx
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  nlinarith

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

theorem log_gate_error {x y r : ℝ} (_hy : 0 ≤ y) (hs : y ≤ 1/2)
    (hx : x ≤ y) (hr : y-x ≤ r) : |log (1-y)+x| ≤ r+2*y^2 := by
  have hp : 0 < 1-y := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have hb : (1-y)⁻¹-1 ≤ y + 2*y^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - 2*y by linarith)]
  rw [abs_le]
  constructor <;> nlinarith

theorem log_gate_pair {x y X Y b : ℝ} (hb : 0 ≤ b) (hs : b ≤ 1/4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ b)
    (ha : x ≤ X) (hc : y ≤ Y) (hd : Y ≤ 2*b) (he : X ≤ 2*b)
    (hi : X-x ≤ 4*b^2) (hj : Y-y ≤ 4*b^2) :
    |log (1-X*Y)+x*y| ≤ 20*b^3 := by
  have hY := hy.trans hc
  have hX := hx.trans ha
  have hp := mul_nonneg hX hY
  have hu : X*Y ≤ 4*b^2 := by nlinarith [mul_le_mul he hd hY (by linarith)]
  have hr : X*Y-x*y ≤ 12*b^3 := by
    nlinarith [mul_le_mul hi hd hY (by positivity),mul_le_mul hj hx' hx (by positivity)]
  have hq : (X*Y)^2 ≤ 4*b^3 := by
    nlinarith [pow_le_pow_left₀ hp hu 2,mul_le_mul_of_nonneg_right hs (pow_nonneg hb 3)]
  exact (log_gate_error hp (by nlinarith) (mul_le_mul ha hc hy hX) hr).trans (by linarith)

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def eventHazard (M : Message H m) (i : ℕ) (e : Event H) :=
  ∏ y ∈ e.2, cumulative M ∅ y i

def gateCost (b : ℝ) (e : Event H) := if e.2.card = 1 then 12*b^2 else 20*b^3

theorem event_remainder (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (u : Fin m) (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x u.val ≤ b)
    (x : H) (e : Event H) (he : e ∈ idealHost s ∅ x) :
    |log (gate (idealMessage m s) u e) + eventHazard (idealMessage m s) u.val e| ≤ gateCost b e := by
  let M := idealMessage m s
  let P := insert e.1 e.2
  let c := fun y => cumulative M ∅ y u.val
  let C := fun y => cumulative M P y u.val
  have hc : ∀ y ∈ e.2, 0 ≤ c y ∧ c y ≤ b ∧ c y ≤ C y ∧ C y ≤ 2*b ∧ C y-c y ≤ 4*b^2 := by
    intro y hy
    have hs := (ideal_member s x he).2.2.2.1 hy
    have h0 : 0 ≤ c y := (cumulative_zero M ∅ y).symm.le.trans
      (cumulative_mono s ∅ y (Nat.zero_le _))
    have hh := parent_integral s hb ht _ u.isLt.le h P y hs
    exact ⟨h0,h y hs,hh.2.1,hh.2.2,(le_abs_self _).trans (parent_error s hb ht _ u.isLt.le h P y hs)⟩
  change |log (1-∏ y ∈ e.2, C y)+(∏ y ∈ e.2, c y)| ≤
    if e.2.card = 1 then 12*b^2 else 20*b^3
  classical
  obtain ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2.2
  rcases ha with ⟨y,_,_,_,hy⟩ | ⟨y,_,z,_,_,_,hyz,_,hy⟩
  · obtain ⟨h0,_,hl,hu,hr⟩ := hc y (by simp [hy])
    simp [hy]
    exact (log_gate_error (h0.trans hl) (by linarith) hl hr).trans (by nlinarith)
  · obtain ⟨h0,h1,h2,h3,h4⟩ := hc y (by simp [hy])
    obtain ⟨g0,_,g2,g3,g4⟩ := hc z (by simp [hy])
    simpa [hy,hyz] using log_gate_pair hb ht h0 g0 h1 h2 g2 g3 h3 h4 g4

theorem row_remainder (s : Finset H) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/4)
    (u : Fin m) (h : ∀ x ∈ ordinarySet s, cumulative (idealMessage m s) ∅ x u.val ≤ b)
    (x : H) :
    let M := idealMessage m s
    0 < M ∅ x u ∧ |log (M ∅ x u) + ∑ e ∈ idealHost s ∅ x, eventHazard M u.val e| ≤
      ∑ e ∈ idealHost s ∅ x, gateCost b e := by
  let M := idealMessage m s
  have hg : ∀ e ∈ idealHost s ∅ x, 0 < gate M u e := by
    intro e he
    have he' := small_gate s x u (by linarith : 0 ≤ 2*b) (by linarith)
      (fun P y hy => (parent_integral s hb ht _ u.isLt.le h P y hy).2.2) e he
    exact (show 0 < 1-2*b by linarith).trans_le he'
  dsimp only [idealMessage]
  rw [tree_equation]
  refine ⟨prod_pos hg,?_⟩
  rw [log_prod (fun e he => (hg e he).ne'),← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (event_remainder s hb ht u h x))

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def profile (d z : ℝ) (x : H → ℝ) (e : Event H) :=
  ∏ y ∈ e.2, (z+x y)/d

def constantProfile (d z μ : ℝ) (e : Event H) :=
  ((z+μ)/d)^e.2.card

def centeredGraph (d μ : ℝ) (x : H → ℝ) (e : Event H) :=
  if e.2.card = 1 then (∑ y ∈ e.2, x y - μ)/d else 0

def tripleEnvelope (d Z μ : ℝ) (x : H → ℝ) (e : Event H) :=
  if e.2.card = 1 then 0 else ((Z+1)/d^2) * ∑ y ∈ e.2, |x y - μ|

theorem profile_pair {d z Z μ x y : ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hy : |y| ≤ 1) (hμ : |μ| ≤ 1) :
    |(z+x)/d*((z+y)/d) - ((z+μ)/d)^2| ≤
      ((Z+1)/d^2) * (|x-μ|+|y-μ|) := by
  have he : (z+x)/d*((z+y)/d) - ((z+μ)/d)^2 =
      ((z+y)*(x-μ) + (z+μ)*(y-μ))/d^2 := by ring
  have hy' : |z+y| ≤ Z+1 := (abs_add_le _ _).trans (add_le_add
    (by rwa [abs_of_nonneg hz]) hy)
  have hm' : |z+μ| ≤ Z+1 := (abs_add_le _ _).trans (add_le_add
    (by rwa [abs_of_nonneg hz]) hμ)
  rw [he,abs_div,abs_of_nonneg (sq_nonneg d),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hm' (abs_nonneg _))

theorem profile_compare (s : Finset H) (v : H) (e : Event H) (he : e ∈ idealHost s ∅ v)
    {d z Z μ : ℝ} {x : H → ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hμ : |μ| ≤ 1) :
    |profile d z x e - constantProfile d z μ e - centeredGraph d μ x e| ≤
      tripleEnvelope d Z μ x e := by
  classical
  have hs := (ideal_member s v he).2.2.2.1
  obtain ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2.2
  rcases ha with ⟨y,_,_,_,hy⟩ | ⟨y,_,w,_,_,_,hyw,_,hy⟩
  · simp [hy,profile,constantProfile,centeredGraph,tripleEnvelope]
    ring
  · have hw := hx w (hs (by simp [hy]))
    simpa [hy,hyw,div_mul_div_comm,← sq,profile,constantProfile,centeredGraph,tripleEnvelope] using
      profile_pair (x := x y) (d := d) hz hZ hw hμ

def hostSum (s : Finset H) (f : Event H → ℝ) (v : H) :=
  ∑ e ∈ idealHost s ∅ v, f e

theorem profile_sum (s : Finset H) (v : H)
    {d z Z μ : ℝ} {x : H → ℝ} (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hμ : |μ| ≤ 1) :
    |hostSum s (profile d z x) v - hostSum s (constantProfile d z μ) v -
      hostSum s (centeredGraph d μ x) v| ≤ hostSum s (tripleEnvelope d Z μ x) v := by
  unfold hostSum
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e he => profile_compare s v e he hz hZ hx hμ))

theorem scalar_exp_compare {q z ρ μ G T R S F a : ℝ}
    (hq : 0 < q) (hlog : |log q + S| ≤ a)
    (hdeg : |F - ((z+μ) + ρ*(z+μ)^2)| ≤ a)
    (hlin : |S-F-G| ≤ T)
    (hmag : |G|+T+2*a ≤ R)
    (hμ : |μ| ≤ 1) (hs : |1+2*ρ*z+ρ*μ| ≤ 2) :
    |q / flux ρ z - exp (-μ*(1+2*ρ*z+ρ*μ))| ≤
      exp (2+R)*(|G|+T+2*a) := by
  let c := -μ*(1+2*ρ*z+ρ*μ)
  let w := log q + z + ρ*z^2 - c
  have hc : c ≤ 2 := by
    apply (le_abs_self _).trans
    unfold c
    rw [abs_mul,abs_neg]
    nlinarith [abs_nonneg μ,abs_nonneg (1+2*ρ*z+ρ*μ)]
  have hw : |w| ≤ |G|+T+2*a := by
    rw [abs_le] at hlog hdeg hlin ⊢
    unfold w c
    constructor <;> linarith [le_abs_self G,neg_le_abs G]
  have hR : 0 ≤ R := (abs_nonneg _).trans (hw.trans hmag)
  have he : q / flux ρ z - exp c = exp c * (exp w-1) := by
    rw [mul_sub,mul_one,← exp_add,flux]
    have : c+w = log q - (-z-ρ*z^2) := by unfold w; ring
    rw [this,exp_sub (log q),exp_log hq]
  rw [he,abs_mul,abs_of_pos (exp_pos _),exp_add]
  have hh := exp_minus_one hR ((le_abs_self _).trans (hw.trans hmag))
  rw [mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hc)
    (hh.trans (mul_le_mul_of_nonneg_left hw (exp_pos _).le)) (abs_nonneg _) (exp_pos _).le

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

structure HostBounds (s : Finset H) (O : Oscillation (ordinarySet s)) (d ρ Z : ℝ) where
  κ : ℝ
  a : ℝ
  R : ℝ
  ε : ℝ
  rate : 0 ≤ κ
  noise : 0 ≤ ε
  positive : 0 < d
  mix : 0 ≤ ρ
  slope : ρ*(2*Z+1) ≤ 1
  sparse : (Z+1)/d ≤ 1/4
  absorb : 2*a ≤ κ*ε
  cost : ∀ v ∈ ordinarySet s, hostSum s (gateCost ((Z+1)/d)) v ≤ a
  degree : ∀ v ∈ ordinarySet s, ∀ z μ : ℝ, 0 ≤ z → z ≤ Z → |μ| ≤ 1 →
    |hostSum s (constantProfile d z μ) v - ((z+μ) + ρ*(z+μ)^2)| ≤ a
  majorize : ∀ f g t : H → ℝ, (∀ v ∈ ordinarySet s,
      |f v| ≤ exp (2+R)*(|g v|+t v+2*a)) →
    O.energy f ≤ 3*exp (2+R)*(O.energy g + O.energy t + 2*a)
  centered : ∀ x : H → ℝ, |O.mean x| ≤ 1 → (∀ v ∈ ordinarySet s, |x v| ≤ 1) →
    let G := hostSum s (centeredGraph d (O.mean x) x)
    let T := hostSum s (tripleEnvelope d Z (O.mean x) x)
    O.energy G + O.energy T ≤ κ*O.energy x ∧
      ∀ v ∈ ordinarySet s, |G v|+T v+2*a ≤ R

namespace HostBounds
variable {s : Finset H} {O : Oscillation (ordinarySet s)} {d ρ Z : ℝ}
variable (B : HostBounds s O d ρ Z)

theorem profile_error {m : ℕ} [NeZero m] (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z)
    (hx : ∀ v ∈ ordinarySet s, |δrow (idealMessage m s) d ρ u.val v| ≤ 1)
    (v : H) (hv : v ∈ ordinarySet s) :
    let z := scalarGrid ρ (d/m) u.val
    let x := δrow (idealMessage m s) d ρ u.val
    let q := idealMessage m s ∅ v u
    0 < q ∧ |log q + hostSum s (profile d z x) v| ≤ B.a := by
  let z := scalarGrid ρ (d/m) u.val
  let x := δrow (idealMessage m s) d ρ u.val
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hb : 0 ≤ (Z+1)/d := div_nonneg (by linarith) hd.le
  have hc : ∀ y ∈ ordinarySet s, cumulative (idealMessage m s) ∅ y u.val ≤ (Z+1)/d := by
    intro y hy
    rw [le_div_iff₀ hd]
    have hh := (abs_le.mp (hx y hy)).2
    unfold δrow deviation at hh
    linarith
  obtain ⟨hp,he⟩ := row_remainder s hb B.sparse u hc v
  have hh : eventHazard (idealMessage m s) u.val = profile d z x := by
    funext e
    unfold eventHazard profile
    apply prod_congr rfl
    intro y _
    rw [eq_div_iff hd.ne']
    change _ = z + (d * cumulative (idealMessage m s) ∅ y u.val - z)
    ring
  rw [hh] at he
  exact ⟨hp,he.trans (B.cost v hv)⟩

theorem nonlinear {m : ℕ} [NeZero m] (u : Fin m)
    (hZ : scalarGrid ρ (d/m) u.val ≤ Z) :
    let x := δrow (idealMessage m s) d ρ u.val
    |O.mean x| ≤ 1 → (∀ v ∈ ordinarySet s, |x v| ≤ 1) →
      O.energy (discrepancy (idealMessage m s) d ρ (O.mean x) u) ≤
        (3*exp (2+B.R)*B.κ) * (O.energy x + B.ε) := by
  intro x hm hx
  let z := scalarGrid ρ (d/m) u.val
  let μ := O.mean x
  have hd := B.positive
  have hz : 0 ≤ z := scalar_increase (by positivity) _
  have hs : |1+2*ρ*z+ρ*μ| ≤ 2 := by
    have ht : ρ*(2*z+1) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
    obtain ⟨ha,hb⟩ := abs_le.mp (show |μ| ≤ 1 from hm)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg B.mix hz,
      mul_le_mul_of_nonneg_left ha B.mix,mul_le_mul_of_nonneg_left hb B.mix]
  let G := hostSum s (centeredGraph d μ x)
  let T := hostSum s (tripleEnvelope d Z μ x)
  obtain ⟨hG,hT⟩ := B.centered x hm hx
  refine (B.majorize _ G T ?_).trans ?_
  · intro v hv
    obtain ⟨hp,hlog⟩ := B.profile_error u hZ hx v hv
    exact scalar_exp_compare hp hlog (B.degree v hv z μ hz hZ hm)
      (profile_sum s v hz hZ hx hm) (hT v hv) hm hs
  · rw [mul_assoc _ B.κ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change O.energy G + O.energy T ≤ _ at hG
    linarith [B.absorb]

def toBudget {m : ℕ} [NeZero m] (mesh : d/m * exp 2 * 2 ≤ 1)
    (hZ : scalarGrid ρ (d/m) m ≤ Z)
    (small : (O.cost+1)*(B.ε * exp ((3*exp (2+B.R)*B.κ)*Z)) ≤ 1) :
    GridBudget O (idealMessage m s) d ρ where
  rateK := 3*exp (2+B.R)*B.κ
  ε := B.ε
  rate := mul_nonneg (by positivity) B.rate
  noise := B.noise
  positive := B.positive
  mix := B.mix
  mesh := mesh
  slope := (mul_le_mul_of_nonneg_left (by linarith) B.mix).trans B.slope
  small := by
    have hc : 0 ≤ O.cost + 1 := by linarith [O.cost_pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ (mul_nonneg (by positivity) B.rate)))
      B.noise) hc).trans small
  local_bound := fun u => B.nonlinear u
    ((scalar_mono (div_nonneg B.positive.le (by positivity)) u.isLt.le).trans hZ)

end HostBounds
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_static_host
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
      ∃ (ρ Z : ℝ) (O : Oscillation (ordinarySet t)) (B : HostBounds t O (d k) ρ Z),
        d k / M k * Real.exp 2 * 2 ≤ 1 ∧ scalarGrid ρ (d k / M k) (M k) ≤ Z ∧
        (O.cost+1)*(B.ε * Real.exp ((3*Real.exp (2+B.R)*B.κ)*Z)) ≤ 1)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_local_grid r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc,hsize] with k hk hm
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,Z,O,B,hmesh,hZ,hε⟩ := hk t ht
  have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
  have : NeZero (M k) := ⟨by
    intro he
    rw [he,Nat.cast_zero] at hm
    exact (not_lt.mpr hm) (by positivity)⟩
  exact ⟨hlegal,hq,hlog,ρ,O,⟨B.toBudget hmesh hZ hε⟩⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

def lpMean (A : Finset H) (x : H → ℝ) := (∑ v ∈ A, x v)/(A.card : ℝ)

def lpSize (A : Finset H) (p : ℝ) (x : H → ℝ) :=
  ((∑ v ∈ A, |x v|^p)/(A.card : ℝ))^p⁻¹

def lpCenter (A : Finset H) (x : H → ℝ) (v : H) := x v - lpMean A x

def lpEnergy (A : Finset H) (p : ℝ) (x : H → ℝ) :=
  |lpMean A x| + lpSize A p (lpCenter A x)

theorem lpSize_nonneg (A : Finset H) (p : ℝ) (x : H → ℝ) : 0 ≤ lpSize A p x := by
  unfold lpSize
  positivity

theorem lpSize_constant (ha : A.Nonempty) (hp : 1 ≤ p) (c : ℝ) :
    lpSize A p (fun _ => c) = |c| := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  unfold lpSize
  rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne',rpow_rpow_inv (abs_nonneg _) (by linarith)]

theorem lpSize_add (A : Finset H) (hp : 1 ≤ p) (x y : H → ℝ) :
    lpSize A p (fun v => x v + y v) ≤ lpSize A p x + lpSize A p y := by
  unfold lpSize
  rw [div_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),
    div_rpow (by positivity) (by positivity),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [one_div] using Lp_add_le A x y hp

theorem lpSize_scale (A : Finset H) (hp : 1 ≤ p) (x : H → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    lpSize A p (fun v => t*x v) = t*lpSize A p x := by
  unfold lpSize
  simp only [abs_mul,abs_of_nonneg ht,mul_rpow ht (abs_nonneg _)]
  rw [← mul_sum,mul_div_assoc,mul_rpow (by positivity) (by positivity),rpow_rpow_inv ht (by linarith)]

theorem lpSize_mono (hp : 1 ≤ p) {x y : H → ℝ} (hle : ∀ v ∈ A, |x v| ≤ |y v|) :
    lpSize A p x ≤ lpSize A p y := by
  have hp' : 0 < p := by linarith
  unfold lpSize
  apply rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun v hv => rpow_le_rpow (abs_nonneg _) (hle v hv) hp'.le)

theorem lpMean_le (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    |lpMean A x| ≤ lpSize A p x := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : 0 < p := by linarith
  unfold lpMean lpSize
  rw [abs_div,abs_of_pos h]
  apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) h.le).trans
  rw [← rpow_le_rpow_iff (by positivity) (by positivity) hp', rpow_inv_rpow (by positivity) hp'.ne',
    div_rpow (by positivity) h.le,div_le_iff₀ (by positivity)]
  have he := rpow_sum_le_const_mul_sum_rpow A x hp
  rw [rpow_sub h,rpow_one] at he
  exact he.trans_eq (by ring)

theorem lpEnergy_bounds (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize A p x ≤ lpEnergy A p x ∧ lpEnergy A p x ≤ 3*lpSize A p x := by
  unfold lpEnergy
  have he := lpSize_add A hp (fun _ => lpMean A x) (lpCenter A x)
  rw [lpSize_constant ha hp] at he
  have hid : (fun v => lpMean A x + lpCenter A x v) = x := by
    funext v
    simp [lpCenter]
  rw [hid] at he
  have hh := lpSize_add A hp x (fun _ => -lpMean A x)
  rw [lpSize_constant ha hp,abs_neg] at hh
  change lpSize A p (lpCenter A x) ≤ _ at hh
  exact ⟨he,by linarith [lpMean_le ha hp x]⟩

theorem lpControl (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) (v : H) (hv : v ∈ A) :
    |x v| ≤ (A.card : ℝ)^p⁻¹ * lpEnergy A p x := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : 0 < p := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (lpEnergy_bounds ha hp x).1 (by positivity))
  unfold lpSize
  rw [← mul_rpow h.le (by positivity),mul_div_cancel₀ _ h.ne']
  have he := rpow_le_rpow (by positivity : 0 ≤ |x v|^p)
    (single_le_sum (f := fun w => |x w|^p) (fun _ _ => by positivity) hv)
    (by positivity : 0 ≤ p⁻¹)
  rwa [rpow_rpow_inv (abs_nonneg _) hp'.ne'] at he

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

theorem lpEnergy_shift (ha : A.Nonempty) (p : ℝ) (x : H → ℝ) (a : ℝ) :
    lpEnergy A p (fun v => x v+a) = lpEnergy A p x - |lpMean A x| + |lpMean A x + a| := by
  have h : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
  have he : lpMean A (fun v => x v+a) = lpMean A x+a := by
    simp [lpMean,sum_add_distrib,add_div,h.ne']
  have hc : lpCenter A (fun v => x v+a) = lpCenter A x := by
    funext v
    simp [lpCenter,he]
  unfold lpEnergy
  rw [he,hc]
  ring

theorem lpEnergy_perturb (A : Finset H) (hp : 1 ≤ p) (x y : H → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    lpEnergy A p (fun v => x v+t*y v) ≤ lpEnergy A p x+t*lpEnergy A p y := by
  have he : lpMean A (fun v => x v+t*y v) = lpMean A x + t*lpMean A y := by
    simp [lpMean,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  have hc : lpCenter A (fun v => x v+t*y v) =
      fun v => lpCenter A x v + t*lpCenter A y v := by
    funext v
    unfold lpCenter
    rw [he]
    ring
  unfold lpEnergy
  rw [he,hc]
  have hh := lpSize_add A hp (lpCenter A x) (fun v => t*lpCenter A y v)
  rw [lpSize_scale A hp _ _ ht] at hh
  have hh' := abs_add_le (lpMean A x) (t*lpMean A y)
  rw [abs_mul,abs_of_nonneg ht] at hh'
  linarith

def lpOscillation (ha : A.Nonempty) (hp : 1 ≤ p) : Oscillation A where
  mean := lpMean A
  energy := lpEnergy A p
  cost := (A.card : ℝ)^p⁻¹
  cost_pos := by positivity
  zero := by
    have he : lpCenter A (fun _ => 0) = fun _ => 0 := by funext v; simp [lpCenter,lpMean]
    rw [lpEnergy,he,lpSize_constant ha hp]
    simp [lpMean]
  nonneg := fun x => (lpSize_nonneg A p x).trans (lpEnergy_bounds ha hp x).1
  mean_le := fun x => le_add_of_nonneg_right (lpSize_nonneg A p _)
  control := lpControl ha hp
  shift := lpEnergy_shift ha p
  perturb := lpEnergy_perturb A hp

theorem lpMajorize (ha : A.Nonempty) (hp : 1 ≤ p)
    (L a : ℝ) (hl : 0 ≤ L) (ha' : 0 ≤ a)
    (f g t : H → ℝ) (h : ∀ v ∈ A, |f v| ≤ L*(|g v|+t v+a)) :
    lpEnergy A p f ≤ 3*L*(lpEnergy A p g + lpEnergy A p t + a) := by
  let y := fun v => |g v|
  have h₁ := lpSize_mono (x := f) (y := fun v => L*(y v+t v+a)) hp
    (fun v hv => (h v hv).trans (le_abs_self _))
  rw [lpSize_scale A hp _ _ hl] at h₁
  have h₂ := lpSize_add A hp (fun v => y v+t v) (fun _ => a)
  rw [lpSize_constant ha hp,abs_of_nonneg ha'] at h₂
  have h₃ := lpSize_add A hp y t
  have hy : lpSize A p y = lpSize A p g := by simp [lpSize,y]
  rw [hy] at h₃
  have he : lpSize A p (fun v => y v+t v+a) ≤ lpEnergy A p g + lpEnergy A p t + a := by
    linarith [(lpEnergy_bounds ha hp g).1,(lpEnergy_bounds ha hp t).1]
  linarith [(lpEnergy_bounds ha hp f).2,mul_le_mul_of_nonneg_left he hl]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} {A : Finset H} {p : ℝ}

theorem power_weighted (hp : 1 ≤ p) (w x : H → ℝ) (hw : ∀ v ∈ A, 0 ≤ w v)
    (hx : ∀ v ∈ A, 0 ≤ x v) (D : ℝ) (hD : ∑ v ∈ A, w v ≤ D) :
    (∑ v ∈ A, w v*x v)^p ≤ D^(p-1) * ∑ v ∈ A, w v * (x v)^p := by
  let W := ∑ v ∈ A, w v
  have hn : 0 ≤ W := sum_nonneg hw
  have hp' : 0 < p := by linarith
  have hs : 0 ≤ ∑ v ∈ A, w v*x v^p :=
    sum_nonneg (fun v hv => mul_nonneg (hw v hv) (rpow_nonneg (hx v hv) _))
  rcases hn.eq_or_lt with he | h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp he.symm
    have hh : ∑ v ∈ A, w v*x v = 0 := sum_eq_zero (fun v hv => by rw [hz v hv,zero_mul])
    rw [hh,zero_rpow hp'.ne']
    exact mul_nonneg (rpow_nonneg (hn.trans hD) _) hs
  have hw' : ∑ v ∈ A, (w v / W) = 1 := by rw [← sum_div]; exact div_self h.ne'
  have he := rpow_arith_mean_le_arith_mean_rpow A (fun v => w v / W) x
    (fun v hv => div_nonneg (hw v hv) hn) hw' hx hp
  have hn' := sum_nonneg (s := A) (f := fun v => w v*x v) (fun v hv => mul_nonneg (hw v hv) (hx v hv))
  simp only [div_mul_eq_mul_div,← sum_div] at he
  rw [div_rpow hn' hn,div_le_iff₀ (by positivity)] at he
  refine he.trans ?_
  have hi : (∑ v ∈ A, w v*x v^p)/W*W^p = W^(p-1)*(∑ v ∈ A, w v*x v^p) := by
    rw [rpow_sub h,rpow_one];ring
  rw [hi]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hn hD (by linarith)) hs

def applyMatrix (A : Finset H) (w : H → H → ℝ) (x : H → ℝ) (v : H) :=
  ∑ y ∈ A, w v y * |x y|

theorem lp_schur (hp : 1 ≤ p) (w : H → H → ℝ)
    (hw : ∀ v ∈ A, ∀ y ∈ A, 0 ≤ w v y)
    (hs : ∀ v ∈ A, ∀ y ∈ A, w v y = w y v)
    {D : ℝ} (hd : 0 < D) (hD : ∀ v ∈ A, ∑ y ∈ A, w v y ≤ D) (x : H → ℝ) :
    lpSize A p (applyMatrix A w x) ≤ D * lpSize A p x := by
  have hp' : 0 < p := by linarith
  have hb : (∑ v ∈ A, |applyMatrix A w x v|^p) ≤ D^p * ∑ v ∈ A, |x v|^p := by
    have he : ∀ v ∈ A, |applyMatrix A w x v|^p ≤ D^(p-1) * ∑ y ∈ A, w v y * |x y| ^ p := by
      intro v hv
      have hnn : 0 ≤ applyMatrix A w x v := sum_nonneg
        (fun y hy => mul_nonneg (hw v hv y hy) (abs_nonneg _))
      rw [abs_of_nonneg hnn]
      exact power_weighted hp (w v) (fun y => |x y|) (hw v hv) (fun _ _ => abs_nonneg _) D (hD v hv)
    refine (sum_le_sum he).trans ?_
    rw [← mul_sum,sum_comm]
    have hc : ∀ y ∈ A, (∑ v ∈ A, w v y * |x y|^p) ≤ D*|x y|^p := by
      intro y hy
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_congr rfl (fun v hv => hs v hv y hy)).le.trans (hD y hy)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity : 0 ≤ D^(p-1))).trans_eq ?_
    rw [← mul_sum,rpow_sub hd,rpow_one]
    field_simp
  unfold lpSize
  refine (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hb (by positivity))
    (by positivity : 0 ≤ p⁻¹)).trans_eq ?_
  rw [mul_div_assoc,mul_rpow (by positivity) (by positivity),rpow_rpow_inv hd.le hp'.ne']

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def tripleAt (s : Finset H) (x y : H) :=
  (idealHost s ∅ x).filter (fun e => e.2.card ≠ 1 ∧ y ∈ e.2)

open scoped Classical in
def thirdLabels (s : Finset H) (x y : H) :=
  (ordinarySet s).filter (fun z => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Triple x y z)

theorem third_comm (s : Finset H) (x y : H) : thirdLabels s x y = thirdLabels s y x := by
  classical
  ext z
  rw [thirdLabels,thirdLabels,mem_filter,mem_filter]
  simp only [Triple,add_comm x y,ne_comm (a := x) (b := y)]
  tauto

theorem triple_image {s : Finset H} {x y : H}
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    tripleAt s x y = (thirdLabels s x y).image (fun z => (x,({y,z} : Finset H))) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp he
    obtain ⟨h1,_,_,hs,_⟩ := ideal_member s x ha
    obtain hq := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2.2
    rw [h1] at hq
    rcases hq with ⟨v,_,_,_,hv⟩ | ⟨v,_,z,_,hxv,hxz,hvz,ht,he⟩
    · simp [hv] at hb
    rw [he] at hc
    rcases mem_insert.mp hc with rfl | h
    · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hs (by simp [he]),hxv,hxz,hvz,ht⟩,
        Prod.ext h1.symm he.symm⟩
    obtain rfl := mem_singleton.mp h
    have ht' : Triple x y v := by
      unfold Triple at *
      rw [add_comm y v]
      tauto
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨hs (by simp [he]),hxz,hxv,hvz.symm,ht'⟩,?_⟩
    exact Prod.ext h1.symm ((insert_comm y v ∅).trans he.symm)
  · intro he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨hz',hxy,hxz,hyz,ht⟩ := mem_filter.mp hz
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz'
    have hc : Candidate s x {y,z} := Or.inr ⟨y,hy₁,z,hz₁,hxy,hxz,hyz,ht,rfl⟩
    refine mem_filter.mpr ⟨?_,by simp [hyz],by simp⟩
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hx).2,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp,hc⟩,by simp⟩
    · intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> assumption
    intro w he
    have hc' := congrArg Finset.card he
    simp [hyz] at hc'

theorem triple_card {s : Finset H} {x y : H}
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    (tripleAt s x y).card = (thirdLabels s x y).card := by
  classical
  rw [triple_image hx hy]
  apply card_image_of_injOn
  intro u hu v hv h
  have he : ({y,u} : Finset H) = {y,v} := congrArg Prod.snd h
  have hyu := (mem_filter.mp hu).2.2.2.1
  have hyv := (mem_filter.mp hv).2.2.2.1
  have hm := congrArg (fun T : Finset H => T.erase y) he
  simpa [hyu,hyv] using hm

def incidence (s : Finset H) (x y : H) : ℝ := (tripleAt s x y).card

theorem incidence_comm {s : Finset H} (x : H) (hx : x ∈ ordinarySet s)
    (y : H) (hy : y ∈ ordinarySet s) : incidence s x y = incidence s y x := by
  rw [incidence,incidence,triple_card hx hy,triple_card hy hx,third_comm]

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def tripleDegree (s : Finset H) (v : H) : ℝ :=
  ((idealHost s ∅ v).filter (fun e => e.2.card ≠ 1)).card

def graphDegree (s : Finset H) (v : H) : ℝ :=
  ((idealHost s ∅ v).filter (fun e => e.2.card = 1)).card

theorem incidence_identity (s : Finset H) (v : H) (x : H → ℝ) :
    (∑ y ∈ ordinarySet s, incidence s v y * x y) =
      ∑ e ∈ idealHost s ∅ v, if e.2.card = 1 then 0 else ∑ y ∈ e.2, x y := by
  have he : ∀ y : H, incidence s v y * x y =
      ∑ e ∈ idealHost s ∅ v, if e.2.card ≠ 1 ∧ y ∈ e.2 then x y else 0 := by
    intro y
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he'
  have hs := (ideal_member s v he').2.2.2.1
  by_cases h : e.2.card = 1
  · simp [h]
  have hf : (ordinarySet s).filter (fun y => y ∈ e.2) = e.2 := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun hy => hs hy))
  simp only [h,ne_eq,not_false_eq_true,true_and,ite_false,← sum_filter,hf]

theorem incidence_sum (s : Finset H) (v : H) :
    ∑ y ∈ ordinarySet s, incidence s v y = 2 * tripleDegree s v := by
  have hi := incidence_identity s v (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hi
  rw [hi,mul_comm]
  have he : tripleDegree s v * 2 =
      ∑ e ∈ idealHost s ∅ v, if e.2.card ≠ 1 then (2 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [he]
  apply sum_congr rfl
  intro e he'
  rcases (ideal_member s v he').2.2.2.2 with h | h <;> simp [h]

theorem triple_identity (s : Finset H) (d Z μ : ℝ) (x : H → ℝ) :
    hostSum s (tripleEnvelope d Z μ x) = fun v =>
      ((Z+1)/d^2) * applyMatrix (ordinarySet s) (incidence s) (fun y => x y-μ) v := by
  funext v
  unfold hostSum applyMatrix
  rw [incidence_identity,mul_sum]
  apply sum_congr rfl
  intro e _
  simp [tripleEnvelope,mul_ite]

theorem triple_operator {s : Finset H} {d Z p D : ℝ} (ha : (ordinarySet s).Nonempty)
    (hp : 1 ≤ p) (hz : 0 ≤ Z) (hd : 0 < D)
    (hD : ∀ v ∈ ordinarySet s, 2*tripleDegree s v ≤ D) (x : H → ℝ) :
    lpEnergy (ordinarySet s) p (hostSum s (tripleEnvelope d Z (lpMean (ordinarySet s) x) x)) ≤
      (3*((Z+1)/d^2)*D) * lpEnergy (ordinarySet s) p x := by
  let A := ordinarySet s
  have hs := lp_schur (A := A) hp (incidence s)
    (fun _ _ _ _ => Nat.cast_nonneg _) incidence_comm hd
    (fun v hv => (incidence_sum s v).le.trans (hD v hv)) (lpCenter A x)
  apply (lpEnergy_bounds ha hp _).2.trans
  rw [triple_identity,lpSize_scale _ hp _ _ (by positivity)]
  have he : lpSize A p (lpCenter A x) ≤ lpEnergy A p x := le_add_of_nonneg_left (abs_nonneg _)
  have hh := hs.trans (mul_le_mul_of_nonneg_left he hd.le)
  rw [mul_assoc _ D,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem host_count (s : Finset H) (v : H) (f : Event H → ℝ) (a b : ℝ)
    (h1 : ∀ e ∈ idealHost s ∅ v, e.2.card = 1 → f e = a)
    (h2 : ∀ e ∈ idealHost s ∅ v, e.2.card = 2 → f e = b) :
    hostSum s f v = graphDegree s v * a + tripleDegree s v * b := by
  unfold hostSum
  rw [← sum_filter_add_sum_filter_not _ (fun e => e.2.card = 1)]
  congr 1
  · rw [sum_congr rfl (g := fun _ => a)
        (fun e he => h1 e (mem_filter.mp he).1 (mem_filter.mp he).2),sum_const,nsmul_eq_mul]
    rfl
  · rw [sum_congr rfl (g := fun _ => b)
        (fun e he => h2 e (mem_filter.mp he).1
          ((ideal_member s v (mem_filter.mp he).1).2.2.2.2.resolve_left (mem_filter.mp he).2)),
      sum_const,nsmul_eq_mul]
    rfl

theorem row_cost (s : Finset H) (v : H) (b : ℝ) :
    hostSum s (gateCost b) v = graphDegree s v * (12*b^2) + tripleDegree s v * (20*b^3) := by
  apply host_count <;> intro e _ he <;> simp [gateCost,he]

theorem row_constant (s : Finset H) (v : H) (d z μ : ℝ) :
    hostSum s (constantProfile d z μ) v =
      graphDegree s v/d * (z+μ) + tripleDegree s v/d^2 * (z+μ)^2 := by
  rw [host_count s v _ ((z+μ)/d) (((z+μ)/d)^2)]
  · ring
  · intro e _ he; simp [constantProfile,he]
  · intro e _ he; simp [constantProfile,he]

theorem triple_pointwise {s : Finset H} {x : H → ℝ} {μ Z d : ℝ} (hz : 0 ≤ Z)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hm : |μ| ≤ 1) (v : H) :
    hostSum s (tripleEnvelope d Z μ x) v ≤ 4*((Z+1)/d^2)*tripleDegree s v := by
  rw [triple_identity]
  have h : applyMatrix (ordinarySet s) (incidence s) (fun y => x y-μ) v ≤ 4*tripleDegree s v := by
    unfold applyMatrix
    have he : ∀ y ∈ ordinarySet s, incidence s v y * |x y-μ| ≤ incidence s v y*2 :=
      fun y hy => mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [hx y hy])) (Nat.cast_nonneg _)
    apply (sum_le_sum he).trans_eq
    rw [← sum_mul,incidence_sum]
    ring
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Z+1)/d^2)).trans_eq (by ring)

theorem graph_pointwise {s : Finset H} {x : H → ℝ} {μ d : ℝ} (hd : 0 < d)
    (hx : ∀ y ∈ ordinarySet s, |x y| ≤ 1) (hm : |μ| ≤ 1) (v : H) :
    |hostSum s (centeredGraph d μ x) v| ≤ graphDegree s v * (2/d) := by
  let f := fun e : Event H => if e.2.card = 1 then 2/d else 0
  have he : hostSum s f v = graphDegree s v * (2/d) := by
    rw [host_count s v f (2/d) 0]
    · ring
    · intro e _ he; simp [f,he]
    · intro e _ he; simp [f,he]
  rw [← he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he'
  by_cases h : e.2.card = 1
  · simp [centeredGraph,f,h,abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    rw [show (∑ y ∈ e.2, x y) - μ = ∑ y ∈ e.2, (x y-μ) by simp [sum_sub_distrib,h]]
    refine (abs_sum_le_sum_abs (fun y => x y-μ) e.2).trans ?_
    have ht : ∀ y ∈ e.2, |x y-μ| ≤ 2 := fun y hy =>
      (abs_sub _ _).trans (by linarith [hx y ((ideal_member s v he').2.2.2.1 hy)])
    simpa [h] using sum_le_sum ht
  · simp [h,f,centeredGraph]

theorem degree_error {s : Finset H} {d Z η ρ z μ : ℝ} {v : H}
    (hg : |graphDegree s v/d - 1| ≤ η) (ht : |tripleDegree s v/d^2 - ρ| ≤ η)
    (hz : 0 ≤ z) (hZ : z ≤ Z) (hm : |μ| ≤ 1) :
    |hostSum s (constantProfile d z μ) v - ((z+μ)+ρ*(z+μ)^2)| ≤
      η*(Z+1) + η*(Z+1)^2 := by
  have hu := (abs_add_le z μ).trans (add_le_add (by rwa [abs_of_nonneg hz] : |z| ≤ Z) hm)
  have he := (abs_nonneg _).trans hg
  rw [row_constant]
  have hh : graphDegree s v / d * (z+μ) + tripleDegree s v / d^2 * (z+μ)^2 -
      ((z+μ)+ρ*(z+μ)^2) = (graphDegree s v/d-1)*(z+μ)+(tripleDegree s v/d^2-ρ)*(z+μ)^2 := by ring
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_pow]
  exact add_le_add (mul_le_mul hg hu (abs_nonneg _) he)
    (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hu 2) (sq_nonneg _) he)

end
end Response.SumFree

namespace Response.SumFree
open Finset Real
noncomputable section
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

structure SpectralHost (s : Finset H) (d ρ Z : ℝ) where
  nonempty : (ordinarySet s).Nonempty
  p : ℝ
  power : 1 ≤ p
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
  graph : ∀ x : H → ℝ, let A := ordinarySet s
    lpSize A p (hostSum s (centeredGraph d (lpMean A x) x)) ≤ γ * lpSize A p (lpCenter A x)

namespace SpectralHost
variable {s : Finset H} {d ρ Z : ℝ} (B : SpectralHost s d ρ Z)

def κ := 3*B.γ+3*((Z+1)/d^2)*B.D
def radius := B.E*(2/d) + 4*((Z+1)/d^2)*(B.D/2) + 2*B.a

def bounds : HostBounds s (lpOscillation B.nonempty B.power) d ρ Z where
  κ := B.κ
  a := B.a
  R := B.radius
  ε := B.ε
  rate := by
    have := B.horizon
    have := B.rate
    have := B.cap
    unfold κ
    positivity
  noise := B.noise
  positive := B.positive
  mix := B.mix
  slope := B.slope
  sparse := B.sparse
  absorb := B.absorb
  cost := by
    intro v hv
    obtain ⟨hg,ht,_⟩ := B.degrees v hv
    have := B.horizon
    have := B.positive
    rw [row_cost]
    exact (add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith : tripleDegree s v ≤ B.D/2)
        (by positivity))).trans B.taylor
  degree := by
    intro v hv z μ hz hZ hμ
    obtain ⟨_,_,hg,ht⟩ := B.degrees v hv
    exact (degree_error hg ht hz hZ hμ).trans B.bias
  majorize := lpMajorize B.nonempty B.power _ _ (exp_pos _).le (by linarith [B.error])
  centered := by
    intro x hm hx G T
    let A := ordinarySet s
    have hD : ∀ v ∈ A, 2*tripleDegree s v ≤ B.D := fun v hv => (B.degrees v hv).2.1
    have hg : lpEnergy A B.p G ≤ 3*B.γ * lpEnergy A B.p x := by
      apply (lpEnergy_bounds B.nonempty B.power G).2.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (B.graph x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (abs_nonneg _)) B.rate)
    constructor
    · unfold κ
      rw [add_mul]
      exact add_le_add hg (triple_operator B.nonempty B.power B.horizon B.cap hD x)
    intro v hv
    have hd := B.positive
    have hz := B.horizon
    have hV : tripleDegree s v ≤ B.D/2 := by linarith [hD v hv]
    exact add_le_add_left (add_le_add
      ((graph_pointwise hd hx hm v).trans (mul_le_mul_of_nonneg_right
        (B.degrees v hv).1 (by positivity)))
      ((triple_pointwise hz hx hm v).trans (mul_le_mul_of_nonneg_left hV (by positivity)))) _

end SpectralHost
end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section

theorem bennett_of_spectral_host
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
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  refine bennett_of_static_host r p d g depth M hr hsmall hscale hsize hbad ?_ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hlog,ρ,Z,B,hmesh,hZ,hε⟩ := hk t ht
  exact ⟨hlegal,hq,hlog,ρ,Z,_,B.bounds,hmesh,hZ,hε⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset
noncomputable section
namespace ClockRead

variable {L V : Type} [Fintype V] [Nonempty V] [DecidableEq L]

def visits (y : L) : ClockRead L V (Option Bool) → ℝ
  | .done _ => 0
  | .ask x next => (if x = y then 1 else 0) +
      (∑ v, (next v).visits y) / Fintype.card V

def pairs : ClockRead L V (Option Bool) → ℝ
  | .done _ => 0
  | .ask x next => (∑ v, ((next v).pairs + (next v).visits x)) / Fintype.card V

def charge (p : ClockRead L V (Option Bool)) := p.draw aborted + p.pairs

theorem visits_nonneg (p : ClockRead L V (Option Bool)) (y : L) : 0 ≤ p.visits y := by
  induction p with
  | done a => exact le_rfl
  | ask x next ih =>
    rw [visits]
    exact add_nonneg (by split <;> norm_num)
      (div_nonneg (sum_nonneg (fun v _ => ih v)) (by positivity))

theorem pairs_nonneg (p : ClockRead L V (Option Bool)) : 0 ≤ p.pairs := by
  induction p with
  | done a => exact le_rfl
  | ask x next ih =>
    rw [pairs]
    exact div_nonneg (sum_nonneg (fun v _ => add_nonneg (ih v)
      ((next v).visits_nonneg x))) (by positivity)

theorem charge_nonneg (p : ClockRead L V (Option Bool)) : 0 ≤ p.charge :=
  add_nonneg (p.draw_nonneg _ (fun a => by cases a <;> norm_num [aborted])) p.pairs_nonneg

omit [Nonempty V] in
theorem charge_ask (x : L) (next : V → ClockRead L V (Option Bool)) :
    (ask x next).charge = (∑ v, ((next v).charge + (next v).visits x)) / Fintype.card V := by
  simp only [charge,draw,pairs,sum_add_distrib,add_div,add_assoc]

omit [Nonempty V] in
theorem visit_advance (x : L) (next : V → ClockRead L V (Option Bool))
    (used : Finset L) :
    ∑ y ∈ used, (ask x next).visits y =
      (if x ∈ used then 1 else 0) + (∑ v, ∑ y ∈ used, (next v).visits y) / Fintype.card V := by
  simp only [visits,sum_add_distrib,← sum_div]
  rw [sum_comm]
  simp

theorem prune_charge (p : ClockRead L V (Option Bool)) (used : Finset L) :
    (p.prune used).draw aborted ≤ p.charge + ∑ y ∈ used, p.visits y := by
  induction p generalizing used with
  | done a => simp [prune,draw,charge,pairs,visits]
  | ask x next ih =>
    rw [prune,visit_advance]
    split
    next hx =>
      have h : 0 ≤ (∑ v, ∑ y ∈ used, (next v).visits y) / (Fintype.card V : ℝ) :=
        div_nonneg (sum_nonneg (fun v _ => sum_nonneg
          (fun y _ => visits_nonneg _ y))) (by positivity)
      rw [draw,aborted]
      linarith [(ask x next).charge_nonneg]
    next hx =>
      rw [draw,charge_ask,zero_add,← add_div,← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro v _
      simpa [sum_insert hx,add_assoc] using ih v (insert x used)

def proceed (q : ClockRead L V (Option Bool)) (b : Bool) : ClockRead L V (Option Bool) :=
  if b then .done (some false) else q

omit [Nonempty V] in
theorem visits_continue (p q : ClockRead L V (Option Bool)) (y : L) :
    (p.continueWith (proceed q)).visits y = p.visits y + p.draw failed * q.visits y := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,proceed,visits,draw,failed]
  | ask x next ih =>
    simp only [continueWith,visits,ih,draw,sum_add_distrib,← sum_mul]
    ring

variable [Fintype L]

theorem charge_continue (p q : ClockRead L V (Option Bool)) :
    (p.continueWith (proceed q)).charge ≤ p.charge + p.draw failed * q.charge +
      ∑ y, p.visits y * q.visits y := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,proceed,visits,draw,failed,charge,pairs,aborted]
  | ask x next ih =>
    have hc : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have he : (∑ y, (ask x next).visits y * q.visits y) =
        q.visits x + (∑ v, ∑ y, (next v).visits y*q.visits y) / Fintype.card V := by
      simp only [visits,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,div_mul_eq_mul_div,
        ← sum_div]
      rw [sum_comm]
      simp [sum_mul]
    have hh : (ask x next).draw failed ≤ 1 := by
      have ha : ∀ p : ClockRead L V (Option Bool), p.draw failed ≤ 1 := by
        intro p
        induction p with
        | done a => rcases a with _|(_|_) <;> norm_num [draw,failed]
        | ask z n hi =>
          rw [draw,div_le_iff₀ hc]
          simpa using sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (fun v _ => hi v)
      exact ha _
    have hq := mul_le_of_le_one_left (q.visits_nonneg x) hh
    rw [draw] at hq
    rw [continueWith,charge_ask,he,charge_ask,draw]
    refine (div_le_div_of_nonneg_right (sum_le_sum
      (fun v _ => add_le_add (ih v) (visits_continue (next v) q x).le)) hc.le).trans ?_
    simp only [sum_add_distrib,← sum_mul,add_div,div_mul_eq_mul_div] at hq ⊢
    linarith

end ClockRead
end
end Response.SumFree
