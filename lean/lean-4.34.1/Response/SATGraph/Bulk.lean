module

public import Response.SATGraph.MacroMean
public import Response.SATGraph.IidTail
@[expose] public section

/-!
# The stock event for random stars

Within a macro the inventory may be correlated, and the two inventories
may use one shared background. Only the marginal samples of whole macros
and of the request letters must be iid. The event below controls *all*
types at once.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {X W A : Type} [Fintype X] [Fintype W] [Fintype A] {n : ℕ} {r B : ℝ}

def keep (P : W → Prop) : Query W :=
  ⟨fun w => if P w then 1 else 0,by intro w; split <;> simp,by intro w; split <;> simp⟩

def bad (q : Probe.Law W) (P : W → Prop) := 1 - prob q (keep P)

theorem bad_avg (q : Probe.Law W) (P : W → Prop) :
    bad q P = avg q (fun w => if P w then 0 else 1) := by
  have h : (fun w => if P w then (0:ℝ) else 1) = fun w => 1 - (keep P).bit w := by
    funext w
    by_cases e : P w <;> simp [keep,e]
  rw [h,Observation.avg_sub,avg_const]
  rfl

theorem bad_inter (q : Probe.Law W) (P Q : W → Prop) :
    bad q (fun w => P w ∧ Q w) ≤ bad q P + bad q Q := by
  rw [bad_avg,bad_avg,bad_avg,← Probe.add]
  apply Probe.mono
  intro w
  by_cases p : P w <;> by_cases h : Q w <;> simp [p,h]

theorem bad_all (q : Probe.Law W) (P : A → W → Prop) :
    bad q (fun w => ∀ a, P a w) ≤ ∑ a, bad q (P a) := by
  simp only [bad_avg]
  rw [← Probe.avg_sum]
  apply Probe.mono
  intro w
  have hn (j : A) (_ : j ∈ univ) : (0:ℝ) ≤ if P j w then 0 else 1 :=
    by split <;> simp
  split
  · exact sum_nonneg hn
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact le_trans (by simp [hi]) (single_le_sum hn (mem_univ i))

def volume (u : X → ℝ) (v : Fin n → X) := ∑ i, u (v i)

theorem volume_mean (p : Probe.Law X) (u : X → ℝ) (n : ℕ) :
    avg (iid p (Fin n)) (volume u) = n * avg p u := by
  induction n with
  | zero => unfold volume; simp [avg_const]
  | succ n ih =>
    rw [iid_cons]
    unfold volume at *
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Probe.add,avg_const,ih]
    push_cast
    ring

omit [Fintype X] in
theorem volume_lip (u : X → ℝ) (ho : ∀ x y, |u x - u y| ≤ B)
    (i : Fin n) (x y : Fin n → X) (e : ∀ j, j ≠ i → x j = y j) :
    |volume u x - volume u y| ≤ B := by
  unfold volume
  rw [← sum_sub_distrib,sum_eq_single i]
  · exact ho _ _
  · intro j _ hj
    rw [e j hj,sub_self]
  · simp

def risk (n : ℕ) (B r : ℝ) := exp (-(2*r^2) / ((n:ℝ)*B^2))

theorem volume_bad (p : Probe.Law X) (u : X → ℝ) (ho : ∀ x y, |u x - u y| ≤ B)
    (hB : 0 < B) (hr : 0 ≤ r) (hn : 0 < n) :
    bad (iid p (Fin n)) (fun v => |volume u v - n*avg p u| ≤ r) ≤ 2*risk n B r := by
  have ha : 0 < Fintype.card (Fin n) := by simpa
  have t := iid_tail p (volume (n:=n) u) (volume_lip u ho) hB hr ha
  have t' := iid_tail p (fun v : Fin n → X => -volume u v)
    (fun i x y e => by rw [neg_sub_neg,abs_sub_comm]; exact volume_lip u ho i x y e)
    hB hr ha
  have neg_mean (f : (Fin n → X) → ℝ) :
      avg (iid p (Fin n)) (fun v => -f v) = -avg (iid p (Fin n)) f :=
    by simp [avg,mul_neg,sum_neg_distrib]
  rw [neg_mean,volume_mean,Fintype.card_fin] at t'
  rw [volume_mean,Fintype.card_fin] at t
  rw [bad_avg,two_mul]
  refine le_trans ?_ (add_le_add t t')
  rw [← Probe.add]
  apply Probe.mono
  intro v
  by_cases h : |volume u v - (n:ℝ)*avg p u| ≤ r
  · simp only [h,↓reduceIte]; split_ifs <;> norm_num
  · rw [abs_le,not_and_or] at h
    split_ifs <;> norm_num
    rcases h with h|h <;> linarith

def Band (p : Probe.Law A) (m : ℕ) (r : ℝ) (s : A → ℕ) :=
  ∀ a, |(s a:ℝ) - (m:ℝ)*p.w a| ≤ r

theorem band_bad (q : Probe.Law W) (p : Probe.Law A)
    (μ : Probe.Law X) (x : W → Fin n → X) (hx : push q x = iid μ (Fin n))
    (word : X → A → ℕ) (s : W → A → ℕ) {h : ℕ} (ht : 0 < h)
    (hword : ∀ v a, word v a ≤ h)
    (hs : ∀ w a, s w a = ∑ i, word (x w i) a)
    (hm : ∀ a, avg μ (fun v => (word v a:ℝ)) = h*p.w a)
    (hr : 0 ≤ r) (hn : 0 < n) :
    bad q (fun w => Band p (n*h) r (s w)) ≤ Fintype.card A * (2*risk n h r) := by
  apply (bad_all q (fun a w => |(s w a:ℝ) - ((n*h:ℕ):ℝ)*p.w a| ≤ r)).trans
  suffices hq : ∀ a, bad q (fun w => |(s w a:ℝ) - ((n*h:ℕ):ℝ)*p.w a| ≤ r) ≤
      2*risk n h r by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun a _ => hq a)
  intro a
  have hu (u v : X) : |(word u a:ℝ) - word v a| ≤ h := by
    apply abs_sub_le_iff.mpr
    constructor <;> refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_ <;>
      exact_mod_cast hword _ a
  have he := volume_bad μ (fun v => (word v a:ℝ)) hu (by positivity) hr hn
  rw [bad_avg,← hx,avg_push,hm] at he
  rw [bad_avg]
  simpa only [hs,volume,Nat.cast_sum,Nat.cast_mul,mul_assoc] using he

theorem request_bad (p : Probe.Law A)
    (hr : 0 ≤ r) (hn : 0 < n) :
    bad (iid p (Fin n)) (fun w => Band p n r
      (fun a => ∑ i, if w i = a then 1 else 0)) ≤
    Fintype.card A * (2*risk n 1 r) := by
  have hi : push (iid p (Fin n)) id = iid p (Fin n) := by
    apply law_ext; intro F; exact avg_push _ _ _
  have h := band_bad (iid p (Fin n)) p p id hi
    (fun v a => if v = a then 1 else 0)
    (fun w a => ∑ i, if w i = a then 1 else 0) (h:=1) (by decide)
    (by intro v a; split <;> simp) (by intro w a; rfl)
    (by intro a; simp [avg]) hr hn
  simpa only [mul_one,Nat.cast_one] using h

theorem bad_image (q : Probe.Law W) (f : W → X) (P : X → Prop) :
    bad (push q f) P = bad q (fun w => P (f w)) := by
  rw [bad_avg,bad_avg,avg_push]

theorem bad_mono (q : Probe.Law W) {F G : W → Prop}
    (h : ∀ w, F w → G w) : bad q G ≤ bad q F := by
  rw [bad_avg,bad_avg]
  apply Probe.mono
  intro w
  by_cases e : F w
  · simp [h w e,e]
  · simp only [e,↓reduceIte]; split <;> simp

theorem bad_nested (q : Probe.Law W) {F G : W → Prop}
    (h : ∀ w, F w → G w) : bad (after q (keep G)) F ≤ bad q F := by
  have hu : prob q (keep G) ≤ 1 :=
    (Probe.mono q (keep G).le).trans_eq (avg_const _ _)
  have hp : 0 ≤ prob (after q (keep G)) (keep F) :=
    Probe.nonneg _ (keep F).nn
  refine sub_le_sub_left (le_trans ?_ (mul_le_of_le_one_left hp hu)) _
  unfold prob
  change _ ≤ prob q (keep G) * avg (after q (keep G)) _
  rw [bayes]
  apply Probe.mono
  intro w
  by_cases e : F w
  · simp [keep,e,h w e]
  · simp [keep,e]

def pile {I : Type} [Fintype I] (a : I → A) (x : A) := Fintype.card {i // a i = x}

omit [Fintype A] in
theorem pile_eq {I : Type} [Fintype I] (v : I → A) (a : A) :
    pile v a = ∑ i, if v i = a then 1 else 0 := by
  rw [pile,Fintype.card_subtype,Finset.card_filter]

theorem pile_bad {I : Type} [Fintype I] (q : Probe.Law W) (p : Probe.Law A)
    (μ : Probe.Law X) (x : W → Fin n → X) (hx : push q x = iid μ (Fin n))
    (word : X → I → A) (ht : 0 < Fintype.card I)
    (hm : ∀ a, avg μ (fun v => (pile (word v) a:ℝ)) = Fintype.card I*p.w a)
    (hr : 0 ≤ r) (hn : 0 < n) :
    bad q (fun w => Band p (n*Fintype.card I) r
      (pile (fun z : Fin n × I => word (x w z.1) z.2))) ≤
      Fintype.card A * (2*risk n (Fintype.card I) r) := by
  apply band_bad q p μ x hx (fun v => pile (word v)) _ ht _ _ hm hr hn
  · intro v a
    exact Fintype.card_subtype_le _
  · intro w a
    simp only [pile_eq,Fintype.sum_prod_type]

def tripleRisk (d n h m : ℕ) (r : ℝ) :=
  d * (2*risk n h r) + d * (2*risk n h r) + d * (2*risk m 1 r)

theorem triple_bad {I Y : Type} [Fintype I] [Fintype Y] {m : ℕ}
    (q : Probe.Law W) (p : Probe.Law A)
    (μ : Probe.Law X) (ν : Probe.Law Y)
    (x : W → Fin n → X) (hx : push q x = iid μ (Fin n))
    (y : W → Fin n → Y) (hy : push q y = iid ν (Fin n))
    (v : W → Fin m → A) (hv : push q v = iid p (Fin m))
    (left : X → I → A) (right : Y → I → A) (ht : 0 < Fintype.card I)
    (hl : ∀ a, avg μ (fun z => (pile (left z) a:ℝ)) = Fintype.card I*p.w a)
    (hd : ∀ a, avg ν (fun z => (pile (right z) a:ℝ)) = Fintype.card I*p.w a)
    (hr : 0 ≤ r) (hn : 0 < n) (hm : 0 < m) :
    bad q (fun w => (Band p (n*Fintype.card I) r
      (pile (fun z : Fin n × I => left (x w z.1) z.2)) ∧
       Band p (n*Fintype.card I) r
      (pile (fun z : Fin n × I => right (y w z.1) z.2))) ∧ Band p m r (pile (v w))) ≤
      tripleRisk (Fintype.card A) n (Fintype.card I) m r := by
  apply (bad_inter q _ _).trans
  refine add_le_add ((bad_inter q _ _).trans (add_le_add
    (pile_bad q p μ x hx left ht hl hr hn) (pile_bad q p ν y hy right ht hd hr hn))) ?_
  have hb : bad (iid p (Fin m)) (fun u => Band p m r (pile u)) ≤
      Fintype.card A * (2*risk m 1 r) := by simpa only [Band,pile_eq] using request_bad p hr hm
  rw [← hv,bad_image] at hb
  exact hb

end Response.SATGraph
