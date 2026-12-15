import Response.SumFree.Core

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def transfer (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (x y : ZMod N) :=
  2*C^2*edgeWeight s d x y + (4*C^2/d*beta d m)*incidence s x y

omit [NeZero m] in
theorem symmetric (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    transfer s d C m x y = transfer s d C m y x := by
  rw [transfer,transfer,edge_symm hx hy,incidence_comm x hx y hy]

omit [NeZero m] in
theorem single_row (hx : x ∈ ordinarySet s) (f : ZMod N → ℝ) (d : ℝ) :
    (∑ y ∈ ordinarySet s, edgeWeight s d x y * f y) =
      ∑ e ∈ idealHost s ∅ x, if e.2.card = 1 then (1/d)*∑ y ∈ e.2, f y else 0 := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s x) = trimmed s x := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [edgeWeight,ite_mul,zero_mul,← sum_filter,hf,graph_fiber hx]
  rw [sum_image]
  · simp
  intro y _ z _ he
  exact singleton_inj.mp (congrArg Prod.snd he)

theorem identity (hx : x ∈ ordinarySet s) (f : ZMod N → ℝ) :
    (∑ e ∈ idealHost s ∅ x, pathWeight d C m e * ∑ y ∈ e.2, f y) =
      ∑ y ∈ ordinarySet s, transfer s d C m x y * f y := by
  simp only [transfer,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [single_row hx,incidence_identity,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hh := (ideal_member s x he).2.2.2.2
  rw [pathWeight_eq]
  rcases hh with h|h <;> norm_num [h] <;> ring

def rowCap (d C E D : ℝ) (m : ℕ) := 2*C^2*(E/d) + 4*C^2/d*beta d m*D

omit [NeZero m] in
theorem row_bound (hd : 0 < d) (hx : x ∈ ordinarySet s)
    (he : graphDegree s x ≤ E) (ht : 2*tripleDegree s x ≤ D) :
    (∑ y ∈ ordinarySet s, transfer s d C m x y) ≤ rowCap d C E D m := by
  simp only [transfer,sum_add_distrib,← mul_sum,edge_sum hx,incidence_sum,rowCap]
  have hb := beta_nonneg hd m
  gcongr

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

abbrev FunctionAt (N : ℕ) := Finset (ZMod N) → Finset (ZMod N) → ℝ

def send (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (F : FunctionAt N) (x : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x, pathWeight d C m e * F e.2 (insert e.1 e.2)

def total (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (F : FunctionAt N) :=
  ∑ x ∈ ordinarySet s, send s d C m F x

omit [NeZero m] in
theorem send_nonneg (hd : 0 < d) {F : FunctionAt N} (hf : ∀ T P, 0 ≤ F T P) :
    0 ≤ send s d C m F x :=
  sum_nonneg (fun e _ => mul_nonneg (pathWeight_nonneg hd C m e) (hf _ _))

omit [NeZero m] in
theorem passing (hd : 0 < d) {F : FunctionAt N} (hf : ∀ T P, 0 ≤ F T P)
    (C : ℝ) (m : ℕ) {T P : Finset (ZMod N)} (hs : SafeRows s T) :
    (∑ e ∈ rows s T P, pathWeight d C m e * F e.2 (insert e.1 e.2)) ≤
      ∑ x ∈ T, send s d C m F x := by
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e he => (row_ideal hs e he).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro v _
  have hh : (rows s T P).filter (fun e => e.1 = v) ⊆ idealHost s ∅ v := by
    intro e h
    obtain ⟨hm,heq⟩ := mem_filter.mp h
    rw [← heq]
    exact (row_ideal hs _ hm).2
  exact sum_le_sum_of_subset_of_nonneg hh
    (fun e _ _ => mul_nonneg (pathWeight_nonneg hd C m e) (hf _ _))

theorem move (hd : 0 < d) (C : ℝ)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    (f : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) :
    total s d C m (fun T _ => ∑ y ∈ T, f y) ≤
      rowCap d C E D m * ∑ y ∈ ordinarySet s, f y := by
  unfold total send
  rw [sum_congr rfl (fun x hx => identity (m := m) (C := C) (d := d) hx f),sum_comm,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  rw [sum_congr rfl (fun x hx => symmetric (m := m) (C := C) (d := d) hx hy)]
  exact row_bound hd hy (hh y hy).1 (hh y hy).2

omit [NeZero m] in
theorem collect (hd : 0 < d) {F H : FunctionAt N} {f : ZMod N → ℝ}
    (h : ∀ T P, F T P ≤ H T P + ∑ y ∈ T, f y) :
    total s d C m F ≤ total s d C m H + total s d C m (fun T _ => ∑ y ∈ T, f y) := by
  unfold total send
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _) (pathWeight_nonneg hd C m e)

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def bill (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) : FunctionAt N :=
  fun T P => pathSum s d C m none k T P + pairSum s d C m k T P

def fault (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) : FunctionAt N :=
  fun T P => if safeMask s T P then junction s d C m k T P else 1

omit [NeZero m] in
theorem bill_pos (hd : 0 < d) (T P : Finset (ZMod N)) : 0 ≤ bill s d C m k T P :=
  add_nonneg (pathSum_nonneg s hd _ _ _ _ _ _) (pairSum_nonneg s hd _ _ _ _ _)

omit [NeZero m] in
theorem recurse (hd : 0 < d) (T P : Finset (ZMod N)) :
    bill s d C m (k+1) T P ≤ fault s d C m k T P +
      ∑ y ∈ T, send s d C m (bill s d C m k) y := by
  unfold bill fault
  rw [pathSum,pairSum]
  split
  next hs =>
    have he := (of_decide_eq_true hs : SafeRows s T ∧ (slots s T P).Nodup ∧
      ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P)
    have hh := passing (s := s) hd (F := bill s d C m k) (bill_pos hd) C m (P := P) he.1
    simp only [bill,mul_add,sum_add_distrib] at hh
    simp only [immediate,zero_add]
    rw [add_left_comm]
    exact add_le_add le_rfl hh
  simpa [immediate,blockedRequest,bill] using!
    (sum_nonneg (s := T) (fun y _ => send_nonneg (x := y) (C := C) (s := s)
      (m := m) hd (F := bill s d C m k) (bill_pos hd)))

omit [NeZero m] in
theorem send_all (F : FunctionAt N) :
    (∑ x ∈ available s, send s d C m F x) = total s d C m F := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have he : idealHost s ∅ x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hn (mem_filter.mpr ⟨hx,(mem_filter.mp he).2.1⟩)
  simp [send,he]

def transported (s : Finset (ZMod N)) (d C A : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => total s d C m (fault s d C m k) + A*transported s d C A m k

theorem total_bound (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    total s d C m (bill s d C m k) ≤ transported s d C A m k := by
  induction k with
  | zero => simp [total,send,bill,pathSum,pairSum,transported]
  | succ k ih =>
    rw [transported]
    apply (collect hd (recurse (s := s) (C := C) (m := m) (k := k) hd)).trans
    apply add_le_add le_rfl
    have hf : ∀ y, 0 ≤ send s d C m (bill s d C m k) y := fun _ => send_nonneg hd (bill_pos hd)
    apply (move hd C hh _ hf).trans
    exact mul_le_mul ha ih (sum_nonneg (fun i _ => hf i)) hp

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

omit [NeZero m] in
theorem path_step (hd : 0 < d) (t : Option (ZMod N)) (k : ℕ) (T P : Finset (ZMod N)) :
    pathSum s d C m t k T P ≤ pathSum s d C m t (k+1) T P := by
  induction k generalizing T P with
  | zero =>
    rw [pathSum]
    exact pathSum_nonneg _ hd _ _ _ _ _ _
  | succ k ih =>
    conv_lhs => rw [pathSum]
    conv_rhs => rw [pathSum]
    split
    · exact add_le_add le_rfl (sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (ih _ _) (pathWeight_nonneg hd _ _ e))
    exact le_rfl

omit [NeZero m] in
theorem arm_positive (hd : 0 < d) (e : Event (ZMod N)) (y : ZMod N) :
    0 ≤ arm s d C m k e y :=
  mul_nonneg (by positivity) (pathSum_nonneg _ hd _ _ _ _ _ _)

omit [NeZero m] in
theorem arm_step (hd : 0 < d) (e : Event (ZMod N)) (y : ZMod N) :
    arm s d C m k e y ≤ arm s d C m (k+1) e y :=
  mul_le_mul_of_nonneg_left (path_step hd _ _ _ _) (by positivity)

omit [NeZero m] in
theorem fault_pos (hd : 0 < d) (T P : Finset (ZMod N)) : 0 ≤ fault s d C m k T P := by
  unfold fault
  split
  · exact add_nonneg (sum_nonneg fun _ _ => fork_nonneg _ _ (arm_positive hd) _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => arm_positive hd _ _)
  norm_num

omit [NeZero m] in
theorem fault_step (hd : 0 < d) (T P : Finset (ZMod N)) :
    fault s d C m k T P ≤ fault s d C m (k+1) T P := by
  unfold fault
  split
  · apply add_le_add
    · apply sum_le_sum
      intro e _
      exact sum_le_sum fun y _ => mul_le_mul (arm_step hd e y)
        (sum_le_sum fun a _ => arm_step hd a y)
        (sum_nonneg fun a _ => arm_positive hd a y) (arm_positive hd _ _)
    exact sum_le_sum fun y _ => sum_le_sum fun a _ => arm_step hd a y
  exact le_rfl

omit [NeZero m] in
theorem total_pos (hd : 0 < d) :
    0 ≤ total s d C m (fault s d C m k) :=
  sum_nonneg (fun _ _ => send_nonneg hd (fault_pos hd))

omit [NeZero m] in
theorem total_step (hd : 0 < d) :
    total s d C m (fault s d C m k) ≤ total s d C m (fault s d C m (k+1)) :=
  sum_le_sum (fun _ _ => sum_le_sum (fun _ _ =>
    mul_le_mul_of_nonneg_left (fault_step hd _ _) (pathWeight_nonneg hd _ _ _)))

omit [NeZero m] in
theorem geometric (hd : 0 < d) {A : ℝ} (ha : 0 ≤ A) (k : ℕ) :
    transported s d C A m k ≤ (1+A)^k * total s d C m (fault s d C m k) := by
  induction k with
  | zero => simpa [transported] using (total_pos (s := s) (k := 0) (C := C) (m := m) hd)
  | succ k ih =>
    rw [transported]
    have hh := total_pos (s := s) (C := C) (m := m) (k := k) hd
    have hp := one_le_pow₀ (show 1 ≤ 1+A from le_add_of_nonneg_right ha) (n := k)
    apply le_trans _ (mul_le_mul_of_nonneg_left (total_step hd) (by positivity))
    apply (add_le_add (le_mul_of_one_le_left hh hp) (mul_le_mul_of_nonneg_left ih ha)).trans
    exact le_of_eq (by ring)

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def localCost (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  ((∑ x ∈ available s, fault s d C m k {x} ∅) + total s d C m (fault s d C m k)) +
    ∑ x ∈ available s, pathSum s d C m (some x) k {x} ∅

omit [NeZero m] in
theorem local_nonneg (hd : 0 < d) : 0 ≤ localCost s d C m k :=
  add_nonneg (add_nonneg (sum_nonneg (fun _ _ => fault_pos hd _ _)) (total_pos hd))
    (sum_nonneg (fun _ _ => pathSum_nonneg s hd _ _ _ _ _ _))

theorem roots (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    (∑ x ∈ available s, bill s d C m k {x} ∅) ≤
      (1+A)^k*((∑ x ∈ available s, fault s d C m k {x} ∅) + total s d C m (fault s d C m k)) := by
  cases k with
  | zero =>
    have h := add_nonneg
      (sum_nonneg (s := available s) (fun x _ => fault_pos (s := s) (m := m)
        (k := 0) (C := C) hd {x} ∅)) (total_pos (s := s) (C := C) (m := m) (k := 0) hd)
    simpa [bill,pathSum,pairSum] using h
  | succ k =>
    apply (sum_le_sum (s := available s) (fun x _ => recurse (s := s) (m := m)
      (C := C) (k := k) hd {x} ∅)).trans
    simp only [sum_singleton,sum_add_distrib,send_all]
    rw [mul_add]
    have h1 := le_add_of_nonneg_right hp (a := (1:ℝ))
    apply add_le_add
    · apply (sum_le_sum (s := available s) (fun x _ => fault_step (s := s) (C := C) (m := m) (k := k) hd {x} ∅)).trans
      exact le_mul_of_one_le_left (sum_nonneg fun _ _ => fault_pos hd _ _) (one_le_pow₀ h1)
    apply (total_bound hd ha hp hh k).trans
    apply (geometric hd hp k).trans
    exact mul_le_mul (pow_le_pow_right₀ h1 (Nat.le_succ k)) (total_step hd)
      (total_pos hd) (by positivity)

theorem reduce (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    (∑ x ∈ available s, graphCharge d C m k s x) ≤
      ((1+d)^3*(1+A)^k)*localCost s d C m k := by
  unfold graphCharge localCost
  change (∑ x ∈ available s, (1+d)^3*(bill s d C m k {x} ∅ +
    pathSum s d C m (some x) k {x} ∅)) ≤ _
  rw [← mul_sum,sum_add_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  exact add_le_add (roots hd ha hp hh k)
    (le_mul_of_one_le_left (sum_nonneg fun x _ => pathSum_nonneg s hd _ _ _ _ _ _)
      (one_le_pow₀ (le_add_of_nonneg_right hp)))

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def multiplier (d A q : ℝ) (k : ℕ) := ((1+d)^3*(1+A)^k)/q

theorem guarded (hd : 0 < d) {A q : ℝ} (hq : 0 < q)
    (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ s, G j s → q ≤ (available s).card ∧
      ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    restricted G (badRate (graphCharge d C m k)) j 0 ∅ ≤
      multiplier d A q k * restricted G (fun s => localCost s d C m k) j 0 ∅ := by
  rw [← restricted_scale]
  apply restricted_last
  intro t ht
  rw [zero_add] at ht
  obtain ⟨hs,he⟩ := hh t ht
  unfold badRate multiplier
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (reduce hd ha hp he k) (by positivity)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (local_nonneg hd)) hq hs)

open Auxiliary Witness
variable {B h w M : ℕ} {R ρ Z δ L : ℝ}

theorem endpoint {U : Config} {p z price : ℝ}
    (S : FinalScale N j w m k U p d b δ C price z)
    (hl : multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => localCost s d C m k) j 0 ∅ ≤ 1/(16*d)) :
    restricted (U.guarded N) (badRate (graphCharge d C m k)) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ hl
  have hd' := S.F.cap
  have hβ := beta_nonneg hd m
  have he : 0 ≤ S.F.E := by
    have hm := S.F.box.left
    have hu := S.F.box.lower
    have hb := S.F.boundE
    have hc := S.F.graph
    have hl := S.F.box.right
    have hn := S.nonneg
    have h1 : lowD N j U.a ≤ highD N j U.a := by
      unfold lowD highD
      have hmin : minimum N j U.a ≤ maximum N j U.a := exp_le_exp.mpr (by linarith)
      have hp : 0 ≤ U.a*(maximum N j U.a/√(N:ℝ)) := by unfold maximum;positivity
      linarith [show 3*j*minimum N j U.a/(N:ℝ) ≤ 3*j*maximum N j U.a/N by gcongr]
    have h2 : 0 ≤ gapD N j U.a d := by
      unfold gapD
      exact le_max_iff.mpr (by rcases le_total (lowD N j U.a) d with h|h
                               · left;linarith
                               · right;linarith)
    have h3 : 0 ≤ Witness.correction U.B U.h U.R := by unfold Witness.correction overlap;positivity
    linarith
  apply guarded hd (exp_pos _) (E := S.F.E) (D := S.F.D) _ (by positivity)
  · intro t ht
    have ho := open_set le_rfl S.F.box.alive ht.2.1
    exact ⟨ht.2.1.minimum_le ho le_rfl,fun x hx =>
      let h := (S.F.host ht.1 ht.2.1).degrees x hx
      ⟨h.1,h.2.1⟩⟩
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d := by simpa only [← S.cost] using S.width
  unfold rowCap
  rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
    (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
  rw [div_le_iff₀ hd]
  nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_local_charges
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      restricted ((U k).guarded (2*(k+1)))
        (fun s => Transport.localCost s (d k) (C k) (M k) (depth k))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_scales r p d U depth M C b δ w z hz price hprice hr hsmall hscale hsize hchain ?_ ?_
  · filter_upwards [hfinal] with k hk
    obtain ⟨S,_⟩ := hk
    exact ⟨S⟩
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact Transport.endpoint S hs

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def through (s : Finset (ZMod N)) (x y : ZMod N) :=
  univ.filter fun F : Finset (ZMod N) =>
    x ≠ y ∧ (((x+y ∈ s ∨ x-y ∈ s ∨ y-x ∈ s) ∧ F = {x,y}) ∨
      ∃ z ∈ thirdLabels s x y, F = {x,y,z})

theorem through_comm (s : Finset (ZMod N)) (x y : ZMod N) : through s x y = through s y x := by
  ext F
  simp only [through,mem_filter,mem_univ,true_and,third_comm s y x,add_comm y x,
    insert_comm y x,ne_comm (a := y) (b := x)]
  rw [show ({y,x}:Finset _) = {x,y} by ext; simp [or_comm]]
  tauto

theorem via (he : e ∈ idealHost s ∅ x) (hy : y ∈ e.2) :
    insert x e.2 ∈ through s x y := by
  obtain ⟨hv,hn,_,ho,_⟩ := ideal_member s x he
  obtain ⟨hr,_,_,hg⟩ := mem_filter.mp he
  have hc := (mem_filter.mp (mem_filter.mp hr).1).2.2
  rw [hv] at hc
  refine mem_filter.mpr ⟨mem_univ _,fun h => hn (h.symm ▸ hy),?_⟩
  rcases hc with ⟨v,_,_,_,h⟩|⟨v,_,w,_,hv,hw,hn,ht,h⟩
  · have he' : y=v := by simpa [h] using hy
    subst v
    exact Or.inl ⟨hg _ h,by rw [h]⟩
  right
  rw [h] at hy ⊢
  rcases mem_insert.mp hy with rfl|hy
  · exact ⟨w,mem_filter.mpr ⟨ho (by rw [h];simp),hv,hw,hn,ht⟩,rfl⟩
  obtain rfl := mem_singleton.mp hy
  refine ⟨v,mem_filter.mpr ⟨ho (by rw [h];simp),hw,hv,Ne.symm hn,?_⟩,?_⟩
  · unfold Triple at *
    rw [add_comm y v]
    tauto
  rw [show ({v,y}:Finset _) = {y,v} by ext; simp [or_comm]]

theorem from_via (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s)
    (hf : F ∈ through s x y) :
    ∃ e ∈ idealHost s ∅ x, y ∈ e.2 ∧ insert x e.2 = F := by
  obtain ⟨_,hne,h⟩ := mem_filter.mp hf
  obtain ⟨_,ho⟩ := mem_filter.mp hx
  obtain ⟨hy',hyo⟩ := mem_filter.mp hy
  rcases h with ⟨hg,rfl⟩|⟨z,hz,rfl⟩
  · have hc : Conflict s x y := by unfold Conflict;tauto
    refine ⟨(x,{y}),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,mem_singleton_self _,Or.inl ⟨y,hy',hne,hc,rfl⟩⟩,insert_ne_empty _ _⟩,
      ho,?_,?_⟩,mem_singleton_self _,rfl⟩
    · simpa using hyo
    simpa using hg
  obtain ⟨hz',_,hxz,hyz,ht⟩ := mem_filter.mp hz
  obtain ⟨ha,hzo⟩ := mem_filter.mp hz'
  refine ⟨(x,{y,z}),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,mem_singleton_self _,Or.inr ⟨y,hy',z,ha,hne,hxz,hyz,ht,rfl⟩⟩,insert_ne_empty _ _⟩,
    ho,?_,?_⟩,mem_insert_self _ _,rfl⟩
  · simp [hyo,hzo]
  intro v he
  have hh := congrArg Finset.card (show ({y,z}:Finset _)= {v} from he)
  simp [hyz] at hh

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

theorem through_image (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    through s x y = ((idealHost s ∅ x).filter (fun e => y ∈ e.2)).image (fun e => insert x e.2) := by
  ext F
  constructor
  · intro hf
    obtain ⟨e,he,hv,rfl⟩ := from_via hx hy hf
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,rfl⟩
  intro hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  exact via (mem_filter.mp he).1 (mem_filter.mp he).2

theorem through_sum (hx : x ∈ ordinarySet s) (f : Finset (ZMod N) → ZMod N → ℝ) :
    (∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, f F y) =
      ∑ e ∈ idealHost s ∅ x, ∑ y ∈ e.2, f (insert x e.2) y := by
  have he : ∀ y ∈ ordinarySet s, (∑ F ∈ through s x y, f F y) =
      ∑ e ∈ idealHost s ∅ x, if y ∈ e.2 then f (insert x e.2) y else 0 := by
    intro y hy
    rw [through_image hx hy,← sum_filter]
    apply sum_image
    intro e he g hg hh
    have ha := (mem_filter.mp he).1
    have hb := (mem_filter.mp hg).1
    apply ideal_injective s x e g ha hb
    rw [(ideal_member _ _ ha).1,(ideal_member _ _ hb).1]
    exact hh
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro e he
  have hs := (ideal_member s x he).2.2.2.1
  have ht : (ordinarySet s).filter (fun y => y ∈ e.2) = e.2 :=
    by ext y;exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
  rw [← sum_filter,ht]

def mass (d C : ℝ) (m : ℕ) (F : Finset (ZMod N)) :=
  2*C^2*((F.card-1:ℕ):ℝ)/d * beta d m^(F.card-2)

omit [NeZero m] [NeZero N] in
theorem mass_pos (hd : 0 < d) (F : Finset (ZMod N)) : 0 ≤ mass d C m F := by
  have hb := beta_nonneg hd m
  unfold mass
  positivity

theorem mass_eq (he : e ∈ idealHost s ∅ x) :
    mass d C m (insert x e.2) = pathWeight d C m e := by
  have hh := ideal_member s x he
  unfold mass
  rw [pathWeight_eq,card_insert_of_notMem hh.2.1,Nat.add_sub_cancel]
  rfl

theorem through_weight (hx : x ∈ ordinarySet s) (f : Finset (ZMod N) → ZMod N → ℝ) :
    (∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, mass d C m F * f F y) =
      ∑ e ∈ idealHost s ∅ x, pathWeight d C m e * ∑ y ∈ e.2, f (insert x e.2) y := by
  rw [through_sum hx (fun F y => mass d C m F * f F y)]
  apply sum_congr rfl
  intro e he
  simp only [mass_eq he,mul_sum]

theorem through_pos (hf : F ∈ through s x y) : F ≠ ∅ := by
  obtain ⟨_,_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩ := mem_filter.mp hf <;> exact insert_ne_empty _ _

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def foldArc (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) :=
  ∑ x ∈ ordinarySet s, ∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, f x F y

theorem reverse (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun y F x => f x F y) = foldArc s f := by
  unfold foldArc
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [through_comm]

theorem pull {ι : Type} (s : Finset (ZMod N)) (A : Finset ι)
    (f : ι → ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun x F y => ∑ i ∈ A, f i x F y) = ∑ i ∈ A, foldArc s (f i) := by
  unfold foldArc
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem exchange (s : Finset (ZMod N))
    (f : ZMod N → Finset (ZMod N) → ZMod N → ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun x F y => foldArc s (fun u G v => f u G v x F y)) =
      foldArc s (fun u G v => foldArc s (f u G v)) := by
  change foldArc s (fun x F y => ∑ u ∈ ordinarySet s,
    ∑ v ∈ ordinarySet s, ∑ G ∈ through s u v, f u G v x F y) = _
  rw [pull s _ (fun u x F y => ∑ v ∈ ordinarySet s, ∑ G ∈ through s u v, f u G v x F y)]
  apply sum_congr rfl
  intro u _
  rw [pull s _ (fun v x F y => ∑ G ∈ through s u v, f u G v x F y)]
  apply sum_congr rfl
  intro v _
  rw [pull s _ (fun G x F y => f u G v x F y)]

theorem fold_mul (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) (a b : ℝ) :
    a * foldArc s f * b = foldArc s (fun x F y => a * f x F y * b) := by
  simp only [foldArc,mul_sum,sum_mul]

def kernel (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) :
    ℕ → ZMod N → Finset (ZMod N) → ZMod N → Finset (ZMod N) → ℝ
  | 0, x, P, y, Q => if x = y ∧ P ≠ Q then 1 else 0
  | k+1, x, P, y, Q => foldArc s (fun u F v =>
      (if x = u ∧ P ≠ F then 1 else 0)*mass d C m F*kernel s d C m k v F y Q)

omit [NeZero m] in
theorem join (s : Finset (ZMod N)) (d C : ℝ) (m i j : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    kernel s d C m (i+1+j) x P y Q =
      foldArc s (fun u F v => kernel s d C m i x P u F * mass d C m F * kernel s d C m j v F y Q) := by
  induction i generalizing x P with
  | zero => rw [show 0+1+j = j+1 by omega];simp only [kernel]
  | succ i ih =>
    rw [show i+1+1+j = (i+1+j)+1 by omega]
    conv_lhs => rw [kernel]
    conv_rhs =>
      arg 2
      ext u F v
      rw [kernel]
      simp only [foldArc,sum_mul]
    have hf := exchange s (fun u F v r B t =>
      (if x = r ∧ P ≠ B then 1 else 0)*mass d C m B*
        (kernel s d C m i t B u F * mass d C m F * kernel s d C m j v F y Q))
    simp only [foldArc,mul_assoc] at hf
    simp only [ih,foldArc,mul_sum,mul_assoc]
    exact hf

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

omit [NeZero m] in
theorem flip (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    kernel s d C m k x P y Q = kernel s d C m k y Q x P := by
  induction k generalizing x y P Q with
  | zero => simp only [kernel,eq_comm (a := x) (b := y),ne_comm (a := P) (b := Q)]
  | succ k ih =>
    have hr := join s d C m k 0 y Q x P
    rw [Nat.add_zero] at hr
    rw [hr,← reverse]
    conv_lhs => rw [kernel]
    unfold foldArc
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro F _
    dsimp only
    rw [ih]
    simp only [kernel,eq_comm (a := v) (b := x),ne_comm (a := F) (b := P)]
    ring

omit [NeZero m] in
theorem positive (hd : 0 < d) (k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) (Q : Finset (ZMod N)) : 0 ≤ kernel s d C m k x P y Q := by
  induction k generalizing x P with
  | zero => rw [kernel];split <;> norm_num
  | succ k ih =>
    rw [kernel]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun F _ =>
      mul_nonneg (mul_nonneg (by split <;> norm_num) (mass_pos hd F)) (ih _ _)

omit [NeZero m] in
theorem advance (hx : x ∈ ordinarySet s) :
    kernel s d C m (k+1) x P y Q =
      ∑ u ∈ ordinarySet s, ∑ F ∈ through s x u,
        if P ≠ F then mass d C m F * kernel s d C m k u F y Q else 0 := by
  rw [kernel,foldArc,sum_eq_single_of_mem x hx]
  · simp [ite_mul]
  intro u _ hn
  simp [Ne.symm hn]

theorem advance_row (hx : x ∈ ordinarySet s) :
    kernel s d C m (k+1) x P y Q =
      ∑ e ∈ idealHost s ∅ x, if P ≠ insert e.1 e.2 then
        pathWeight d C m e * ∑ u ∈ e.2, kernel s d C m k u (insert e.1 e.2) y Q else 0 := by
  rw [advance hx,through_sum hx (fun F u => if P ≠ F then
      mass d C m F * kernel s d C m k u F y Q else 0)]
  apply sum_congr rfl
  intro e he
  rw [(ideal_member s x he).1]
  by_cases h : P ≠ insert x e.2
  · simp [h,mass_eq he,mul_sum]
  simp [not_not.mp h]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def bundle (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) (Q : Finset (ZMod N)) :=
  ∑ i ∈ range k, kernel s d C m (i+1) x P y Q

omit [NeZero m] in
theorem bundle_pos (hd : 0 < d) :
    0 ≤ bundle s d C m k x P y Q := sum_nonneg fun _ _ => positive hd _ _ _ _ _

omit [NeZero m] in
theorem bundle_flip (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    bundle s d C m k x P y Q = bundle s d C m k y Q x P :=
  sum_congr rfl fun _ _ => flip _ _ _ _ _ _ _ _ _

def continuation (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (y : ZMod N) (e : Event (ZMod N)) :=
  ∑ u ∈ e.2, bundle s d C m k u (insert e.1 e.2) y ∅

def branch (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (y : ZMod N) (e : Event (ZMod N)) :=
  pathWeight d C m e * (mark (y ∈ e.2) + continuation s d C m k y e)

theorem bundle_row (hx : x ∈ ordinarySet s) :
    bundle s d C m (k+1) x P y ∅ =
      ∑ e ∈ idealHost s ∅ x, if P ≠ insert e.1 e.2 then branch s d C m k y e else 0 := by
  unfold bundle
  rw [sum_congr rfl (fun i _ => advance_row (m := m) (d := d) (C := C) (k := i)
    (P := P) (y := y) (Q := ∅) hx),sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases hh : P = insert e.1 e.2
  · simp [hh]
  simp only [ne_eq,hh,not_false_eq_true,ite_true,← mul_sum,branch]
  congr 1
  rw [sum_range_succ']
  have ht : (∑ u ∈ e.2, kernel s d C m 0 u (insert e.1 e.2) y ∅) = mark (y ∈ e.2) := by
    simp [kernel,insert_ne_empty,mark]
  rw [ht,add_comm,sum_comm]
  rfl

omit [NeZero m] in
theorem branch_nonneg (hd : 0 < d) :
    0 ≤ branch s d C m k y e :=
  mul_nonneg (pathWeight_nonneg hd _ _ _)
    (add_nonneg (by unfold mark;split <;> norm_num) (sum_nonneg fun _ _ => bundle_pos hd))

theorem raw_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) : 1 ≤ d^2*pathWeight d C m e := by
  have hp : 0 < d := by linarith
  have hc' : 1 ≤ C^2 := one_le_pow₀ hc
  rw [pathWeight_eq]
  rcases (ideal_member s x he).2.2.2.2 with hh|hh
  · norm_num [hh]
    field_simp
    nlinarith
  have hb : 1/d ≤ beta d m := div_le_div_of_nonneg_right
    (hl.trans (le_add_of_nonneg_left (by positivity))) hp.le
  norm_num [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
  field_simp
  linarith

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

theorem slot_immediate (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (hn : (slots s T P).Nodup) (y : ZMod N) :
    immediate (some y) (slots s T P) ≤ d^2 *
      ∑ e ∈ rows s T P, pathWeight d C m e * mark (y ∈ e.2) := by
  have hp : 0 < d := by linarith
  have hh : ∀ e ∈ rows s T P, 0 ≤ pathWeight d C m e * mark (y ∈ e.2) :=
    fun e _ => mul_nonneg (pathWeight_nonneg hp _ _ _) (by unfold mark;split <;> norm_num)
  by_cases hy : y ∈ slots s T P
  · obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hy
    have he' : e ∈ rows s T P := mem_toList.mp he
    have hf' : y ∈ e.2 := mem_toList.mp hf
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum hh he') (sq_nonneg d))
    rw [show mark (y ∈ e.2) = 1 by simp [mark,hf'],mul_one]
    apply le_trans _ (raw_bound hd hl hc (row_ideal hs e he').2)
    change ((slots s T P).count y:ℝ) ≤ 1
    exact_mod_cast List.nodup_iff_count_le_one.mp hn y
  simp only [immediate,List.count_eq_zero_of_not_mem hy,Nat.cast_zero]
  exact mul_nonneg (sq_nonneg d) (sum_nonneg hh)

theorem branches (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    (∑ e ∈ rows s T P, branch s d C m k y e) ≤
      ∑ x ∈ T, bundle s d C m (k+1) x P y ∅ := by
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e he => (row_ideal hs e he).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro v hv
  rw [bundle_row (ht hv),← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => branch_nonneg hd)
  intro e he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  rw [← hb]
  exact mem_filter.mpr ⟨(row_ideal hs e ha).2,Ne.symm (mem_filter.mp ha).2⟩

theorem path_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (k : ℕ) (ht : T ⊆ ordinarySet s) :
    pathSum s d C m (some y) k T P ≤ d^2 * ∑ x ∈ T, bundle s d C m k x P y ∅ := by
  have hp : 0 < d := by linarith
  induction k generalizing T P with
  | zero => simp [pathSum,bundle]
  | succ k ih =>
    rw [pathSum]
    split
    next hh =>
      obtain ⟨hs,hn,_⟩ := (of_decide_eq_true hh :
        SafeRows s T ∧ (slots s T P).Nodup ∧ ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P)
      apply le_trans _ (mul_le_mul_of_nonneg_left (branches hp hs ht) (sq_nonneg d))
      have he : ∀ e ∈ rows s T P, pathWeight d C m e *
          pathSum s d C m (some y) k e.2 (insert e.1 e.2) ≤
          d^2*(pathWeight d C m e * continuation s d C m k y e) := by
        intro e he
        have hv := (ideal_member _ _ (row_ideal hs e he).2).2.2.2.1
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih hv) (pathWeight_nonneg hp _ _ e)
      apply (add_le_add (slot_immediate (m := m) hd hl hc hs hn y) (sum_le_sum he)).trans
      simp only [branch,mul_add,sum_add_distrib,← mul_sum]
      exact le_of_eq (by ring)
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => bundle_pos hp)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def full (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) := ∑ i ∈ range (k+1), kernel s d C m i x P y ∅

omit [NeZero m] in
theorem full_mark (hp : P ≠ ∅) :
    full s d C m k x P y = mark (x=y) + bundle s d C m k x P y ∅ := by
  unfold full bundle
  rw [sum_range_succ',add_comm]
  simp [kernel,hp,mark]

omit [NeZero m] in
theorem full_branch (e : Event (ZMod N)) :
    branch s d C m k y e = pathWeight d C m e *
      ∑ u ∈ e.2, full s d C m k u (insert e.1 e.2) y := by
  have he : ∀ u, full s d C m k u (insert e.1 e.2) y =
      mark (u=y) + bundle s d C m k u (insert e.1 e.2) y ∅ :=
    fun _ => full_mark (insert_ne_empty _ _)
  simp only [he,branch,continuation,sum_add_distrib,mark]
  have hm : (∑ u ∈ e.2, mark (u=y)) = mark (y ∈ e.2) := by
    by_cases hy : y ∈ e.2
    · rw [sum_eq_single_of_mem y hy]
      · simp [mark,hy]
      exact fun u _ hn => by simp [mark,hn]
    rw [sum_eq_zero (fun u hu => by simp [mark,show u ≠ y from fun h => hy (h ▸ hu)])]
    simp [mark,hy]
  simpa only [mark,continuation] using congrArg (fun a => pathWeight d C m e * (a+continuation s d C m k y e)) hm.symm

omit [NeZero m] in
theorem join_empty (s : Finset (ZMod N)) (d C : ℝ) (m i j : ℕ) (y : ZMod N) :
    foldArc s (fun u F v =>
      mass d C m F * kernel s d C m j v F y ∅ * kernel s d C m i u F y ∅) =
      kernel s d C m (i+1+j) y ∅ y ∅ := by
  rw [join]
  unfold foldArc
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro F _
  dsimp only
  rw [flip s d C m i]
  ring

omit [NeZero m] in
theorem distribute (s : Finset (ZMod N)) (d C : ℝ) (m k r : ℕ) (y : ZMod N) :
    foldArc s (fun u F v =>
      mass d C m F * full s d C m k v F y * bundle s d C m r u F y ∅) =
      ∑ i ∈ range r, ∑ j ∈ range (k+1), kernel s d C m (i+1+1+j) y ∅ y ∅ := by
  simp only [full,bundle,mul_sum]
  rw [pull s _ (fun i u F v => (∑ j ∈ range (k+1), mass d C m F *
    kernel s d C m j v F y ∅) * kernel s d C m (i+1) u F y ∅)]
  apply sum_congr rfl
  intro i _
  simp only [sum_mul]
  rw [pull s _ (fun j u F v => mass d C m F *
    kernel s d C m j v F y ∅ * kernel s d C m (i+1) u F y ∅)]
  exact sum_congr rfl fun j _ => join_empty _ _ _ _ _ _ _

omit [NeZero m] in
theorem first_joins (hd : 0 < d) (k r : ℕ) :
    foldArc s (fun u F v =>
      mass d C m F * full s d C m k v F y * bundle s d C m r u F y ∅) ≤
      (r:ℝ)*((k+1:ℕ):ℝ)*bundle s d C m (r+k+1) y ∅ y ∅ := by
  rw [distribute]
  have he : ∀ i ∈ range r, ∀ j ∈ range (k+1),
      kernel s d C m (i+1+1+j) y ∅ y ∅ ≤ bundle s d C m (r+k+1) y ∅ y ∅ := by
    intro i hi j hj
    rw [show i+1+1+j = (i+1+j)+1 by omega]
    have h := mem_range.mp hi
    have h' := mem_range.mp hj
    exact single_le_sum (f := fun a => kernel s d C m (a+1) y ∅ y ∅)
      (fun _ _ => positive hd _ _ _ _ _) (mem_range.mpr (by omega))
  apply (sum_le_sum (s := range r) fun i hi => sum_le_sum (he i hi)).trans
  simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc,le_refl]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def returns (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  ∑ y, bundle s d C m k y ∅ y ∅

def localFork (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x y : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x,
    branch s d C m k y e * bundle s d C m (k+1) x (insert e.1 e.2) y ∅

omit [NeZero m] in
theorem localFork_nonneg (hd : 0 < d) : 0 ≤ localFork s d C m k x y :=
  sum_nonneg fun _ _ => mul_nonneg (branch_nonneg hd) (bundle_pos hd)

theorem localFork_bound (hd : 0 < d) :
    (∑ x ∈ ordinarySet s, ∑ y, localFork s d C m k x y) ≤
      ((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ)*returns s d C m (k+1+k+1) := by
  rw [sum_comm,returns,mul_sum]
  apply sum_le_sum
  intro y _
  apply le_trans _ (first_joins (s := s) (C := C) (m := m) hd k (k+1))
  apply le_of_eq
  unfold foldArc localFork
  apply sum_congr rfl
  intro x hx
  rw [through_sum hx (fun F v => mass d C m F * full s d C m k v F y *
    bundle s d C m (k+1) x F y ∅)]
  apply sum_congr rfl
  intro e he
  rw [full_branch,(ideal_member s x he).1,← sum_mul]
  simp only [mass_eq he,← mul_sum]

omit [NeZero m] in
theorem bundle_mono (hd : 0 < d) (hk : k ≤ j) :
    bundle s d C m k x P y Q ≤ bundle s d C m j x P y Q :=
  sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => positive hd _ _ _ _ _

theorem remove_parent (hd : 0 < d) (hx : x ∈ ordinarySet s) :
    bundle s d C m k x P y ∅ ≤ bundle s d C m k x ∅ y ∅ := by
  cases k with
  | zero => simp [bundle]
  | succ k =>
    rw [bundle_row hx,bundle_row hx]
    apply sum_le_sum
    intro e _
    have hh : ∅ ≠ insert e.1 e.2 := Ne.symm (insert_ne_empty _ _)
    simp only [ne_eq,hh,not_false_eq_true,ite_true]
    split
    · exact le_rfl
    exact branch_nonneg hd

omit [NeZero N] in
theorem pair_count (U : Finset (ZMod N)) (f : ZMod N → ZMod N → ℝ)
    :
    (∑ x ∈ U, ∑ y ∈ U.erase x, f x y) =
      ∑ y ∈ U, ∑ x ∈ U.erase y, f x y := by
  have he : ∀ x ∈ U, ∑ y ∈ U.erase x, f x y =
      ∑ y ∈ U, if y ≠ x then f x y else 0 := by
    intro x _
    rw [← sum_filter,filter_ne']
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [ne_comm (a:=y),← sum_filter,filter_ne']

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def wedge (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ)
    (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ) :=
  ∑ x ∈ ordinarySet s, ∑ e ∈ idealHost s ∅ x, pathWeight d C m e *
    ∑ y ∈ e.2, ∑ z ∈ e.2.erase y, f (insert e.1 e.2) y z

theorem wedge_fold (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ) :
    wedge s d C m f = foldArc s (fun x F y => mass d C m F *
      ∑ z ∈ (F.erase x).erase y, f F y z) := by
  unfold wedge foldArc
  apply sum_congr rfl
  intro x hx
  rw [through_weight (C := C) (m := m) (d := d) hx
    (fun F y => ∑ z ∈ (F.erase x).erase y, f F y z)]
  apply sum_congr rfl
  intro e he
  rw [(ideal_member s x he).1,erase_insert (ideal_member s x he).2.1]

omit [NeZero N] in
theorem short (U : Finset (ZMod N)) (hu : U.card ≤ 2) (f : ZMod N → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    (∑ y ∈ U, ∑ z ∈ U.erase y, f z) ≤ ∑ z ∈ U, f z := by
  rw [pair_count U (fun _ z => f z)]
  apply sum_le_sum
  intro z hz
  rw [sum_const,nsmul_eq_mul]
  have h : (U.erase z).card ≤ 1 := by rw [card_erase_of_mem hz];omega
  exact mul_le_of_le_one_left (hf z) (by exact_mod_cast h)

theorem wedge_bound (hd : 0 < d) (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ)
    (hf : ∀ F x y, 0 ≤ f F x y) :
    wedge s d C m f ≤ foldArc s (fun x F y => mass d C m F * f F x y) := by
  rw [wedge_fold,← reverse]
  unfold foldArc
  apply sum_le_sum
  intro x hx
  rw [through_weight (C := C) (m := m) (d := d) hx
    (fun F y => ∑ z ∈ (F.erase y).erase x, f F x z),
    through_weight (C := C) (m := m) (d := d) hx (fun F y => f F x y)]
  apply sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg hd _ _ _)
  have he' := ideal_member s x he
  have hcard := he'.2.2.2.2
  have hq (y : ZMod N) : ((insert x e.2).erase y).erase x = e.2.erase y := by
    rw [erase_right_comm,erase_insert he'.2.1]
  simp only [hq]
  exact short e.2 (by omega) _ (hf _ x)

def relative (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  wedge s d C m (fun F y z => bundle s d C m k y F z ∅)

theorem relative_bound (hd : 0 < d) : relative s d C m k ≤ returns s d C m (k+1) := by
  apply le_trans (wedge_bound hd _ (fun _ _ _ => bundle_pos hd))
  rw [← reverse]
  unfold foldArc returns
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (ordinarySet s)) (fun _ _ _ => bundle_pos hd))
  apply sum_le_sum
  intro x hx
  rw [bundle_row hx,through_weight (C := C) (m := m) (d := d) hx
    (fun F y => bundle s d C m k y F x ∅)]
  apply sum_le_sum
  intro e he
  have hn : ∅ ≠ insert x e.2 := Ne.symm (insert_ne_empty _ _)
  simp only [ne_eq,hn,not_false_eq_true,ite_true,branch,continuation,(ideal_member s x he).1]
  apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg hd _ _ _)
  exact le_add_of_nonneg_left (by unfold mark;split <;> norm_num)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def between (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (P : Finset (ZMod N)) (x y : ZMod N) :=
  ∑ z, bundle s d C m (k+1) x P z ∅ * bundle s d C m (k+1) y P z ∅

def bridge (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  wedge s d C m (between s d C m k)

omit [NeZero m] in
theorem between_pos (hd : 0 < d) (P : Finset (ZMod N)) (x y : ZMod N) :
    0 ≤ between s d C m k P x y :=
  sum_nonneg fun _ _ => mul_nonneg (bundle_pos hd) (bundle_pos hd)

theorem bridge_bound (hd : 0 < d) :
    bridge s d C m k ≤ ((k+1:ℕ):ℝ)*((k+1+1:ℕ):ℝ)*returns s d C m (k+1+(k+1)+1) := by
  apply le_trans (wedge_bound hd _ (between_pos hd))
  unfold between returns
  simp only [mul_sum]
  rw [pull s univ (fun z x F y => mass d C m F *
    (bundle s d C m (k+1) x F z ∅ * bundle s d C m (k+1) y F z ∅))]
  apply sum_le_sum
  intro z _
  apply le_trans _ (first_joins hd (k+1) (k+1))
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro F hf
  dsimp only
  rw [full_mark (through_pos hf),mul_comm (bundle s d C m (k+1) x F z ∅),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bundle_pos hd)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (by unfold mark;split <;> norm_num)) (mass_pos hd _)

def own (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x, pathWeight d C m e *
    ∑ y ∈ e.2, continuation s d C m k y e

omit [NeZero m] in
theorem continue_pos (hd : 0 < d) : 0 ≤ continuation s d C m k y e :=
  sum_nonneg fun _ _ => bundle_pos hd

omit [NeZero m] in
theorem own_nonneg (hd : 0 < d) : 0 ≤ own s d C m k x :=
  sum_nonneg fun _ _ => mul_nonneg (pathWeight_nonneg hd _ _ _) (sum_nonneg fun _ _ => continue_pos hd)

theorem same_row (hd : 0 < d) (he : e ∈ idealHost s ∅ x) :
    (∑ y ∈ e.2, continuation s d C m k y e) ≤
      (∑ y ∈ e.2, bundle s d C m k y ∅ y ∅) +
      ∑ y ∈ e.2, ∑ z ∈ e.2.erase y, bundle s d C m k y (insert e.1 e.2) z ∅ := by
  unfold continuation
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [← add_sum_erase _ _ hy]
  exact add_le_add (remove_parent hd ((ideal_member s x he).2.2.2.1 hy)) le_rfl

theorem own_bound (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    (∑ x ∈ ordinarySet s, own s d C m k x) ≤ A*returns s d C m k + returns s d C m (k+1) := by
  have h := move (m := m) hd C hh (fun y => bundle s d C m k y ∅ y ∅) (fun _ => bundle_pos hd)
  have ht := h.trans ((mul_le_mul_of_nonneg_right ha
    (sum_nonneg fun _ _ => bundle_pos hd)).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ (ordinarySet s))
        (fun _ _ _ => bundle_pos hd)) hp))
  apply le_trans _ (add_le_add ht (relative_bound hd))
  unfold total send relative wedge own
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (same_row hd he) (pathWeight_nonneg hd _ _ _)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

theorem refined (hd : 0 < d) (hx : x ∈ ordinarySet s)
    (S : Finset (Event (ZMod N))) (hs : S ⊆ idealHost s ∅ x)
    (hex : ∀ e ∈ S, P ≠ insert e.1 e.2) :
    (∑ e ∈ S, branch s d C m k y e) ≤ bundle s d C m (k+1) x P y ∅ := by
  rw [bundle_row hx,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.mpr ⟨hs he,hex e he⟩)
    (fun _ _ _ => branch_nonneg hd)

theorem split_limit (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s)
    (he : e ∈ rows s T P) :
    (∑ f ∈ (rows s T P).erase e, branch s d C m k y f) ≤
      bundle s d C m (k+1) e.1 (insert e.1 e.2) y ∅ +
      ∑ z ∈ T.erase e.1, bundle s d C m (k+1) z P y ∅ := by
  let S := (rows s T P).erase e
  have hr : ∀ f ∈ S, f.1 ∈ T := fun f hf => (row_ideal hs f (mem_erase.mp hf).2).1
  have hu : ∀ z, (S.filter (fun f => f.1=z)) ⊆ idealHost s ∅ z := by
    intro z f hf
    obtain ⟨hf',heq⟩ := mem_filter.mp hf
    rw [← heq]
    exact (row_ideal hs f (mem_erase.mp hf').2).2
  obtain ⟨ha,hb⟩ := row_ideal hs _ he
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr,← add_sum_erase _ _ ha]
  apply add_le_add
  · apply refined hd (ht ha) _ (hu e.1)
    intro f hf h
    exact (mem_erase.mp (mem_filter.mp hf).1).1
      (ideal_injective s e.1 f e (hu e.1 hf) hb h.symm)
  apply sum_le_sum
  intro z hz
  apply refined hd (ht (mem_erase.mp hz).2) _ (hu z)
  intro f hf
  exact Ne.symm (mem_filter.mp (mem_erase.mp (mem_filter.mp hf).1).2).2

def across (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (T P : Finset (ZMod N)) (y : ZMod N) :=
  ∑ x ∈ T, bundle s d C m (k+1) x P y ∅ *
    ∑ z ∈ T.erase x, bundle s d C m (k+1) z P y ∅

theorem split_at (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    (∑ e ∈ rows s T P, branch s d C m k y e *
      ∑ f ∈ (rows s T P).erase e, branch s d C m k y f) ≤
      (∑ x ∈ T, localFork s d C m k x y) + across s d C m k T P y := by
  apply (sum_le_sum (s := rows s T P) (fun e he => mul_le_mul_of_nonneg_left
    (split_limit (m := m) (C := C) (k := k) (y := y) hd hs ht he)
    (branch_nonneg (s := s) (k := k) (y := y) (m := m) (C := C) (e := e) hd))).trans
  simp only [mul_add,sum_add_distrib]
  have hr : ∀ f ∈ rows s T P, f.1 ∈ T := fun f hf => (row_ideal hs f hf).1
  have hu : ∀ z, ((rows s T P).filter (fun f => f.1=z)) ⊆ idealHost s ∅ z := by
    intro z f hf
    obtain ⟨hf',heq⟩ := mem_filter.mp hf
    rw [← heq]
    exact (row_ideal hs f hf').2
  apply add_le_add
  · rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
    apply sum_le_sum
    intro x _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hu x)
      (f := fun e => branch s d C m k y e * bundle s d C m (k+1) x (insert e.1 e.2) y ∅)
      (fun _ _ _ => mul_nonneg (branch_nonneg hd) (bundle_pos hd)))
    apply sum_le_sum
    intro e he
    rw [(mem_filter.mp he).2]
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (refined (P := P) (k := k) (C := C) (y := y) (m := m) hd (ht hx) _ (hu x)
      (fun _ h => Ne.symm (mem_filter.mp (mem_filter.mp h).1).2))
    (sum_nonneg fun _ _ => bundle_pos hd))
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [(mem_filter.mp he).2]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def premium (d : ℝ) := (1+d)^3*d^4

theorem premium_sq (hd : 1 ≤ d) : d^2 ≤ premium d := by
  unfold premium
  apply le_trans _ (le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ d) _)
    (one_le_pow₀ (by linarith)))
  exact pow_le_pow_right₀ hd (by decide)

theorem arm_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    arm s d C m k e y ≤ premium d *
      (pathWeight d C m e * continuation s d C m k y e) := by
  have hp : 0 < d := by linarith
  unfold arm
  apply (mul_le_mul_of_nonneg_left
    (path_bound (y := y) (P := insert e.1 e.2) (m := m) hd hl hc k
      (ideal_member _ _ he).2.2.2.1) (by positivity : 0 ≤ (1+d)^3)).trans
  have hm := raw_bound (m := m) hd hl hc he
  have h := le_mul_of_one_le_left (by positivity : 0 ≤ d^2) hm
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (continue_pos (s := s) (m := m) (C := C) (e := e)
      (k := k) (y := y) hp)) (by positivity : 0 ≤ (1+d)^3)
  unfold premium continuation at *
  exact hu.trans (le_of_eq (by ring))

theorem arm_branch (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    arm s d C m k e y ≤ premium d * branch s d C m k y e := by
  have hp : 0 < d := by linarith
  apply (arm_bound hd hl hc he).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by unfold mark;split <;> norm_num))
    (pathWeight_nonneg hp _ _ _)) (by unfold premium;positivity)

theorem mark_branch (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    mark (y ∈ e.2) ≤ premium d * branch s d C m k y e := by
  have hp : 0 < d := by linarith
  have hw := (raw_bound (m := m) hd hl hc he).trans
    (mul_le_mul_of_nonneg_right (premium_sq hd) (pathWeight_nonneg hp _ _ e))
  unfold branch
  rw [← mul_assoc]
  exact (le_mul_of_one_le_left (by unfold mark;split <;> norm_num) hw).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (continue_pos hp)) (by linarith))

def product (S : Finset (Event (ZMod N))) (f : Event (ZMod N) → ℝ) :=
  ∑ e ∈ S, f e * ∑ a ∈ S.erase e, f a

omit [NeZero N] in
theorem product_bound {S : Finset (Event (ZMod N))} {f g b : Event (ZMod N) → ℝ} {U : ℝ}
    (hf : ∀ e ∈ S, 0 ≤ f e) (hg : ∀ e ∈ S, 0 ≤ g e)
    (h1 : ∀ e ∈ S, f e ≤ U*b e) (h2 : ∀ e ∈ S, g e ≤ U*b e) :
    (∑ e ∈ S, f e * ∑ a ∈ S.erase e, g a) ≤ U^2*product S b := by
  unfold product
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have hm := sum_le_sum (s := S.erase e) (fun a ha => h2 a (mem_erase.mp ha).2)
  apply (mul_le_mul (h1 e he) hm (sum_nonneg (fun a ha => hg a (mem_erase.mp ha).2))
    ((hf e he).trans (h1 e he))).trans
  rw [← mul_sum]
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def atName (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (T P : Finset (ZMod N)) (y : ZMod N) :=
  product (rows s T P) (fun e => arm s d C m k e y) +
  (if y ∈ slots s T P then ∑ e ∈ rows s T P, arm s d C m k e y else 0)

omit [NeZero m] in
theorem junction_eq : junction s d C m k T P = ∑ y, atName s d C m k T P y := by
  simp only [junction,atName,product,forkTerm]
  have he : univ.filter (fun y => y ∈ slots s T P) = (slots s T P).toFinset := by ext;simp
  rw [sum_add_distrib,← sum_filter,he,sum_comm]

omit [NeZero m] in
theorem split_slot (hd : 0 < d) :
    (if y ∈ slots s T P then ∑ e ∈ rows s T P, arm s d C m k e y else 0) ≤
    (∑ e ∈ rows s T P, arm s d C m k e y * ∑ a ∈ (rows s T P).erase e, mark (y ∈ a.2)) +
    ∑ e ∈ rows s T P, mark (y ∈ e.2)*arm s d C m k e y := by
  have hp : ∀ e : Event (ZMod N), 0 ≤ mark (y ∈ e.2) :=
    fun e => by unfold mark;split <;> norm_num
  rw [← sum_add_distrib]
  split
  next hy =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hy
    have hs : a ∈ rows s T P := mem_toList.mp ha
    have ht : y ∈ a.2 := mem_toList.mp h
    have hm := single_le_sum (s := rows s T P) (fun e _ => hp e) hs
    rw [show mark (y ∈ a.2) = 1 by simp [mark,ht]] at hm
    apply sum_le_sum
    intro e he
    rw [mul_comm (mark _),← mul_add,add_comm (∑ _ ∈ _, _),add_sum_erase _ (fun a : Event (ZMod N) => mark (y ∈ a.2)) he]
    exact le_mul_of_one_le_right (arm_positive hd _ _) hm
  exact sum_nonneg fun e _ => add_nonneg
    (mul_nonneg (arm_positive hd _ _) (sum_nonneg fun a _ => hp a))
    (mul_nonneg (hp e) (arm_positive hd _ _))

theorem atName_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    atName s d C m k T P y ≤ 2*(premium d)^2 *
      ((∑ x ∈ T, localFork s d C m k x y) + across s d C m k T P y) +
    premium d * ∑ e ∈ rows s T P, mark (y ∈ e.2) *
      (pathWeight d C m e * continuation s d C m k y e) := by
  have hp : 0 < d := by linarith
  have hu : 0 ≤ premium d := by unfold premium;positivity
  let S := rows s T P
  let f := fun e => arm s d C m k e y
  let g := fun e : Event (ZMod N) => mark (y ∈ e.2)
  let b := branch s d C m k y
  have hf : ∀ e ∈ S, 0 ≤ f e := fun _ _ => arm_positive hp _ _
  have hg : ∀ e ∈ S, 0 ≤ g e := fun e _ => by unfold g mark;split <;> norm_num
  have h1 : ∀ e ∈ S, f e ≤ premium d*b e :=
    fun e he => arm_branch hd hl hc (row_ideal hs e he).2
  have h2 : ∀ e ∈ S, g e ≤ premium d*b e :=
    fun e he => mark_branch hd hl hc (row_ideal hs e he).2
  apply (add_le_add (product_bound hf hf h1 h1) (split_slot hp)).trans
  rw [← add_assoc]
  apply add_le_add
  · apply (add_le_add le_rfl (product_bound hf hg h1 h2)).trans
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (split_at hp hs ht) (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm (premium d)]
  exact mul_le_mul_of_nonneg_left (arm_bound hd hl hc (row_ideal hs e he).2) (hg e he)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

omit [NeZero m] in
theorem same_sum (hd : 0 < d) (hs : SafeRows s T) :
    (∑ y, ∑ e ∈ rows s T P, mark (y ∈ e.2) *
      (pathWeight d C m e * continuation s d C m k y e)) ≤ ∑ x ∈ T, own s d C m k x := by
  rw [sum_comm]
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e h => (row_ideal hs e h).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro x _
  have hu : (rows s T P).filter (fun e => e.1=x) ⊆ idealHost s ∅ x := by
    intro e he
    obtain ⟨h,hx⟩ := mem_filter.mp he
    rw [← hx]
    exact (row_ideal hs e h).2
  unfold own
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun e _ _ =>
    mul_nonneg (pathWeight_nonneg hd _ _ e) (sum_nonneg fun _ _ => continue_pos hd)))
  apply sum_le_sum
  intro e _
  apply le_of_eq
  rw [mul_sum]
  symm
  apply sum_subset_zero_on_sdiff (subset_univ e.2)
  · intro y hy
    simp [mark,(mem_sdiff.mp hy).2]
  intro y hy
  simp [mark,hy]

def spread (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (T P : Finset (ZMod N)) :=
  ∑ x ∈ T, ∑ z ∈ T.erase x, between s d C m k P x z

omit [NeZero m] in
theorem across_sum :
    (∑ y, across s d C m k T P y) = spread s d C m k T P := by
  unfold spread across between
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [sum_comm]

def direct (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) :=
  2*(premium d)^2 * (∑ y, localFork s d C m k x y) + premium d * own s d C m k x

omit [NeZero m] in
theorem direct_nonneg (hd : 0 < d) (x : ZMod N) : 0 ≤ direct s d C m k x :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => localFork_nonneg hd))
    (mul_nonneg (by unfold premium;positivity) (own_nonneg hd))

theorem junction_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    junction s d C m k T P ≤ 2*(premium d)^2 * spread s d C m k T P +
      ∑ x ∈ T, direct s d C m k x := by
  have hp : 0 < d := by linarith
  rw [junction_eq]
  apply (sum_le_sum (s := univ) fun y _ => atName_bound
    (m := m) (k := k) (P := P) (y := y) hd hl hc hs ht).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,across_sum,sum_comm]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (same_sum hp hs)
    (by unfold premium;positivity))).trans
  simp only [direct,sum_add_distrib,← mul_sum]
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def masked (s : Finset (ZMod N)) (T P : Finset (ZMod N)) :=
  if safeMask s T P then (0:ℝ) else 1

def masks (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) :=
  (∑ x ∈ available s, masked s {x} ∅) + total s d C m (masked s)

theorem fault_all (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (ht : T ⊆ ordinarySet s) :
    fault s d C m k T P ≤ masked s T P +
      (2*(premium d)^2 * spread s d C m k T P + ∑ x ∈ T, direct s d C m k x) := by
  unfold fault masked
  have hp : 0 < d := by linarith
  split
  next hh =>
    rw [zero_add]
    exact junction_bound hd hl hc (of_decide_eq_true hh :
      SafeRows s T ∧ (slots s T P).Nodup ∧ ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P).1 ht
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => between_pos hp _ _ _))
    (sum_nonneg fun _ _ => direct_nonneg hp _))

theorem root_faults (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C) :
    (∑ x ∈ available s, fault s d C m k {x} ∅) ≤
      (∑ x ∈ available s, masked s {x} ∅) + ∑ x ∈ ordinarySet s, direct s d C m k x := by
  have he : (available s).filter (fun x => x ∈ ordinarySet s) = ordinarySet s := by
    ext u
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  rw [← he, sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases hv : x ∈ ordinarySet s
  · simpa [spread,hv] using fault_all (P := ∅) (m := m) (k := k) hd hl hc (singleton_subset_iff.mpr hv)
  have ha : safeMask s {x} ∅ = false := by
    by_contra! hh
    have he' : safeMask s {x} ∅ = true := by cases h : safeMask s {x} ∅ <;> simp_all
    have hr := (of_decide_eq_true he' : SafeRows s {x} ∧ (slots s {x} ∅).Nodup ∧
      ∀ y ∈ slots s {x} ∅, y ∉ ({x}:Finset _) ∧ y ∉ (∅:Finset _)).1 x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hr.1.1,hr.1.2.1⟩)
  simp [fault,masked,ha,hv]

theorem internal_faults (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) :
    total s d C m (fault s d C m k) ≤ total s d C m (masked s) +
      (2*(premium d)^2 * bridge s d C m k + A * ∑ x ∈ ordinarySet s, direct s d C m k x) := by
  have hp : 0 < d := by linarith
  have hf : ∀ y, 0 ≤ direct s d C m k y := direct_nonneg hp
  have he := (move hp C hh _ hf).trans (mul_le_mul_of_nonneg_right ha
    (sum_nonneg (fun i _ => hf i)))
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl he))
  unfold total send bridge wedge
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro e he
  have h := fault_all (P := insert e.1 e.2) (m := m) (k := k) hd hl hc
    (ideal_member _ _ he).2.2.2.1
  apply (mul_le_mul_of_nonneg_left h (pathWeight_nonneg hp _ _ _)).trans
  simp only [spread,mul_add,mul_sum]
  exact le_of_eq (by simp only [mul_left_comm,sum_add_distrib])

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def lengthCap (k : ℕ) := k+1+(k+1)+1
def countCap (k : ℕ) := ((k+1:ℕ):ℝ)*((k+1+1:ℕ):ℝ)
def directFactor (d A : ℝ) (k : ℕ) := 2*(premium d)^2*countCap k + premium d*(A+1)
def collisionFactor (d A : ℝ) (k : ℕ) :=
  (1+A)*directFactor d A k + 2*(premium d)^2*countCap k + d^2

omit [NeZero m] in
theorem returns_nonneg (hd : 0 < d) : 0 ≤ returns s d C m k :=
  sum_nonneg fun _ _ => bundle_pos hd

omit [NeZero m] in
theorem returns_mono (hd : 0 < d) (h : k ≤ j) :
    returns s d C m k ≤ returns s d C m j := sum_le_sum fun _ _ => bundle_mono hd h

theorem direct_bound (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    (∑ x ∈ ordinarySet s, direct s d C m k x) ≤ directFactor d A k * returns s d C m (lengthCap k) := by
  have hu : 0 ≤ premium d := by unfold premium;positivity
  have hm := returns_nonneg (s := s) (C := C) (m := m) (k := k+1+k+1) hd
  have h : ((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ) ≤ countCap k := by
    unfold countCap
    gcongr
    omega
  have h1 := (localFork_bound (s := s) (C := C) (m := m) (k := k) hd).trans
    (mul_le_mul h (returns_mono hd (show k+1+k+1 ≤ lengthCap k by unfold lengthCap;omega))
      hm (by unfold countCap;positivity))
  have h2 := (own_bound (k := k) hd hh ha hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left (returns_mono hd
      (show k ≤ lengthCap k by unfold lengthCap;omega)) hp)
      (returns_mono hd (show k+1 ≤ lengthCap k by unfold lengthCap;omega)))
  unfold direct
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(premium d)^2))
    (mul_le_mul_of_nonneg_left h2 hu)).trans
  unfold directFactor
  exact le_of_eq (by ring)

theorem root_paths (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C) :
    (∑ x ∈ available s, pathSum s d C m (some x) k {x} ∅) ≤
      d^2*returns s d C m (lengthCap k) := by
  have hp : 0 < d := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (returns_mono hp
    (show k ≤ lengthCap k by unfold lengthCap;omega)) (sq_nonneg _))
  unfold returns
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (available s))
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (bundle_pos hp)))
  apply sum_le_sum
  intro x hx
  by_cases hv : x ∈ ordinarySet s
  · simpa only [sum_singleton] using path_bound (P := ∅) (y := x) (m := m) hd hl hc k
      (singleton_subset_iff.mpr hv)
  have ha : safeMask s {x} ∅ = false := by
    by_contra! hh
    have he : safeMask s {x} ∅ = true := by cases h : safeMask s {x} ∅ <;> simp_all
    have hr := (of_decide_eq_true he : SafeRows s {x} ∧ (slots s {x} ∅).Nodup ∧
      ∀ y ∈ slots s {x} ∅, y ∉ ({x}:Finset _) ∧ y ∉ (∅:Finset _)).1 x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hr.1.1,hr.1.2.1⟩)
  have he : pathSum s d C m (some x) k {x} ∅ = 0 := by cases k <;> simp [pathSum,ha,blockedRequest]
  rw [he]
  exact mul_nonneg (sq_nonneg _) (bundle_pos hp)

theorem local_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    localCost s d C m k ≤ masks s d C m + collisionFactor d A k * returns s d C m (lengthCap k) := by
  have hd' : 0 < d := by linarith
  have hu := direct_bound (k := k) hd' hh ha hp
  have hv := (internal_faults (k := k) hd hl hc hh ha).trans
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (bridge_bound hd') (by positivity))
      (mul_le_mul_of_nonneg_left hu hp)))
  have hr := (root_faults hd hl hc).trans (add_le_add le_rfl hu)
  apply (add_le_add (add_le_add hr hv) (root_paths hd hl hc)).trans
  unfold masks collisionFactor countCap lengthCap
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

open Auxiliary Witness
variable {w : ℕ} {δ p z price : ℝ} {U : Config}

def residual (s : Finset (ZMod N)) (d C A : ℝ) (m k : ℕ) :=
  masks s d C m + collisionFactor d A k * returns s d C m (lengthCap k)

theorem certified (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    localCost s d C m k ≤ residual s d C (S.power+1) m k := by
  let F := S.F.host hs.1 hs.2.1
  have hd := F.positive
  have he : 0 ≤ S.F.E := by
    obtain ⟨v,hv⟩ := F.nonempty
    exact (Nat.cast_nonneg _).trans (F.degrees v hv).1
  have ht := S.F.cap
  have hβ := beta_nonneg hd m
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d :=
    by simpa only [← S.cost] using S.width
  have ha : rowCap d C S.F.E S.F.D m ≤ ((S.power:ℝ)+1) := by
    unfold rowCap
    rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
      (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
    rw [div_le_iff₀ hd]
    nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]
  have hr : 0 ≤ S.F.rad := by
    have := S.F.error
    have := S.F.horizon
    unfold EndScale.rad
    positivity
  have hc : 1 ≤ C := by
    have h1 : 1 ≤ exp (2+S.F.rad) := one_le_exp (by linarith)
    linarith [S.cost]
  have h1 := S.horizon
  exact local_bound (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)])
    (by linarith) hc (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha (by positivity)

theorem transfer_budget (S : FinalScale N j w m k U p d b δ C price z)
    (h : multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => residual s d C (S.power+1) m k) j 0 ∅ ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => localCost s d C m k) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  apply restricted_last
  intro t ht
  rw [zero_add] at ht
  exact certified S ht

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_walks
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      restricted ((U k).guarded (2*(k+1)))
        (fun s => Walk.residual s (d k) (C k) (S.power+1) (M k) (depth k))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_local_charges r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,Walk.transfer_budget S hs⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {z : ZMod N}

theorem force_edge (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) (hf : F ∈ through s x y)
    (hp : P ≠ F) (k : ℕ) (z : ZMod N) :
    kernel s d C m k y F z ∅ ≤ d^2 * kernel s d C m (k+1) x P z ∅ := by
  have hp' : 0 < d := by linarith
  obtain ⟨e,he,_,hr⟩ := from_via hx hy hf
  have hh : 1 ≤ d^2*mass d C m F := by rw [← hr,mass_eq he];exact raw_bound hd hl hc he
  let f := fun u B => if P ≠ B then mass d C m B * kernel s d C m k u B z ∅ else 0
  have hn : ∀ u B, 0 ≤ f u B := by
    intro u B
    unfold f
    split
    · exact mul_nonneg (mass_pos hp' _) (positive hp' _ _ _ _ _)
    exact le_rfl
  have hs := (single_le_sum (f := f y) (fun _ _ => hn y _) hf).trans
    (single_le_sum (f := fun u => ∑ B ∈ through s x u, f u B)
      (fun u _ => sum_nonneg fun _ _ => hn u _) hy)
  rw [advance hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hv : f y F = mass d C m F * kernel s d C m k y F z ∅ := by simp [f,hp]
  rw [hv,← mul_assoc]
  exact le_mul_of_one_le_left (positive hp' _ _ _ _ _) hh

omit [NeZero m] in
theorem singleton_step (hd : 0 < d) {i : ℕ} (hi : i < k) :
    kernel s d C m (i+1) x P y Q ≤ bundle s d C m k x P y Q :=
  single_le_sum (f := fun a => kernel s d C m (a+1) x P y Q)
    (fun _ _ => positive hd _ _ _ _ _) (mem_range.mpr hi)

theorem digon (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s)
    (hf : F ∈ through s x y) (hp : P ∈ through s x y) (hn : F ≠ P) :
    1 ≤ d^6 * bundle s d C m 3 x ∅ x ∅ := by
  have hd' : 0 < d := by linarith
  have h1 := force_edge (m := m) hd hl hc hx hy hf (Ne.symm (through_pos hf)) 1 x
  rw [through_comm] at hp
  have h2 := force_edge (m := m) hd hl hc hy hx hp hn 0 x
  have hz : kernel s d C m 0 x P x ∅ = 1 := by simp [kernel,through_pos hp]
  rw [hz] at h2
  apply (h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))).trans
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hd (by decide : 2+2 ≤ 6))
    (singleton_step hd' (by decide : 1 < 3)) (positive hd' _ _ _ _ _) (by positivity)

theorem triangle (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) (hz : z ∈ ordinarySet s)
    (hf : F ∈ through s x y) (hp : P ∈ through s y z) (hq : Q ∈ through s x z)
    (hn : F ≠ P) (hn' : P ≠ Q) : 1 ≤ d^6 * bundle s d C m 3 x ∅ x ∅ := by
  have hd' : 0 < d := by linarith
  have h1 := force_edge (m := m) hd hl hc hx hy hf (Ne.symm (through_pos hf)) 2 x
  have h2 := force_edge (m := m) hd hl hc hy hz hp hn 1 x
  rw [through_comm] at hq
  have h3 := force_edge (m := m) hd hl hc hz hx hq hn' 0 x
  have h0 : kernel s d C m 0 x Q x ∅ = 1 := by simp [kernel,through_pos hq]
  rw [h0] at h3
  apply (h3.trans (mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) (sq_nonneg _))).trans
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_left (singleton_step hd' (by decide : 2 < 3)) (by positivity)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {z : ZMod N} {T : Finset (ZMod N)}

theorem reroot (hz : z ∈ ordinarySet s) (he : e ∈ idealHost s ∅ z)
    (hx : x ∈ e.2) (hy : y ∈ insert z e.2) (hn : x ≠ y) :
    insert z e.2 ∈ through s x y := by
  rcases mem_insert.mp hy with rfl|hy
  · rw [through_comm]
    exact via he hx
  have hv := via he hx
  obtain ⟨_,_,⟨_,hh⟩|⟨u,hu,hh⟩⟩ := mem_filter.mp hv
  · have h : y ∈ ({z,x}:Finset _) := hh ▸ mem_insert_of_mem hy
    have hne : y ≠ z := fun ht => (ideal_member _ _ he).2.1 (ht ▸ hy)
    simp [hne,Ne.symm hn] at h
  have hy' : y ∈ ({z,x,u}:Finset _) := hh ▸ mem_insert_of_mem hy
  have hne : y ≠ z := fun ht => (ideal_member _ _ he).2.1 (ht ▸ hy)
  simp [hne,Ne.symm hn] at hy'
  subst u
  obtain ⟨_,hzx,hzy,hxy,ht⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_univ _,hn,Or.inr ⟨z,
    mem_filter.mpr ⟨hz,hxy,Ne.symm hzx,Ne.symm hzy,?_⟩,?_⟩⟩
  · unfold Triple at *
    rw [add_comm x z,add_comm y z]
    tauto
  rw [hh]
  ext a
  simp only [mem_insert,mem_singleton]
  tauto

structure Context (s T P : Finset (ZMod N)) : Prop where
  openSet : T ⊆ ordinarySet s
  parent : ∀ x ∈ T, ∀ y ∈ P ∪ T, x ≠ y → P ∈ through s x y ∧ y ∈ ordinarySet s


theorem root (hx : x ∈ ordinarySet s) : Context s {x} ∅ := by
  refine ⟨singleton_subset_iff.mpr hx,?_⟩
  simp

theorem child (hz : z ∈ ordinarySet s) (he : e ∈ idealHost s ∅ z) :
    Context s e.2 (insert e.1 e.2) := by
  have hh := ideal_member s z he
  rw [hh.1]
  refine ⟨hh.2.2.2.1,?_⟩
  intro x hx y hy hn
  have ht : y ∈ insert z e.2 := (mem_union.mp hy).elim id mem_insert_of_mem
  exact ⟨reroot hz he hx ht hn,(mem_insert.mp ht).elim (fun h => h.symm ▸ hz) (fun hy => hh.2.2.2.1 hy)⟩

theorem distinct (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1)
    (he : e ∈ rows s T P) (hy : y ∈ e.2) : y ∉ P ∪ T := by
  intro hh
  obtain ⟨hx,hi⟩ := row_ideal hs e he
  have hn : e.1 ≠ y := fun h => (ideal_member _ _ hi).2.1 (h.symm ▸ hy)
  obtain ⟨hp,ha⟩ := H.parent e.1 hx y hh hn
  exact not_lt.mpr (digon hd hl hc (H.openSet hx) ha (via hi hy) hp (mem_filter.mp he).2)
    (hu _ hx)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)} {f : Event (ZMod N)}

theorem separated (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1)
    (he : e ∈ rows s T P) (hf : f ∈ rows s T P) (hn : e ≠ f)
    (hy : y ∈ e.2) (hy' : y ∈ f.2) : False := by
  obtain ⟨hx,h1⟩ := row_ideal hs e he
  obtain ⟨hz,h2⟩ := row_ideal hs f hf
  have hv := (ideal_member _ _ h1).2.2.2.1 hy
  have h3 := via h1 hy
  have h4 := via h2 hy'
  by_cases heq : e.1 = f.1
  · have hh : insert e.1 e.2 ≠ insert f.1 f.2 :=
      fun h => hn (ideal_injective s e.1 e f h1 (by rw [heq];exact h2) h)
    rw [← heq] at h4 hh
    exact not_lt.mpr (digon hd hl hc (H.openSet hx) hv h3 h4 hh) (hu _ hx)
  have hn' : insert e.1 e.2 ≠ insert f.1 f.2 := by
    intro hh
    have hm : f.1 ∈ insert e.1 e.2 := by rw [hh];exact mem_insert_self _ _
    exact distinct hd hl hc H hs hu he ((mem_insert.mp hm).resolve_left (Ne.symm heq))
      (mem_union_right _ hz)
  rw [through_comm] at h4
  exact not_lt.mpr (triangle hd hl hc (H.openSet hx) hv (H.openSet hz) h3 h4
    (H.parent _ hx _ (mem_union_right _ hz) heq).1 hn' (mem_filter.mp hf).2) (hu _ hx)

omit [NeZero N] in
theorem rows_pairwise (L : List (Event (ZMod N))) (hl : L.Nodup)
    (h : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → ∀ y ∈ e.2, y ∉ f.2) :
    (L.flatMap (fun e => e.2.toList)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => nodup_toList _,?_⟩
  induction L with
  | nil => exact List.Pairwise.nil
  | cons e L ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    refine List.pairwise_cons.mpr ⟨?_,ih ht ?_⟩
    · intro f hf y hy h'
      exact h e (by simp) f (List.mem_cons_of_mem _ hf)
        (fun he => hn (he.symm ▸ hf)) y (mem_toList.mp hy) (mem_toList.mp h')
    exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

theorem passing (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) (hs : SafeRows s T)
    (hu : ∀ x ∈ T, d^6 * bundle s d C m 3 x ∅ x ∅ < 1) :
    safeMask s T P = true := by
  apply decide_eq_true
  refine ⟨hs,?_,?_⟩
  · apply rows_pairwise (rows s T P).toList (nodup_toList _)
    exact fun _ he _ hf hn _ hy =>
      separated hd hl hc H hs hu (mem_toList.mp he) (mem_toList.mp hf) hn hy
  intro y hy
  obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hy
  have hh := distinct hd hl hc H hs hu (mem_toList.mp he) (mem_toList.mp hf)
  exact ⟨fun ht => hh (mem_union_right _ ht),fun ht => hh (mem_union_left _ ht)⟩

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def bad (s : Finset (ZMod N)) (x : ZMod N) := mark (¬ SafeRows s {x})

def localBad (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (x : ZMod N) :=
  bad s x + d^6*bundle s d C m 3 x ∅ x ∅

def badRows (s : Finset (ZMod N)) := ∑ x ∈ available s, bad s x

theorem bad_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ bad s x := by
  unfold bad mark;split <;> norm_num

omit [NeZero m] in
theorem local_pos (hd : 0 < d) (x : ZMod N) : 0 ≤ localBad s d C m x :=
  add_nonneg (bad_pos _ _) (mul_nonneg (by positivity) (bundle_pos hd))

omit [NeZero m] in
theorem local_safe (hd : 0 < d) (hu : localBad s d C m x < 1) : SafeRows s {x} := by
  by_contra hn
  have ht := le_add_of_nonneg_right (a := bad s x) (mul_nonneg (by positivity : 0 ≤ d^6)
    (bundle_pos (s := s) (C := C) (m := m) (k := 3) (x := x) (y := x)
      (P := ∅) (Q := ∅) hd))
  have he : bad s x = 1 := by simp [bad,mark,hn]
  exact not_lt.mpr (he.ge.trans ht) hu

theorem bound_mask (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (H : Context s T P) : masked s T P ≤ ∑ x ∈ T, localBad s d C m x := by
  have hp : 0 < d := by linarith
  by_cases hn : 1 ≤ ∑ x ∈ T, localBad s d C m x
  · exact le_trans (by unfold masked;split <;> norm_num) hn
  have hr : ∀ x ∈ T, localBad s d C m x < 1 :=
    fun x hx => lt_of_le_of_lt (single_le_sum (fun y _ => local_pos hp y) hx) (lt_of_not_ge hn)
  have hs : SafeRows s T := fun x hx => local_safe hp (hr x hx) x (mem_singleton_self _)
  have hu : ∀ x ∈ T, d^6*bundle s d C m 3 x ∅ x ∅ < 1 := fun x hx =>
    lt_of_le_of_lt (le_add_of_nonneg_left (bad_pos s x)) (hr x hx)
  rw [masked,passing hd hl hc H hs hu]
  simpa using sum_nonneg (s := T) (fun x _ => local_pos (s := s) (C := C) (m := m) hp x)

theorem root_mask (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hx : x ∈ available s) : masked s {x} ∅ ≤ localBad s d C m x := by
  by_cases hv : x ∈ ordinarySet s
  · simpa using bound_mask (m := m) hd hl hc (root hv)
  have hp : 0 < d := by linarith
  have he : 1 ≤ localBad s d C m x := by
    by_contra! hu
    have hh := (local_safe hp hu) x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hh.1.1,hh.1.2.1⟩)
  exact le_trans (by unfold masked;split <;> norm_num) he

theorem mask_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    masks s d C m ≤ (1+A)*(badRows s + d^6*returns s d C m 3) := by
  have hd' : 0 < d := by linarith
  have hf : ∀ x, 0 ≤ localBad s d C m x := local_pos hd'
  have ht := (move hd' C hh _ hf).trans
    (mul_le_mul ha (sum_le_sum_of_subset_of_nonneg
      (show ordinarySet s ⊆ available s from filter_subset _ _) (fun x _ _ => hf x))
      (sum_nonneg fun x _ => hf x) hp)
  have he : total s d C m (masked s) ≤ A*(∑ x ∈ available s, localBad s d C m x) := by
    apply le_trans _ ht
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro e he
    exact mul_le_mul_of_nonneg_left (bound_mask hd hl hc (child hx he))
      (pathWeight_nonneg hd' _ _ _)
  apply (add_le_add (sum_le_sum (fun x hx => root_mask (m := m) hd hl hc hx)) he).trans
  rw [add_mul,one_mul]
  have h1 : (∑ x ∈ available s, localBad s d C m x) ≤ badRows s + d^6*returns s d C m 3 := by
    unfold localBad badRows returns
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bundle_pos hd')) (by positivity))
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h1 hp)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Local
variable {z : ZMod N}

def present (s : Finset (ZMod N)) := s ∪ available s

def near (x : ZMod N) :=
  fixed N ∪ ({x+x} ∪ ((univ.filter (fun y => y+y=x)) ∪ (univ.filter (fun y => -(y+y)=x))))

def hazardSet (x : ZMod N) := (near x).filter (fun y => x ≠ -x ∧ y ≠ x ∧ y ≠ -x)

def options (x y : ZMod N) := ({x+y,x-y,y-x} : Finset (ZMod N))

def choices (x y : ZMod N) :=
  (options x y).filter (fun z => x ≠ -x ∧ y ≠ -y ∧ z ≠ -z ∧
    y ≠ x ∧ y ≠ -x ∧ z ≠ x ∧ z ≠ -x ∧ z ≠ y ∧ z ≠ -y)

def exception (s : Finset (ZMod N)) (x : ZMod N) :=
  x = -x ∨ (x ≠ -x ∧ {-x,x} ⊆ present s) ∨
    (∃ y ∈ hazardSet x, {x,y} ⊆ present s) ∨
    ∃ y, ∃ z ∈ choices x y, ({-y,y} ∪ {x,z}) ⊆ present s

theorem near_card (x : ZMod N) : (hazardSet x).card ≤ 7 := by
  have hp : (univ.filter fun y : ZMod N => y+y=x).card ≤ 2 :=
    by simpa [two_mul] using congruence_count 2 (by decide) x
  have hn : (univ.filter fun y : ZMod N => -(y+y)=x).card ≤ 2 :=
    by simp only [neg_eq_iff_eq_neg];simpa [two_mul] using congruence_count 2 (by decide) (-x)
  apply (card_filter_le _ _).trans
  unfold near
  exact (card_union_le _ _).trans (Nat.add_le_add (fixed_card N)
    ((card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le
      ((card_union_le _ _).trans (Nat.add_le_add hp hn)))))

omit [NeZero N] in
theorem options_card (x y : ZMod N) : (choices x y).card ≤ 3 := by
  apply (card_filter_le _ _).trans
  unfold options
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_singleton _).le 1)) 1)

theorem other (hx : clean s x) (hy : y ∈ present s) : y ≠ -x := by
  intro h
  subst y
  exact (mem_union.mp hy).elim hx.2.1 hx.2.2

theorem close (hx : clean s x) (ha : x ∈ available s)
    (hy : y ∈ present s) (hne : x ≠ y) (hn : y ∈ near x) : exception s x :=
  Or.inr (Or.inr (Or.inl ⟨y,mem_filter.mpr ⟨hn,hx.1,Ne.symm hne,other hx hy⟩,
    insert_subset (mem_union_right _ ha) (singleton_subset_iff.mpr hy)⟩))

theorem triple (hx : clean s x) (ha : x ∈ available s)
    (hy : y ∈ present s) (hz : z ∈ present s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : Triple x y z) (hb : ¬ clean s y) : exception s x := by
  by_cases he : y = -y
  · exact close hx ha hy hxy (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  by_cases he' : z = -z
  · exact close hx ha hz hxz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he'⟩))
  by_cases hn : z = -y
  · subst z
    apply close hx ha hy hxy
    apply mem_union_right
    apply mem_union_right
    rcases ht with h|h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by linear_combination -h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linear_combination -h⟩)
    exact False.elim (available_ne_zero ha (by linear_combination -h))
  have hu : -y ∈ present s := by
    by_contra h
    exact hb ⟨he,fun hv => h (mem_union_left _ hv),fun hv => h (mem_union_right _ hv)⟩
  have hw : z ∈ options x y := by
    simp only [options,mem_insert,mem_singleton]
    rcases ht with h|h|h
    · exact Or.inl h.symm
    · right;right;rw [← h];abel
    right;left;rw [← h];abel
  exact Or.inr (Or.inr (Or.inr ⟨y,z,mem_filter.mpr ⟨hw,hx.1,he,he',Ne.symm hxy,other hx hy,
    Ne.symm hxz,other hx hz,Ne.symm hyz,hn⟩,union_subset
      (insert_subset hu (singleton_subset_iff.mpr hy))
      (insert_subset (mem_union_right _ ha) (singleton_subset_iff.mpr hz))⟩))

end Local

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Local
variable {z : ZMod N}

theorem safe (hx : x ∈ available s) (h : ¬exception s x) : SafeRows s {x} := by
  have hm : x ≠ -x := fun he => h (Or.inl he)
  have hp : -x ∉ present s := fun he => h (Or.inr (Or.inl
    ⟨hm,insert_subset he (singleton_subset_iff.mpr (mem_union_right _ hx))⟩))
  have ht : clean s x := ⟨hm,fun he => hp (mem_union_left _ he),fun he => hp (mem_union_right _ he)⟩
  have hf : ∀ y ∈ available s, x ≠ y → x+x ≠ y ∧ y+y ≠ x := by
    intro y hy hn
    refine ⟨fun he => h (close ht hx (mem_union_right _ hy) hn
      (mem_union_right _ (mem_union_left _ (mem_singleton.mpr he.symm)))),
      fun he => h (close ht hx (mem_union_right _ hy) hn
        (mem_union_right _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _,he⟩)))))⟩
  have hg : ∀ y ∈ available s, ∀ a ∈ s, (a,y) ∈ link x → clean s y ∧ clean s a := by
    intro y hy a ha he
    obtain ⟨_,hay,_,_,hax,hyx,hh⟩ := mem_filter.mp he
    change a+y=x ∨ a+x=y ∨ y+x=a at hh
    have h₁ : Triple x y a := by unfold Triple;rw [add_comm x y,add_comm x a,add_comm y a];tauto
    have h₂ : Triple x a y := by unfold Triple;rw [add_comm x a,add_comm x y];tauto
    exact ⟨by by_contra hn;exact h (triple ht hx (mem_union_right _ hy) (mem_union_left _ ha)
      (Ne.symm hyx) (Ne.symm hax) (Ne.symm hay) h₁ hn),
      by by_contra hn;exact h (triple ht hx (mem_union_left _ ha) (mem_union_right _ hy)
        (Ne.symm hax) (Ne.symm hyx) hay h₂ hn)⟩
  intro v hv
  obtain rfl := mem_singleton.mp hv
  refine ⟨ht,?_,fun y hy hn _ => ⟨(hf y hy hn).1,(hf y hy hn).2,fun a ha he => (hg y hy a ha he).2⟩⟩
  intro B hb w hw
  rcases hb with ⟨y,hy,hn,hc,rfl⟩|⟨y,hy,z,hz,hxy,hxz,hyz,hc,rfl⟩
  · obtain rfl := mem_singleton.mp hw
    rcases (link_conflict hx hy hn).mp hc with ⟨a,ha,he⟩|he|he
    · exact (hg _ hy _ ha he).1
    · exact False.elim ((hf _ hy hn).1 he)
    exact False.elim ((hf _ hy hn).2 he)
  by_contra hn
  apply h
  rcases mem_insert.mp hw with rfl|hw
  · exact triple ht hx (mem_union_right _ hy) (mem_union_right _ hz) hxy hxz hyz hc hn
  obtain rfl := mem_singleton.mp hw
  refine triple ht hx (mem_union_right _ hz) (mem_union_right _ hy) hxz hxy (Ne.symm hyz) ?_ hn
  unfold Triple at *
  rw [add_comm w y]
  tauto

end Local

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}


def mass (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (U : Finset (ZMod N)) :=
  restricted G (fun s => mark (U ⊆ present s)) j 0 ∅

structure Small (G : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (t ε : ℝ) : Prop where
  cost : ∀ U : Finset (ZMod N), U.card ≤ 4 → ∀ c : ℝ, c ≤ coeff U ∅ →
    mass G j U ≤ 256 * exp (ε - c*t)

theorem coverage (hG : OrbitGuard G τ err Nlog δ jump h j) (hh : 8 ≤ h)
    (ht : 0 ≤ τ j) (hp : j*exp (-Nlog + δ + 3*h*jump + 3*τ j) ≤ 1) :
    Small G j (τ j) (∑ i ∈ range j, err i) := by
  let ν := -Nlog + δ + 3*h*jump
  let ε := ∑ i ∈ range j, err i
  constructor
  intro U hu c hc
  let f := fun X : Finset (ZMod N) => indicator (fun t => X ⊆ t ∧ U \ X ⊆ available t)
  have hm : ∀ s, mark (U ⊆ present s) ≤ ∑ X ∈ U.powerset, f X s := by
    intro s
    have hn : ∀ X ∈ U.powerset, 0 ≤ f X s := by
      intro _ _
      unfold f indicator
      split <;> norm_num
    by_cases he : U ⊆ present s
    · have hi : U ∩ s ⊆ s ∧ U \ (U ∩ s) ⊆ available s := by
        refine ⟨inter_subset_right,?_⟩
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (he hx)).resolve_left (fun hs => hn (mem_inter.mpr ⟨hx,hs⟩))
      exact le_trans (by simp only [f,indicator,hi,mark,he,and_self,↓reduceIte,le_refl])
        (single_le_sum hn (mem_powerset.mpr (inter_subset_left (s₂ := s))))
    simpa [mark,he] using sum_nonneg hn
  unfold mass
  apply (restricted_mono G hm j 0 ∅).trans
  rw [restricted_sum G U.powerset f]
  have bound : ∀ X ∈ U.powerset, restricted G (f X) j 0 ∅ ≤ 16 * exp (ε - c*τ j) := by
    intro X hX
    have hx := mem_powerset.mp hX
    have he : X ∪ (U \ X) = U := by ext a;have ha : a ∈ X → a ∈ U := fun h => hx h;simp;tauto
    have hf := hG.probability X (U \ X) (by rw [he]; omega)
    dsimp only at hf
    rw [he] at hf
    apply hf.trans
    have hr : (missing U).card ≤ 4 :=
      (card_le_card sdiff_subset).trans (card_image_le.trans hu)
    have hs : 1 + j*exp (ν+2*τ j) ≤ 2 := by
      have hle : j*exp (ν+2*τ j) ≤ 1 := (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show ν+2*τ j ≤ ν+3*τ j by linarith)) (Nat.cast_nonneg j)).trans hp
      linarith
    have ht' : orbitCoeff X (U \ X) ∅ = coeff U ∅ := by
      simp [orbitCoeff,pending,he,coeff]
    have ha : table X (U \ X) j (τ j) ν ε =
        exp (ε - coeff U ∅*τ j)*(j*exp (ν+3*τ j))^X.card := by
      unfold table
      rw [ht',mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
      congr 2
      ring
    change table X _ j (τ j) ν ε * (1 + j*exp (ν+2*τ j))^_ ≤ _
    rw [ha,mul_comm (16:ℝ)]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hp)).trans (exp_le_exp.mpr
          (sub_le_sub_left (mul_le_mul_of_nonneg_right hc ht) _))
    exact (pow_le_pow_left₀ (by positivity) hs _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr).trans (by norm_num))
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul,card_powerset]
  have hc' : ((2^U.card:ℕ):ℝ) ≤ 16 := by
    exact_mod_cast (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hu)
  change _ ≤ 256*exp (ε - c * τ j)
  nlinarith [mul_le_mul_of_nonneg_right hc' (exp_pos (ε-c*τ j)).le]
end Local
end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}

def pair (x : ZMod N) (s : Finset (ZMod N)) :=
  mark (x ≠ -x ∧ {-x,x} ⊆ present s)
def closeCount (x : ZMod N) (s : Finset (ZMod N)) :=
  ∑ y ∈ hazardSet x, mark ({x,y} ⊆ present s)
def tripleCount (x : ZMod N) (s : Finset (ZMod N)) :=
  ∑ y, ∑ z ∈ choices x y, mark (({-y,y} ∪ {x,z}) ⊆ present s)

theorem pos (A : Prop) : 0 ≤ mark A := by unfold mark;split <;> norm_num

theorem row_charge (s : Finset (ZMod N)) : badRows s ≤
    2 + ∑ x, (pair x s + closeCount x s + tripleCount x s) := by
  have hh : ∀ x, 0 ≤ pair x s ∧ 0 ≤ closeCount x s ∧ 0 ≤ tripleCount x s :=
    fun x => ⟨pos _,sum_nonneg (fun _ _ => pos _),
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => pos _))⟩
  have he : ∀ x ∈ available s, bad s x ≤ mark (x = -x) +
      (pair x s + closeCount x s + tripleCount x s) := by
    intro x hx
    obtain ⟨hp,hc,ht⟩ := hh x
    have hm := pos (x = -x)
    by_cases ha : SafeRows s {x}
    · simp only [bad,mark,ha,not_true_eq_false,↓reduceIte]
      unfold mark at hm
      linarith
    have hn : exception s x := by by_contra h;exact ha (safe hx h)
    have hb : bad s x = 1 := by simp [bad,mark,ha]
    rw [hb]
    rcases hn with hf|hp'|⟨y,hy,hn⟩|⟨y,z,hz,hn⟩
    · have hf' : mark (x = -x) = 1 := by unfold mark;split <;> tauto
      linarith
    · have hf' : pair x s = 1 := by unfold pair mark;split <;> tauto
      linarith
    · have hf' : 1 ≤ closeCount x s := by
        unfold closeCount
        apply le_trans _ (single_le_sum (fun _ _ => pos _) hy)
        simp [mark,hn]
      linarith
    have hf' : 1 ≤ tripleCount x s := by
      unfold tripleCount
      apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => pos _)) (mem_univ y))
      apply le_trans _ (single_le_sum (fun _ _ => pos _) hz)
      simp only [mark,hn,↓reduceIte,le_refl]
    linarith
  apply (sum_le_sum he).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
    add_nonneg (pos _) (add_nonneg (add_nonneg (hh x).1 (hh x).2.1) (hh x).2.2))).trans
  rw [sum_add_distrib]
  apply add_le_add_left
  have heq : ∑ x : ZMod N, mark (x = -x) = ∑ _ ∈ fixed N, (1:ℝ) := by
    rw [fixed,sum_filter];apply sum_congr rfl;intro x _;unfold mark;split_ifs <;> rfl
  rw [heq,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast fixed_card N

end Local
end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}

open Auxiliary.Witness

variable {t ε : ℝ}

theorem Small.pairs (H : Small G j t ε) (x : ZMod N) :
    restricted G (pair x) j 0 ∅ ≤ 256*exp (ε-4*t) := by
  by_cases hx : x = -x
  · apply le_trans (restricted_le G _ (fun _ => (0:ℝ)) (fun _ => le_rfl) j 0
      (fun s _ => by unfold pair mark;split <;> tauto) _)
    rw [run_const]
    positivity
  unfold pair
  simpa [mass,hx] using H.cost {-x,x} ((card_insert_le _ _).trans (by simp))
    4 (antipodal hx).ge

theorem Small.neighbours (H : Small G j t ε) (x : ZMod N) :
    restricted G (closeCount x) j 0 ∅ ≤ 7*(256*exp (ε-5*t)) := by
  unfold closeCount
  rw [restricted_sum G _ (fun y s => mark ({x,y} ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-5*t)) ?_)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card x) (by positivity)
  intro y hy
  obtain ⟨hx,h1,h2⟩ := (mem_filter.mp hy).2
  apply H.cost {x,y} ((card_insert_le _ _).trans (by simp))
  have he : coeff ({x} ∪ {y} : Finset (ZMod N)) ∅ =
      coeff ({x} : Finset (ZMod N)) ∅ + coeff ({y} : Finset (ZMod N)) ∅ := by
    apply coeff_union
    simpa using And.intro (Ne.symm h1) (Ne.symm h2)
  rw [singleton_union,single hx] at he
  rw [he]
  simp only [coeff,sum_singleton,orbitWeight]
  split_ifs <;> first | norm_num;done | simp_all

theorem Small.triples (H : Small G j t ε) (x : ZMod N) :
    restricted G (tripleCount x) j 0 ∅ ≤ N*(3*(256*exp (ε-10*t))) := by
  unfold tripleCount
  rw [restricted_sum G _ (fun y s => ∑ z ∈ choices x y, mark (({-y,y} ∪ {x,z}) ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 3*(256*exp (ε-10*t))) ?_)
  · simp [ZMod.card]
  intro y _
  rw [restricted_sum G _ (fun z s => mark (({-y,y} ∪ {x,z}) ⊆ present s))]
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-10*t)) ?_)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast options_card x y) (by positivity)
  intro z hz
  obtain ⟨hx,hy,hz,h1,h2,h3,h4,h5,h6⟩ := (mem_filter.mp hz).2
  apply H.cost ({-y,y} ∪ {x,z}) ((card_union_le _ _).trans
    (Nat.add_le_add ((card_insert_le _ _).trans (by simp : _ ≤ 2))
      ((card_insert_le _ _).trans (by simp : _ ≤ 2))))
  rw [coeff_union,antipodal hy,← singleton_union,coeff_union,single hx,single hz]
  · norm_num
  · simpa using And.intro (Ne.symm h3) (Ne.symm h4)
  have hn : -y ≠ x := fun h => h2 (by rw [← h,neg_neg])
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,neg_neg]
  tauto

end Local
end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Local
variable {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h : ℕ} {z : ZMod N}


theorem add (G : ℕ → Finset (ZMod N) → Prop) (f g : Finset (ZMod N) → ℝ) :
    restricted G (fun s => f s + g s) j 0 ∅ =
      restricted G f j 0 ∅ + restricted G g j 0 ∅ := by
  simpa only [one_mul] using restricted_linear G f g 1 j 0 ∅

def price (N : ℕ) (t ε : ℝ) :=
  2 + N * (256*exp (ε-4*t) + 7*(256*exp (ε-5*t)) + N*(3*(256*exp (ε-10*t))))

theorem Small.row_estimate {t ε : ℝ} (H : Small G j t ε) :
    restricted G badRows j 0 ∅ ≤ price N t ε := by
  apply (restricted_mono G row_charge j 0 ∅).trans
  rw [add G (fun _ => 2) (fun s => ∑ x, (pair x s + closeCount x s + tripleCount x s)),
    restricted_sum G _ (fun x s => pair x s + closeCount x s + tripleCount x s)]
  unfold price
  apply add_le_add
  · exact (restricted_le G _ (fun _ => 2) (by intros;norm_num) j 0
      (fun _ _ => le_rfl) ∅).trans (run_const _ _ _).le
  apply le_trans (sum_le_sum (g := fun _ => 256*exp (ε-4*t) +
    7*(256*exp (ε-5*t)) + N*(3*(256*exp (ε-10*t)))) ?_)
  · simp [ZMod.card,mul_add]
  intro x _
  rw [add G (fun s => pair x s + closeCount x s) (tripleCount x),
    add G (pair x) (closeCount x)]
  exact add_le_add (add_le_add (H.pairs x) (H.neighbours x)) (H.triples x)

end Local
end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


open Auxiliary Witness
variable {w : ℕ} {δ p z price : ℝ} {U : Config}


def rate (d A : ℝ) (k : ℕ) := (1+A)*d^6 + collisionFactor d A k

theorem certified_mask (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    residual s d C (S.power+1) m k ≤
      (1+(S.power+1:ℝ))*badRows s + rate d (S.power+1) k * returns s d C m (lengthCap k) := by
  let F := S.F.host hs.1 hs.2.1
  have hd := F.positive
  have he : 0 ≤ S.F.E := by
    obtain ⟨v,hv⟩ := F.nonempty
    exact (Nat.cast_nonneg _).trans (F.degrees v hv).1
  have ht := S.F.cap
  have hβ := beta_nonneg hd m
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d :=
    by simpa only [← S.cost] using S.width
  have ha : rowCap d C S.F.E S.F.D m ≤ ((S.power:ℝ)+1) := by
    unfold rowCap
    rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
      (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
    rw [div_le_iff₀ hd]
    nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]
  have hr : 0 ≤ S.F.rad := by
    have := S.F.error
    have := S.F.horizon
    unfold EndScale.rad
    positivity
  have hc : 1 ≤ C := by
    have h1 : 1 ≤ exp (2+S.F.rad) := one_le_exp (by linarith)
    linarith [S.cost]
  have h1 := S.horizon

  let A : ℝ := S.power+1
  have ha' : 0 ≤ A := by unfold A;positivity
  have hl := mask_bound (d := d) (m := m)
    (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)])
    (by linarith) hc (s := s)
    (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha ha'
  have h2 := returns_mono (s := s) (m := m) (C := C) hd
    (show 3 ≤ lengthCap k by unfold lengthCap;omega)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1+A)*d^6)
  unfold residual rate
  unfold A at h3
  linarith

def anomalyPrice (N j : ℕ) (U : Config) :=
  Local.price N (time N j) (j*orbitError N j 8 U.B U.a (overlap U.h U.R))

def affordable (N j : ℕ) (U : Config) :=
  j * exp (-log N + U.a + 3*(8:ℕ)*((j:ℝ)/N) + 3*time N j) ≤ 1

omit [NeZero m] in
theorem anomaly (S : FinalScale N j w m k U p d b δ C price z) (hf : affordable N j U) :
    restricted (U.guarded N) badRows j 0 ∅ ≤ anomalyPrice N j U := by
  have H := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  have H' : Local.Small (U.guarded N) j (time N j)
      (∑ _i ∈ range j, orbitError N j 8 U.B U.a (overlap U.h U.R)) :=
    Local.coverage (H.guard le_rfl 8) le_rfl (by unfold time;positivity) hf
  simpa only [anomalyPrice,sum_const,card_range,nsmul_eq_mul] using H'.row_estimate

def bill (N j : ℕ) [NeZero N] (U : Config) (d C A : ℝ) (m k : ℕ) :=
  (1+A)*anomalyPrice N j U + rate d A k *
    restricted (U.guarded N) (fun s => returns s d C m (lengthCap k)) j 0 ∅

theorem budget (S : FinalScale N j w m k U p d b δ C price z) (hf : affordable N j U)
    (h : multiplier d (S.power+1) (minimum N j U.a) k *
      bill N j U d C (S.power+1) m k ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => residual s d C (S.power+1) m k) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  let A : ℝ := S.power+1
  let f := fun s : Finset (ZMod N) => returns s d C m (lengthCap k)
  calc
    _ ≤ restricted (U.guarded N) (fun s => (1+A)*badRows s + rate d A k*f s) j 0 ∅ := by
      apply restricted_last
      intro t ht
      rw [zero_add] at ht
      exact certified_mask S ht
    _ ≤ _ := by
      rw [restricted_linear _ (fun s => (1+A)*badRows s) f,restricted_scale _ badRows]
      exact add_le_add (mul_le_mul_of_nonneg_left (anomaly S hf) (by unfold A;positivity)) le_rfl

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_returns
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Walk.affordable (2*(k+1)) (cutoff r k) (U k) ∧
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      Walk.bill (2*(k+1)) (cutoff r k) (U k) (d k) (C k) (S.power+1) (M k) (depth k) ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_walks r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,Walk.budget S hs.1 hs.2⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}


structure Dart (N : ℕ) where
  src : ZMod N
  bag : Finset (ZMod N)
  dst : ZMod N
instance : Fintype (Dart N) :=
  Fintype.ofEquiv (ZMod N × Finset (ZMod N) × ZMod N)
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun a => (a.src,a.bag,a.dst),fun _ => rfl,fun _ => rfl⟩

variable {a b c : Dart N} {u v l : List (Dart N)}

def valid (s : Finset (ZMod N)) (a : Dart N) :=
  a.src ∈ ordinarySet s ∧ a.dst ∈ ordinarySet s ∧ a.bag ∈ through s a.src a.dst

def joins (a b : Dart N) := a.dst = b.src ∧ a.bag ≠ b.bag

def legal (s : Finset (ZMod N)) : List (Dart N) → Prop
  | [] => True
  | a :: u => valid s a ∧ (∀ b ∈ u.head?, joins a b) ∧ legal s u

def weight (d C : ℝ) (m : ℕ) (u : List (Dart N)) :=
  (u.map fun a => Walk.mass d C m a.bag).prod

def labels (u : List (Dart N)) := u.toFinset.biUnion Dart.bag

def size (u : List (Dart N)) := (u.map fun a => a.bag.card - 1).sum

def safe (s : Finset (ZMod N)) (u : List (Dart N)) :=
  ∀ a ∈ u, SafeRows s {a.src} ∧ SafeRows s {a.dst}

def badPath (s : Finset (ZMod N)) (u : List (Dart N)) :=
  ¬safe s u ∨ (labels u).card ≤ size u

def words (N : ℕ) [NeZero N] : ℕ → Finset (List (Dart N))
  | 0 => {[]}
  | n+1 => (univ ×ˢ words N n).image (fun p => p.1 :: p.2)

def paths (s : Finset (ZMod N)) (n : ℕ) := (words N n).filter (legal s)
def failures (s : Finset (ZMod N)) (n : ℕ) := (paths s n).filter (badPath s)
def cost (s : Finset (ZMod N)) (n : ℕ) (d C : ℝ) (m : ℕ) :=
  ∑ u ∈ failures s n, weight d C m u

theorem valid.ends (h : valid s a) : a.src ∈ a.bag ∧ a.dst ∈ a.bag ∧ a.src ≠ a.dst := by
  obtain ⟨_,hn,hh⟩ := mem_filter.mp h.2.2
  rcases hh with ⟨_,h⟩|⟨z,_,h⟩ <;> simp [h,hn]

theorem valid.size (h : valid s a) : 2 ≤ a.bag.card ∧ a.bag.card ≤ 3 := by
  obtain ⟨_,hn,hh⟩ := mem_filter.mp h.2.2
  rcases hh with ⟨_,h⟩|⟨z,hz,h⟩
  · simp [h,hn]
  obtain ⟨_,_,h1,h2,_⟩ := mem_filter.mp hz
  simp [h,hn,h1,h2]

theorem legal.member (h : legal s u) (ha : a ∈ u) : valid s a := by
  induction u with
  | nil => simp at ha
  | cons b u ih =>
    rw [legal] at h
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    exact ih h.2.2 ha

theorem mem_words : u ∈ words N n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    cases u <;> simp [words,ih]

theorem mem_paths : u ∈ paths s n ↔ u.length = n ∧ legal s u := by
  simp only [paths,mem_filter,mem_words]

theorem mem_failures : u ∈ failures s n ↔ u.length = n ∧ legal s u ∧ badPath s u := by
  simp only [failures,mem_filter,mem_paths,and_assoc]

omit [NeZero m] [NeZero N] in
theorem weight_nonneg (hd : 0 < d) (u : List (Dart N)) : 0 ≤ weight d C m u :=
  List.prod_nonneg fun _ h => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact mass_pos hd _

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


def darts (s : Finset (ZMod N)) := univ.filter (valid s)

theorem expand (f : Dart N → ℝ) :
    ∑ a ∈ darts s, f a = foldArc s (fun x F y => f ⟨x,F,y⟩) := by
  let A := (ordinarySet s).sigma (fun x => (ordinarySet s).sigma (through s x))
  let g := fun a : Dart N => (⟨a.src,⟨a.dst,a.bag⟩⟩ :
    Σ _ : ZMod N, Σ _ : ZMod N, Finset (ZMod N))
  have he : (darts s).image g = A := by
    ext ⟨x,y,F⟩
    simp only [mem_image,darts,mem_filter,mem_univ,true_and,A,mem_sigma]
    constructor
    · rintro ⟨⟨u,H,v⟩,h,heq⟩
      cases heq
      exact h
    exact fun h => ⟨⟨x,F,y⟩,h,rfl⟩
  have hi : Function.Injective g :=
    Function.LeftInverse.injective (g := fun p => ⟨p.1,p.2.2,p.2.1⟩) (fun _ => rfl)
  have hh := sum_image (f := fun p => f ⟨p.1,p.2.2,p.2.1⟩) (s := darts s) hi.injOn
  rw [he] at hh
  simpa only [A,sum_sigma,foldArc,g] using hh.symm

structure Bound (s : Finset (ZMod N)) (d C A : ℝ) (m : ℕ) : Prop where
  pos : 0 < d
  cap : ∀ x ∈ ordinarySet s, ∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, Walk.mass d C m F ≤ A

theorem bounded (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    (ha : rowCap d C E D m ≤ A) : Bound s d C A m := by
  refine ⟨hd,fun x hx => ?_⟩
  have he := through_weight (d := d) (C := C) (m := m) hx (fun _ _ => (1:ℝ))
  rw [Transport.identity hx (fun _ => (1:ℝ))] at he
  simp only [mul_one] at he
  rw [he]
  exact (row_bound hd hx (hh x hx).1 (hh x hx).2).trans ha

omit [NeZero m] in
theorem Bound.src (H : Bound s d C A m) (hx : x ∈ ordinarySet s) :
    ∑ a ∈ (darts s).filter (fun a => a.src = x), Walk.mass d C m a.bag ≤ A := by
  rw [sum_filter,expand,foldArc]
  rw [sum_eq_single_of_mem x hx]
  · simp only [↓reduceIte];exact H.cap x hx
  intro u _ hn
  simp [hn]


omit [NeZero m] in
theorem Bound.dst (H : Bound s d C A m) (hx : x ∈ ordinarySet s) :
    ∑ a ∈ (darts s).filter (fun a => a.dst = x), Walk.mass d C m a.bag ≤ A := by
  rw [sum_filter,expand,← reverse,foldArc]
  rw [sum_eq_single_of_mem x hx]
  · simp only [↓reduceIte];exact H.cap x hx
  intro u _ hn
  simp [hn]


end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem legal.suffix (hl : legal s (u ++ v)) : legal s v := by
  induction u with
  | nil => exact hl
  | cons a u ih => rw [List.cons_append,legal] at hl;exact ih hl.2.2

theorem legal.prefix (hl : legal s (u ++ v)) : legal s u := by
  induction u with
  | nil => trivial
  | cons a u ih =>
    rw [List.cons_append,legal] at hl
    rw [legal]
    refine ⟨hl.1,?_,ih hl.2.2⟩
    cases u
    · simp
    exact hl.2.1

theorem legal.middle (h : legal s (u ++ a :: b :: v)) : joins a b := by
  have ht := h.suffix
  rw [legal] at ht
  exact ht.2.1 b rfl

omit [NeZero N] in
theorem labels_append : labels (u ++ v) = labels u ∪ labels v := by
  simp [labels,union_biUnion]

omit [NeZero N] in
theorem labels_cons : labels (a :: u) = a.bag ∪ labels u := by
  simp [labels]

omit [NeZero N] in
theorem labels_snoc : labels (u ++ [a]) = labels u ∪ a.bag := by
  rw [labels_append];simp [labels]

omit [NeZero N] in
theorem size_append : size (u ++ v) = size u + size v := by
  simp [size]

omit [NeZero N] in
theorem size_cons : size (a :: u) = a.bag.card-1 + size u := by
  simp [size]

omit [NeZero N] [NeZero m] in
theorem weight_cons : weight d C m (a :: u) = Walk.mass d C m a.bag * weight d C m u := by
  simp [weight]

omit [NeZero N] [NeZero m] in
theorem weight_snoc : weight d C m (u ++ [a]) = Walk.mass d C m a.bag * weight d C m u := by
  simp [weight,mul_comm]

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


def occurs (s : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    List (Dart N) → ZMod N → Finset (ZMod N) → Prop
  | [], x, P => x = y ∧ P ≠ Q
  | a :: u, x, P => valid s a ∧ x = a.src ∧ P ≠ a.bag ∧ occurs s y Q u a.dst a.bag

theorem occurs.legal_path (h : occurs s y Q u x P) : legal s u := by
  induction u generalizing x P with
  | nil => trivial
  | cons a u ih =>
    rw [occurs] at h
    rw [legal]
    refine ⟨h.1,?_,ih h.2.2.2⟩
    intro b hb
    cases u with
    | nil => simp at hb
    | cons b' u =>
      have hh := h.2.2.2
      rw [occurs] at hh
      obtain rfl : b' = b := by simpa using hb
      exact ⟨hh.2.1,hh.2.2.1⟩

theorem occurs.ends (h : occurs s y Q u x P) (hn : u ≠ []) :
    x ∈ labels u ∧ y ∈ labels u ∧ (labels u).card ≤ size u + 1 := by
  induction u generalizing x P with
  | nil => contradiction
  | cons a u ih =>
    rw [occurs] at h
    obtain ⟨ha,rfl,_,ht⟩ := h
    rw [labels_cons,size_cons]
    refine ⟨mem_union_left _ ha.ends.1,?_⟩
    by_cases hu : u = []
    · subst u
      rw [occurs] at ht
      obtain ⟨rfl,_⟩ := ht
      refine ⟨mem_union_left _ ha.ends.2.1,?_⟩
      have := ha.size
      simp [labels,size]
      omega
    obtain ⟨hx,hy,hh⟩ := ih ht hu
    have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨ha.ends.2.1,hx⟩⟩
    have := card_union_add_card_inter a.bag (labels u)
    exact ⟨mem_union_right _ hy,by omega⟩

theorem occurs.closed (h : occurs s x Q u x P) (hn : u ≠ []) : badPath s u := by
  right
  cases u with
  | nil => contradiction
  | cons a u =>
    rw [occurs] at h
    obtain ⟨ha,rfl,_,ht⟩ := h
    have hu : u ≠ [] := by
      rintro rfl
      rw [occurs] at ht
      exact ha.ends.2.2 ht.1.symm
    obtain ⟨hx,hy,hh⟩ := ht.ends hu
    have hi : 2 ≤ (a.bag ∩ labels u).card := by
      have H : ({a.src,a.dst} : Finset _) ⊆ a.bag ∩ labels u :=
        insert_subset (mem_inter.mpr ⟨ha.ends.1,hy⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha.ends.2.1,hx⟩))
      simpa [ha.ends.2.2] using card_le_card H
    rw [labels_cons,size_cons]
    have := card_union_add_card_inter a.bag (labels u)
    omega

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem partition (s : Finset (ZMod N)) (n : ℕ) (f : List (Dart N) → ℝ)
    (hz : ∀ a : Dart N, ¬valid s a → ∀ u, f (a::u) = 0) :
    ∑ u ∈ words N (n+1), f u = ∑ a ∈ darts s, ∑ u ∈ words N n, f (a::u) := by
  rw [words,sum_image]
  · rw [sum_product]
    apply Eq.symm
    apply sum_subset (subset_univ _)
    intro a _ ha
    exact sum_eq_zero (fun u _ => hz a (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)) u)
  intro ⟨a,u⟩ _ ⟨b,v⟩ _ h
  simpa using h

omit [NeZero m] in
theorem kernel_eq (n : ℕ) (x : ZMod N) (P : Finset (ZMod N)) :
    kernel s d C m n x P y Q =
      ∑ u ∈ words N n, if occurs s y Q u x P then weight d C m u else 0 := by
  induction n generalizing x P with
  | zero => simp [kernel,words,occurs,weight]
  | succ n ih =>
    rw [kernel,partition s _ (fun u => if occurs s y Q u x P then weight d C m u else 0)
      (by intro a ha u;simp [occurs,ha]),expand,foldArc,foldArc]
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro w hw
    apply sum_congr rfl
    intro F hF
    have ha : valid s ⟨v,F,w⟩ := ⟨hv,hw,hF⟩

    rw [ih,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [occurs,ha,true_and,weight_cons]
    by_cases h₁ : x = v <;> by_cases h₂ : P ≠ F <;> simp [h₁,h₂,mul_ite]

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] in
theorem closed_bound (hd : 0 < d) :
    ∑ x, kernel s d C m (n+1) x ∅ x ∅ ≤ cost s (n+1) d C m := by
  simp only [kernel_eq,cost,failures,paths,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  have hn : u ≠ [] := by intro he;simpa [he] using mem_words.mp hu
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [sum_eq_single_of_mem a.src (mem_univ _)]
  · split
    next h =>
      simp [h.legal_path,h.closed hn]
    split_ifs <;> first | exact le_rfl | exact weight_nonneg hd _
  intro x _ hx
  simp [occurs,hx]

omit [NeZero m] in
theorem returns_bound (hd : 0 < d) :
    returns s d C m k ≤ ∑ n ∈ range k, cost s (n+1) d C m := by
  unfold returns bundle
  rw [sum_comm]
  exact sum_le_sum fun _ _ => closed_bound hd

def critical (s : Finset (ZMod N)) (u : List (Dart N)) :=
  badPath s u ∧ ¬badPath s u.tail ∧ ¬badPath s u.dropLast

def seeds (s : Finset (ZMod N)) (n : ℕ) := (paths s n).filter (critical s)

def seedCost (s : Finset (ZMod N)) (n : ℕ) (d C : ℝ) (m : ℕ) :=
  ∑ u ∈ seeds s n, weight d C m u

theorem legal.tail (h : legal s u) : legal s u.tail := by
  cases u
  · exact h
  rw [legal] at h
  exact h.2.2

theorem legal.dropLast (h : legal s u) : legal s u.dropLast := by
  by_cases hn : u = []
  · subst u; exact h
  apply legal.prefix (v := [u.getLast hn])
  rwa [List.dropLast_append_getLast]

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] [NeZero N] in
theorem extensions (hd : 0 < d) (L : Finset (List (Dart N))) (T : List (Dart N) → Finset (Dart N))
    (f : List (Dart N) → Dart N → List (Dart N))
    (hf : ∀ u a, weight d C m (f u a) = Walk.mass d C m a.bag * weight d C m u)
    (ht : ∀ u ∈ L, ∑ a ∈ T u, Walk.mass d C m a.bag ≤ A) :
    ∑ u ∈ (L.sigma T).image (fun p => f p.1 p.2), weight d C m u ≤
      A * ∑ u ∈ L, weight d C m u := by
  have h : ∀ I : Finset (Σ _ : List (Dart N), Dart N),
      ∑ u ∈ I.image (fun p => f p.1 p.2), weight d C m u ≤
        ∑ p ∈ I, weight d C m (f p.1 p.2) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert p I hp ih =>
      rw [image_insert,sum_insert hp]
      by_cases hh : f p.1 p.2 ∈ I.image (fun p => f p.1 p.2)
      · rw [insert_eq_of_mem hh]
        exact ih.trans (le_add_of_nonneg_left (weight_nonneg hd _))
      rw [sum_insert hh]
      exact add_le_add le_rfl ih
  apply (h _).trans
  rw [sum_sigma,mul_sum]
  apply sum_le_sum
  intro u hu
  simp only [hf,← sum_mul]
  exact mul_le_mul_of_nonneg_right (ht u hu) (weight_nonneg hd _)

def left (s : Finset (ZMod N)) (u : List (Dart N)) :=
  (darts s).filter fun a => ∀ b ∈ u.head?, a.dst = b.src
def right (s : Finset (ZMod N)) (u : List (Dart N)) :=
  (darts s).filter fun a => ∀ b ∈ u.getLast?, a.src = b.dst

def prepends (s : Finset (ZMod N)) (n : ℕ) :=
  ((failures s n).sigma (left s)).image (fun p => p.2 :: p.1)
def appends (s : Finset (ZMod N)) (n : ℕ) :=
  ((failures s n).sigma (right s)).image (fun p => p.1 ++ [p.2])

omit [NeZero m] in
theorem Bound.prepend (H : Bound s d C A m) :
    ∑ u ∈ prepends s (n+1), weight d C m u ≤ A * cost s (n+1) d C m := by
  apply extensions H.pos _ (left s) (fun u a => a::u) (fun _ _ => weight_cons)
  intro u hu
  obtain ⟨hl,hh,_⟩ := mem_failures.mp hu
  cases u with
  | nil => simp at hl
  | cons a u =>
    rw [legal] at hh
    simpa [left] using H.dst hh.1.1

omit [NeZero m] in
theorem Bound.append (H : Bound s d C A m) :
    ∑ u ∈ appends s (n+1), weight d C m u ≤ A * cost s (n+1) d C m := by
  apply extensions H.pos _ (right s) (fun u a => u ++ [a]) (fun _ _ => weight_snoc)
  intro u hu
  obtain ⟨hl,hh,_⟩ := mem_failures.mp hu
  have hn : u ≠ [] := by rintro rfl;simp at hl
  have hv := hh.member (List.getLast_mem hn)
  simpa [right,List.getLast?_eq_some_getLast hn] using H.src hv.2.1

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem cover (h : u ∈ failures s (n+2)) :
    u ∈ seeds s (n+2) ∪ prepends s (n+1) ∪ appends s (n+1) := by
  obtain ⟨hl,hh,hb⟩ := mem_failures.mp h
  by_cases ht : badPath s u.tail
  · cases u with
    | nil => simp at hl
    | cons a u =>
      rw [legal] at hh
      have hu : u ∈ failures s (n+1) :=
        mem_failures.mpr ⟨by simpa using hl,hh.2.2,ht⟩
      have ha : a ∈ left s u := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.1⟩,
        fun b hb => (hh.2.1 b hb).1⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨⟨u,a⟩,mem_sigma.mpr ⟨hu,ha⟩,rfl⟩))
  by_cases hp : badPath s u.dropLast
  · have hn : u ≠ [] := by rintro rfl;simp at hl
    have hl' : u.dropLast.length = n+1 := by simp [hl]
    have hv := mem_failures.mpr ⟨hl',hh.dropLast,hp⟩
    have ha : u.getLast hn ∈ right s u.dropLast := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.member (List.getLast_mem hn)⟩,?_⟩
      intro a ha
      have hd : u.dropLast ≠ [] := by intro he;rw [he] at hl';simp at hl'
      rw [List.getLast?_eq_some_getLast hd] at ha
      obtain rfl : u.dropLast.getLast hd = a := by simpa using ha
      have hh' : legal s (u.dropLast.dropLast ++
          [u.dropLast.getLast hd,u.getLast hn]) := by
        rw [show [u.dropLast.getLast hd,u.getLast hn] =
          [u.dropLast.getLast hd] ++ [u.getLast hn] by rfl,← List.append_assoc,
          List.dropLast_append_getLast,List.dropLast_append_getLast]
        exact hh
      exact hh'.middle.1.symm
    exact mem_union_right _ (mem_image.mpr
      ⟨⟨_,_⟩,mem_sigma.mpr ⟨hv,ha⟩,List.dropLast_append_getLast hn⟩)
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
    ⟨mem_paths.mpr ⟨hl,hh⟩,hb,ht,hp⟩))

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero N] [NeZero m] in
theorem union_cost (hd : 0 < d) (L T : Finset (List (Dart N))) :
    ∑ u ∈ L ∪ T, weight d C m u ≤
      ∑ u ∈ L, weight d C m u + ∑ u ∈ T, weight d C m u := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => weight_nonneg hd _)

omit [NeZero m] in
theorem Bound.recurrence (H : Bound s d C A m) (n : ℕ) :
    cost s (n+2) d C m ≤ seedCost s (n+2) d C m + 2*A*cost s (n+1) d C m := by
  have h : failures s (n+2) ⊆ seeds s (n+2) ∪ prepends s (n+1) ∪ appends s (n+1) :=
    fun _ h => cover h
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => weight_nonneg H.pos _)).trans
  apply (union_cost H.pos _ _).trans
  apply (add_le_add ((union_cost H.pos _ _).trans (add_le_add le_rfl H.prepend)) H.append).trans
  unfold seedCost
  exact le_of_eq (by ring)

theorem singleton_bad (h : [a] ∈ failures s 1) : ¬SafeRows s {a.src} ∨ ¬SafeRows s {a.dst} := by
  obtain ⟨_,hh,hb⟩ := mem_failures.mp h
  rw [legal] at hh
  have hp := hh.1.size
  rcases hb with hb|hb
  · simp [safe] at hb;tauto
  simp [labels,size] at hb
  omega

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


omit [NeZero m] in
theorem endpointCharge (hA : 0 ≤ A) (f : Dart N → ZMod N)
    (hf : ∀ a, valid s a → f a ∈ ordinarySet s)
    (hb : ∀ x ∈ ordinarySet s,
      ∑ a ∈ (darts s).filter (fun a => f a = x), Walk.mass d C m a.bag ≤ A) :
    ∑ a ∈ darts s, bad s (f a) * Walk.mass d C m a.bag ≤ A * badRows s := by
  have he : ∀ a ∈ darts s, bad s (f a) * Walk.mass d C m a.bag =
      ∑ x ∈ ordinarySet s, bad s x * (if f a = x then Walk.mass d C m a.bag else 0) := by
    intro a ha
    simp [mul_ite,hf a (mem_filter.mp ha).2]
  rw [sum_congr rfl he,sum_comm,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (show ordinarySet s ⊆ available s from filter_subset _ _)
      (f := bad s) (fun _ _ _ => bad_pos _ _)) hA)
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [← mul_sum,← sum_filter]
  exact mul_le_mul_of_nonneg_left (hb x hx) (bad_pos _ _)

omit [NeZero m] in
theorem Bound.base (H : Bound s d C A m) (hA : 0 ≤ A) :
    cost s 1 d C m ≤ 2*A*badRows s := by
  have hu : failures s 1 ⊆ (darts s).image (fun a => [a]) := by
    intro u h
    obtain ⟨hl,hh,_⟩ := mem_failures.mp h
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [legal] at hh
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hh.1⟩,rfl⟩
  have he : failures s 1 = ((darts s).image (fun a => [a])).filter (fun u => u ∈ failures s 1) :=
    by ext u;exact ⟨fun h => mem_filter.mpr ⟨hu h,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [cost,he,sum_filter,sum_image (by intro a _ b _ h;simpa using h)]
  rw [show 2*A*badRows s = A*badRows s + A*badRows s by ring]
  apply le_trans _ (add_le_add
    (endpointCharge hA Dart.src (fun _ h => h.1) (fun _ h => H.src h))
    (endpointCharge hA Dart.dst (fun _ h => h.2.1) (fun _ h => H.dst h)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hp := mass_pos (C := C) (m := m) H.pos a.bag
  have hs := mul_nonneg (bad_pos s a.src) hp
  have ht := mul_nonneg (bad_pos s a.dst) hp
  split
  next h =>
    rcases singleton_bad h with h|h
    · simpa [weight,bad,mark,h] using le_add_of_nonneg_right ht (a := Walk.mass d C m a.bag)
    simpa [weight,bad,mark,h] using le_add_of_nonneg_left hs (a := Walk.mass d C m a.bag)
  exact add_nonneg hs ht

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


def source (s : Finset (ZMod N)) (k : ℕ) (d C A : ℝ) (m : ℕ) :=
  2*A*badRows s + ∑ n ∈ range k, seedCost s (n+2) d C m

omit [NeZero m] in
theorem Bound.source_base (H : Bound s d C A m) (k : ℕ) :
    2*A*badRows s ≤ source s k d C A m :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nonneg H.pos _)

omit [NeZero m] in
theorem Bound.iterate (H : Bound s d C A m) (hA : 0 ≤ A) (hn : n ≤ k) :
    cost s (n+1) d C m ≤ (1+2*A)^n * source s k d C A m := by
  have hp : 0 ≤ 2*A*badRows s := mul_nonneg (by positivity) (sum_nonneg fun _ _ => bad_pos _ _)
  have hs := hp.trans (H.source_base k)
  induction n with
  | zero => simpa using (H.base hA).trans (H.source_base k)
  | succ n ih =>
    have he : seedCost s (n+2) d C m ≤ source s k d C A m :=
      le_trans (single_le_sum (fun i _ => show 0 ≤ seedCost s (i+2) d C m from
        sum_nonneg fun _ _ => weight_nonneg H.pos _) (mem_range.mpr hn))
        (le_add_of_nonneg_left hp)
    have hf := he.trans (le_mul_of_one_le_left hs
      (one_le_pow₀ (show 1 ≤ 1+2*A by linarith) (n := n)))
    apply ((H.recurrence n).trans (add_le_add hf
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)))).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

omit [NeZero m] in
theorem Bound.total (H : Bound s d C A m) (hA : 0 ≤ A) :
    returns s d C m k ≤ k*(1+2*A)^k * source s k d C A m := by
  apply (returns_bound H.pos).trans
  rw [mul_assoc,← nsmul_eq_mul,← card_range (n := k),← sum_const]
  simp only [card_range]
  apply sum_le_sum
  intro n hn
  have hn' := (mem_range.mp hn).le
  have hp : 0 ≤ 2*A*badRows s := mul_nonneg (by positivity) (sum_nonneg fun _ _ => bad_pos _ _)
  exact (H.iterate hA hn').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) hn') (hp.trans (H.source_base k)))

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Arc
variable {A : ℝ}

variable {a b c : Dart N} {u v l : List (Dart N)}


theorem legal.capacity (h : legal s u) : (labels u).card ≤ size u + 1 := by
  induction u with
  | nil => simp [labels,size]
  | cons a u ih =>
    rw [legal] at h
    rw [labels_cons,size_cons]
    have hh := ih h.2.2
    have hc := h.1.size
    have hu := card_union_add_card_inter a.bag (labels u)
    by_cases he : u = []
    · subst u;simp [labels,size];omega
    have hx : a.dst ∈ labels u := by
      obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil he
      rw [labels_cons,(h.2.1 b rfl).1]
      exact mem_union_left _ ((h.2.2.member (List.mem_cons_self)).ends.1)
    have hp : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨h.1.ends.2.1,hx⟩⟩
    omega

def fresh (s : Finset (ZMod N)) (u : List (Dart N)) :=
  legal s u ∧ safe s u ∧ (labels u).card = size u + 1

theorem fresh_of (h : legal s u) (hg : ¬badPath s u) : fresh s u := by
  unfold badPath at hg
  push Not at hg
  exact ⟨h,hg.1,le_antisymm h.capacity hg.2⟩

theorem fresh.cut (h : fresh s (a::u)) (hn : u ≠ []) :
    fresh s u ∧ a.bag ∩ labels u = {a.dst} := by
  have hh := h.1
  rw [legal] at hh
  have hx : a.dst ∈ labels u := by
    obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hn
    rw [labels_cons,(hh.2.1 b rfl).1]
    exact mem_union_left _ ((hh.2.2.member (List.mem_cons_self)).ends.1)
  have hp := mem_inter.mpr ⟨hh.1.ends.2.1,hx⟩
  have ht := hh.2.2.capacity
  have hc := hh.1.size
  have hs := h.2.2
  rw [labels_cons,size_cons] at hs
  have hu := card_union_add_card_inter a.bag (labels u)
  have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,hp⟩
  refine ⟨⟨hh.2.2,fun b hb => h.2.1 b (List.mem_cons_of_mem _ hb),by omega⟩,?_⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton];omega)).symm

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem fresh.snoc (h : fresh s (u ++ [a])) (hn : u ≠ []) :
    fresh s u ∧ a.bag ∩ labels u = {a.src} := by
  have ha : valid s a := h.1.member (List.mem_append_right _ (by simp))
  have hh := h.1.prefix
  have hx : a.src ∈ labels u := by
    have hl : legal s (u.dropLast ++ [u.getLast hn,a]) := by
      rw [show [u.getLast hn,a] = [u.getLast hn] ++ [a] by rfl,← List.append_assoc,
        List.dropLast_append_getLast]
      exact h.1
    rw [← hl.middle.1]
    exact mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.getLast_mem hn),
      (hh.member (List.getLast_mem hn)).ends.2.1⟩
  have hp := mem_inter.mpr ⟨ha.ends.1,hx⟩
  have ht := hh.capacity
  have hc := ha.size
  have hs := h.2.2
  rw [labels_snoc,size_append,union_comm] at hs
  simp only [size,List.map_singleton,List.sum_singleton] at hs
  have hu := card_union_add_card_inter a.bag (labels u)
  have hi : 0 < (a.bag ∩ labels u).card := card_pos.mpr ⟨_,hp⟩
  unfold size at ht
  refine ⟨⟨hh,fun b hb => h.2.1 b (List.mem_append_left _ hb),by unfold size;omega⟩,?_⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton];omega)).symm

theorem critical.parts (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    fresh s (a::u) ∧ fresh s (u ++ [b]) ∧ safe s (a :: (u ++ [b])) ∧
      (labels (a :: (u ++ [b]))).card ≤ size (a :: (u ++ [b])) := by
  have hp : fresh s (a::u) := by
    have hf := fresh_of hl.dropLast h.2.2
    rw [← List.cons_append,List.dropLast_append_cons] at hf
    simpa using hf
  have ht : fresh s (u ++ [b]) := fresh_of hl.tail h.2.1
  have hs : safe s (a :: (u ++ [b])) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hp.2.1 _ (List.mem_cons_self)
    exact ht.2.1 _ hc
  exact ⟨hp,ht,hs,h.1.resolve_left (not_not.mpr hs)⟩

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Arc
variable {A : ℝ}
variable {a b c : Dart N} {u v l : List (Dart N)}


theorem critical.share (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    ∃ z ∈ a.bag, z ∈ b.bag ∧ z ∉ labels u ∧ z ≠ a.dst ∧ z ≠ b.src := by
  obtain ⟨hp,ht,_,hs⟩ := h.parts hl
  have ha := hl.member List.mem_cons_self
  have hc := ha.size
  rw [labels_cons,size_cons] at hs
  have he := ht.2.2
  have hu := card_union_add_card_inter a.bag (labels (u ++ [b]))
  have hi : 2 ≤ (a.bag ∩ labels (u ++ [b])).card := by omega
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ a.bag ∩ labels (u ++ [b]), z ≠ a.dst := by
    by_contra! hn
    have hv := card_le_card (show a.bag ∩ labels (u ++ [b]) ⊆ {a.dst} from
      fun _ hx => mem_singleton.mpr (hn _ hx))
    rw [card_singleton] at hv
    omega
  rw [labels_snoc,mem_inter,mem_union] at hz
  by_cases hn : u = []
  · subst u
    rw [legal] at hl
    have hj := (hl.2.1 b rfl).1
    exact ⟨z,hz.1,by simpa [labels] using hz.2,by simp [labels],hne,by rwa [← hj]⟩
  have hn' : z ∉ labels u := by
    intro hz'
    have hh := mem_inter.mpr ⟨hz.1,hz'⟩
    rw [(hp.cut hn).2] at hh
    exact hne (mem_singleton.mp hh)
  have hb : b.src ∈ labels u := (mem_inter.mp
    (show b.src ∈ b.bag ∩ labels u by rw [(ht.snoc hn).2];simp)).2
  exact ⟨z,hz.1,hz.2.resolve_left hn',hn',hne,fun he => hn' (he.symm ▸ hb)⟩

theorem critical.card (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    (labels (a :: (u ++ [b]))).card + 1 ≥ size (a :: (u ++ [b])) := by
  have he := (h.parts hl).2.1.2.2
  have ha := (hl.member List.mem_cons_self).size
  have hh := card_le_card (subset_union_right (s₁ := a.bag) (s₂ := labels (u ++ [b])))
  rw [labels_cons,size_cons]
  omega

end Arc

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


def forced (U : Finset (ZMod N)) := U.biUnion fun x => U.biUnion (Local.options x)

inductive Recipe (N : ℕ) : ℕ → Finset (ZMod N) → Prop
  | nil : Recipe N 0 ∅
  | free {r : ℕ} {U : Finset (ZMod N)} (x : ZMod N) : Recipe N r U → x ∉ U → Recipe N (r+1) (insert x U)
  | fixed {r : ℕ} {U : Finset (ZMod N)} (x : ZMod N) : Recipe N r U → x ∉ U → x ∈ forced U → Recipe N r (insert x U)

def small (n : ℕ) (U : Finset (ZMod N)) := ∃ r, Recipe N r U ∧ 2*r ≤ U.card + n

def Schur (T : Finset (ZMod N)) :=
  T.card = 3 ∧ ∃ x y z, T = {x,y,z} ∧ Triple x y z

omit [NeZero N] in
theorem Schur.permute (ht : Schur T) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : Triple x y z := by
  obtain ⟨_,a,b,c,rfl,hab⟩ := ht
  simp only [mem_insert,mem_singleton] at hx hy hz
  unfold Triple at *
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;> first | contradiction | simp_all only [add_comm] <;> tauto

omit [NeZero N] in
theorem third (ht : Schur T) (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y)
    (hu : x ∈ U) (hv : y ∈ U) : ∀ z ∈ T, z ∉ U → z ∈ forced U := by
  intro z hz hh
  have hg := ht.permute hx hy hz hn (fun h => hh (h ▸ hu)) (fun h => hh (h ▸ hv))
  apply mem_biUnion.mpr
  refine ⟨x,hu,mem_biUnion.mpr ⟨y,hv,?_⟩⟩
  simp only [Local.options,mem_insert,mem_singleton]
  rcases hg with h|h|h
  · exact Or.inl h.symm
  · right;right;rw [← h,add_sub_cancel_left]
  right; left
  rw [← h,add_sub_cancel_left]

omit [NeZero N] in
theorem Schur.complete (ht : Schur T) (hh : (T ∩ U).card = 2) (hr : Recipe N r U) :
    Recipe N r (T ∪ U) := by
  have hc : (T \ U).card = 1 := by rw [card_sdiff,ht.1,inter_comm,hh]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  obtain ⟨x,y,hn,he⟩ := card_eq_two.mp hh
  have hx : x ∈ T ∩ U := by rw [he];simp
  have hy : y ∈ T ∩ U := by rw [he];simp
  have hv : z ∈ T \ U := by rw [hz];simp
  rw [← sdiff_union_self_eq_union,hz,singleton_union]
  exact Recipe.fixed _ hr (mem_sdiff.mp hv).2 (third ht (mem_inter.mp hx).1
    (mem_inter.mp hy).1 hn (mem_inter.mp hx).2 (mem_inter.mp hy).2 z
    (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

omit [NeZero N] in
theorem Schur.cheap (ht : Schur T) (hh : (T ∩ U).card = 2) (hu : small (n+1) U) :
    small n (T ∪ U) := by
  obtain ⟨r,hr,h⟩ := hu
  refine ⟨r,ht.complete hh hr,?_⟩
  have := card_union_add_card_inter T U
  have := ht.1
  omega

omit [NeZero N] in
theorem Schur.grow (ht : Schur T) (hh : (T ∩ U).Nonempty) (hu : small n U) :
    small n (T ∪ U) := by
  by_cases h : T ⊆ U
  · rwa [union_eq_right.mpr h]
  by_cases h2 : (T ∩ U).card = 2
  · exact ht.cheap h2 (by obtain ⟨r,hr,h⟩ := hu;exact ⟨r,hr,by omega⟩)
  obtain ⟨x,hx,hn⟩ := not_subset.mp h
  have ht' : (T ∩ U).card < T.card :=
    card_lt_card ⟨inter_subset_left,fun hs => hn (mem_inter.mp (hs hx)).2⟩
  have := ht.1
  have := card_pos.mpr hh
  have hi : (T ∩ insert x U).card = 2 := by
    rw [inter_insert_of_mem hx,card_insert_of_notMem (fun h => hn (mem_inter.mp h).2)]
    omega
  obtain ⟨r,hr,hh⟩ := hu
  rw [show T ∪ U = T ∪ insert x U by ext a;simp;grind]
  refine ⟨r+1,ht.complete hi (Recipe.free _ hr hn),?_⟩
  have he := card_union_add_card_inter T (insert x U)
  rw [card_insert_of_notMem hn] at he
  omega

omit [NeZero N] in
theorem Schur.start (ht : Schur T) : small 1 T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [ht.1];decide)
  have h : small 1 {x} := ⟨1,Recipe.free _ Recipe.nil (by simp),by simp⟩
  simpa [hx] using ht.grow (U := {x}) ⟨x,mem_inter.mpr ⟨hx,mem_singleton_self _⟩⟩ h

inductive Grouped (T : Finset (ZMod N)) : Finset (ZMod N) → Prop
  | one {U : Finset (ZMod N)} : Schur U → U ≠ T → Grouped T U
  | join {U V : Finset (ZMod N)} : Grouped T U → Grouped T V →
    (U ∩ V).Nonempty → Grouped T (U ∪ V)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


omit [NeZero N] in
theorem shared (h : (U ∩ V).Nonempty) (hw : V ⊆ W) : (U ∩ W).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hw (mem_inter.mp hx).2⟩⟩

omit [NeZero N] in
theorem Grouped.grow (h : Grouped T U) (hh : (U ∩ W).Nonempty) (hw : small n W) :
    small n (U ∪ W) := by
  induction h generalizing W with
  | one hu _ => exact hu.grow hh hw
  | @join U V _ _ huv iu iv =>
    rw [union_inter_distrib_right,union_nonempty] at hh
    rcases hh with hu|hv
    · rw [union_comm U V,union_assoc]
      exact iv (shared (by rw [inter_comm];exact huv) subset_union_left) (iu hu hw)
    rw [union_assoc]
    exact iu (shared huv subset_union_left) (iv hv hw)

omit [NeZero N] in
theorem Grouped.start (h : Grouped T U) : small 1 U := by
  induction h with
  | one hu _ => exact hu.start
  | join hu _ hv _ ih => exact hu.grow hv ih

omit [NeZero N] in
theorem Grouped.cheap (h : Grouped T U) (ht : Schur T) (hh : 2 ≤ (T ∩ U).card) :
    small 0 (T ∪ U) := by
  induction h with
  | @one U hu hn =>
    have he : (T ∩ U).card < U.card := by
      apply card_lt_card
      exact ⟨inter_subset_right,fun hs => hn (eq_of_subset_of_card_le
        (fun _ h => (mem_inter.mp (hs h)).1) (by rw [hu.1,ht.1]))⟩
    rw [hu.1] at he
    exact ht.cheap (by omega) hu.start
  | @join U V hu hv huv iu iv =>
    by_cases h1 : 2 ≤ (T ∩ U).card
    · rw [union_comm U V,← union_assoc,union_comm T V,union_assoc]
      exact hv.grow (shared (by rw [inter_comm];exact huv) subset_union_right) (iu h1)
    by_cases h2 : 2 ≤ (T ∩ V).card
    · rw [← union_assoc,union_comm T U,union_assoc]
      exact hu.grow (shared huv subset_union_right) (iv h2)
    have h3 : (T ∩ (U ∪ V)).card = 2 := by
      rw [inter_union_distrib_left] at hh ⊢
      have := card_union_le (T ∩ U) (T ∩ V)
      omega
    exact ht.cheap h3 (hu.grow huv hv.start)

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem fresh_distinct (hl : fresh s (a::(u ++ [b]))) :
    a.src ≠ b.dst := by
  have hc := (hl.cut (by simp)).2
  have ha := hl.1.member (show a ∈ a::(u ++ [b]) from List.mem_cons_self)
  have hb := hl.1.member (show b ∈ a::(u ++ [b]) by simp)
  intro he
  have he' : b.dst ∈ labels (u ++ [b]) := by rw [labels_snoc];exact mem_union_right _ hb.ends.2.1
  rw [← he] at he'
  have hi := mem_inter.mpr ⟨ha.ends.1,he'⟩
  rw [hc] at hi
  exact ha.ends.2.2 (mem_singleton.mp hi)

theorem first_last_ne (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    a.bag ≠ b.bag := by
  by_cases hn : u = []
  · subst u;rw [legal] at hl;exact (hl.2.1 b rfl).2
  obtain ⟨hp,ht,_,_⟩ := h.parts hl
  obtain ⟨hf,ha⟩ := hp.cut hn
  have hb := (ht.snoc hn).2
  intro he
  rw [he,hb] at ha
  have he' := singleton_inj.mp ha
  obtain ⟨c,u,rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [legal] at hl
  have hc := (hl.2.1 c (by simp)).1
  by_cases hu : u = []
  · subst u
    have hh := ht.1
    rw [List.cons_append,List.nil_append,legal] at hh
    exact (hf.1.member List.mem_cons_self).ends.2.2
      (hc.symm.trans (he'.symm.trans (hh.2.1 b rfl).1.symm))
  have hv := ht.1

  rw [← List.dropLast_append_getLast hu] at hf hv
  have hd : legal s ((c :: u.dropLast) ++ u.getLast hu :: [b]) := by
    rw [← List.cons_append,List.append_assoc] at hv
    exact hv
  exact fresh_distinct hf (hc.symm.trans (he'.symm.trans hd.middle.1.symm))

theorem first_ne (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b])))
    (hc : c ∈ u ++ [b]) : a.bag ≠ c.bag := by
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨z,hz,_,hn,_,_⟩ := h.share hl
    intro he
    rw [he] at hz
    exact hn (mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,hz⟩)
  obtain rfl : c = b := by simpa using hc
  exact first_last_ne h hl

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def fills (s : Finset (ZMod N)) (a : Dart N) (T : Finset (ZMod N)) :=
  Schur T ∧ T \ s = a.bag ∧ a.bag ⊆ available s ∧ ∀ x ∈ T, clean s x

theorem exists_fill (hv : valid s a) (hs : SafeRows s {a.src}) (ht : SafeRows s {a.dst}) :
    ∃ T, fills s a T := by
  obtain ⟨x,F,y⟩ := a
  obtain ⟨hx,hy,hv⟩ := hv
  have h1 := (mem_filter.mp hx).1
  have h2 := (mem_filter.mp hy).1
  have h3 := (mem_available.mp h1).1
  have h4 := (mem_available.mp h2).1
  obtain ⟨hx',hc,hd⟩ := hs x (mem_singleton_self _)
  have hy' := (ht y (mem_singleton_self _)).1
  change x ∈ available s at h1
  change y ∈ available s at h2
  change x ∉ s at h3
  change y ∉ s at h4
  obtain ⟨_,hn,hh⟩ := mem_filter.mp hv
  change x ≠ y at hn
  dsimp only at hh
  rcases hh with ⟨hg,rfl⟩|⟨z,hz,rfl⟩
  · have hg' : Conflict s x y := by unfold Conflict;tauto
    obtain ⟨h5,h6,h7⟩ := hd y h2 hn hg'
    obtain ⟨z,hz,hl⟩ := ((link_conflict h1 h2 hn).mp hg').resolve_right (by tauto)
    have hz' := h7 z hz hl
    obtain ⟨_,hzy,_,_,hzx,_,he⟩ := mem_filter.mp hl
    change z + y = x ∨ z + x = y ∨ y + x = z at he
    change z ≠ y at hzy
    change z ≠ x at hzx
    refine ⟨{x,y,z},⟨by simp [hn,Ne.symm hzx,Ne.symm hzy],x,y,z,rfl,?_⟩,?_,?_,?_⟩
    · unfold Triple;rw [add_comm x y,add_comm x z,add_comm y z];tauto
    · ext w;simp;grind
    · exact insert_subset h1 (singleton_subset_iff.mpr h2)
    · simp [hx',hy',hz']
  obtain ⟨hz,hxy,hxz,hyz,he⟩ := mem_filter.mp hz
  have ht' := (mem_filter.mp hz).1
  have ht'' := (mem_available.mp ht').1
  have hz' := hc {y,z} (Or.inr ⟨y,h2,z,ht',hxy,hxz,hyz,he,rfl⟩) z (by simp)
  refine ⟨{x,y,z},⟨by simp [hn,hxz,hyz],x,y,z,rfl,he⟩,?_,?_,?_⟩
  · ext w;simp;grind
  · exact insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr ht'))
  simp [hx',hy',hz']

def fill (s : Finset (ZMod N)) (a : Dart N) :=
  if h : ∃ T, fills s a T then h.choose else ∅

theorem fill_ok (hv : valid s a) (hs : SafeRows s {a.src}) (ht : SafeRows s {a.dst}) :
    fills s a (fill s a) := by
  unfold fill
  split
  next h => exact h.choose_spec
  next h => exact False.elim (h (exists_fill hv hs ht))

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def full (s : Finset (ZMod N)) (u : List (Dart N)) := u.toFinset.biUnion (fill s)

theorem fills.subset (h : fills s a T) : a.bag ⊆ T := by
  rw [← h.2.1]
  exact sdiff_subset

theorem filled (hl : legal s u) (hs : Arc.safe s u) (ha : a ∈ u) :
    fills s a (fill s a) := fill_ok (hl.member ha) (hs _ ha).1 (hs _ ha).2

theorem full_cons : full s (a::u) = fill s a ∪ full s u := by
  simp [full]

theorem labels_sub (hl : legal s u) (hs : Arc.safe s u) :
    labels u ⊆ full s u := by
  intro z hz
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨a,ha,(filled hl hs (List.mem_toFinset.mp ha)).subset he⟩

theorem labels_eq (hl : legal s u) (hs : Arc.safe s u) :
    full s u \ s = labels u := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨a,ha,by
      rw [← (filled hl hs (List.mem_toFinset.mp ha)).2.1];exact mem_sdiff.mpr ⟨he,hn⟩⟩
  intro hz
  refine mem_sdiff.mpr ⟨labels_sub hl hs hz,?_⟩
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hz
  exact (mem_available.mp ((filled hl hs (List.mem_toFinset.mp ha)).2.2.1 he)).1

theorem grouped (hl : legal s u) (hs : Arc.safe s u) (hn : u ≠ [])
    (h : ∀ a ∈ u, fill s a ≠ T) : Grouped T (full s u) := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    have he := filled hl hs (a := a) List.mem_cons_self
    have hf : Grouped T (fill s a) := .one he.1 (h _ List.mem_cons_self)
    rw [full_cons]
    by_cases hu : u = []
    · simpa [hu,full] using hf
    rw [legal] at hl
    have ht : Arc.safe s u := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    apply Grouped.join hf (ih hl.2.2 ht hu (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    refine ⟨a.dst,mem_inter.mpr ⟨he.subset hl.1.ends.2.1,labels_sub hl.2.2 ht ?_⟩⟩
    obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hu
    rw [labels_cons,(hl.2.1 b rfl).1]
    exact mem_union_left _ (hl.2.2.member List.mem_cons_self).ends.1

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem compress (h : critical s (a :: (u ++ [b]))) (hl : legal s (a :: (u ++ [b]))) :
    small 0 (full s (a :: (u ++ [b]))) := by
  obtain ⟨_,ht,hs,_⟩ := h.parts hl
  have ha := filled hl hs (a := a) List.mem_cons_self
  have hg : Grouped (fill s a) (full s (u ++ [b])) := by
    refine grouped ht.1 ht.2.1 (by simp) ?_
    intro c hc he
    apply first_ne h hl hc
    rw [← ha.2.1,← (filled ht.1 ht.2.1 hc).2.1,he]
  rw [full_cons]
  apply hg.cheap ha.1
  have hi : 2 ≤ (a.bag ∩ labels (u ++ [b])).card := by
    have hh := (h.parts hl).2.2.2
    rw [labels_cons,size_cons] at hh
    have he := ht.2.2
    have hu := card_union_add_card_inter a.bag (labels (u ++ [b]))
    have hc := (hl.member List.mem_cons_self).size
    omega
  exact hi.trans (card_le_card (inter_subset_inter ha.subset (labels_sub ht.1 ht.2.1)))

theorem seed_info (hu : u ∈ seeds s (n+2)) :
    legal s u ∧ Arc.safe s u ∧ small 0 (full s u) := by
  obtain ⟨hu,h⟩ := mem_filter.mp hu
  obtain ⟨hl,hv⟩ := mem_paths.mp hu
  cases u with
  | nil => simp at hl
  | cons a u =>
    have hn : u ≠ [] := by rintro rfl;simp at hl
    rw [← List.dropLast_append_getLast hn] at h hv ⊢
    exact ⟨hv,(h.parts hv).2.2.1,compress h hv⟩

theorem distinct_signs (hl : legal s u) (hs : Arc.safe s u) (hx : x ∈ full s u) :
    -x ∉ full s u := by
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hx
  obtain ⟨_,hn,hq⟩ := (filled hl hs (List.mem_toFinset.mp ha)).2.2.2 x he
  intro hv
  obtain ⟨b,hb,hf⟩ := mem_biUnion.mp hv
  have hg := filled hl hs (List.mem_toFinset.mp hb)
  exact hq (hg.2.2.1 (by rw [← hg.2.1];exact mem_sdiff.mpr ⟨hf,hn⟩))

theorem full_card (hl : legal s u) (hs : Arc.safe s u) :
    (full s u).card ≤ 3*u.length := by
  induction u with
  | nil => simp [full]
  | cons a u ih =>
    rw [full_cons,List.length_cons]
    have he := (filled hl hs (a := a) List.mem_cons_self).1.1
    rw [legal] at hl
    apply (card_union_le _ _).trans
    have := ih hl.2.2 (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    omega

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}


theorem union_limit {ι κ : Type} [DecidableEq κ] {S : Finset ι} {f : ι → Finset κ}
    (h : ∀ i ∈ S, (f i).card ≤ n) : (S.biUnion f).card ≤ S.card*n := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum h

omit [NeZero N] in
theorem forced_card (hu : U.card ≤ h) : (forced U).card ≤ 3*h^2 := by
  have ho : ∀ x y : ZMod N, (Local.options x y).card ≤ 3 :=
    fun x y => (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  apply (union_limit (n := U.card*3) (fun x _ =>
    union_limit (fun y _ => ho x y))).trans
  rw [← mul_assoc,← sq,mul_comm]
  gcongr

def plans (N : ℕ) [NeZero N] (n r : ℕ) := univ.filter (fun U : Finset (ZMod N) =>
  U.card = n ∧ ∃ k ≤ r, Recipe N k U)

theorem mem_plans : U ∈ plans N n r ↔ U.card = n ∧ ∃ k ≤ r, Recipe N k U := by
  simp [plans]

def forcedNext (N : ℕ) [NeZero N] (n r : ℕ) :=
  (plans N n r).biUnion fun U => (forced U).image fun x => insert x U
def freeNext (N : ℕ) [NeZero N] (n r : ℕ) :=
  (plans N n r).biUnion fun U => univ.image fun x => insert x U

theorem expand_recipe (hu : U ∈ plans N (n+1) r) :
    U ∈ forcedNext N n r ∨ ∃ k, r = k+1 ∧ U ∈ freeNext N n k := by
  obtain ⟨hh,k,hk,hr⟩ := mem_plans.mp hu
  cases hr with
  | nil => simp at hh
  | @free i V x hi hx =>
    rw [card_insert_of_notMem hx] at hh
    exact Or.inr ⟨r-1,by omega,mem_biUnion.mpr ⟨V,
      mem_plans.mpr ⟨by omega,i,by omega,hi⟩,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩⟩
  | @fixed i V x hi hx hf =>
    rw [card_insert_of_notMem hx] at hh
    exact Or.inl (mem_biUnion.mpr ⟨V,mem_plans.mpr ⟨by omega,k,hk,hi⟩,
      mem_image.mpr ⟨x,hf,rfl⟩⟩)

theorem forced_next (hn : n ≤ h) :
    (forcedNext N n r).card ≤ (plans N n r).card*(3*h^2) :=
  union_limit fun _ hu => card_image_le.trans (forced_card ((mem_plans.mp hu).1.trans_le hn))

theorem free_next :
    (freeNext N n r).card ≤ (plans N n r).card*N :=
  union_limit fun _ _ => card_image_le.trans (by simp [ZMod.card])

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

theorem plan_count (hn : n ≤ h) (r : ℕ) :
    (plans N n r).card ≤ (1+3*h^2)^n * N^r := by
  induction n generalizing r with
  | zero =>
    have hu : plans N 0 r ⊆ {∅} := fun _ hu =>
      mem_singleton.mpr (card_eq_zero.mp (mem_plans.mp hu).1)
    apply (card_le_card hu).trans
    simp only [card_singleton,pow_zero,one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne N))
  | succ n ih =>
    have hn' : n ≤ h := by omega
    have hf := (forced_next (N := N) (r := r) hn').trans
      (Nat.mul_le_mul_right _ (ih hn' r))
    cases r with
    | zero =>
      have hu : plans N (n+1) 0 ⊆ forcedNext N n 0 := by
        intro U hU
        simpa using expand_recipe hU
      apply ((card_le_card hu).trans hf).trans
      rw [pow_succ]
      simp only [pow_zero,mul_one]
      exact Nat.mul_le_mul_left _ (by omega)
    | succ r =>
      have hu : plans N (n+1) (r+1) ⊆ forcedNext N n (r+1) ∪ freeNext N n r := by
        intro U hU
        simpa using expand_recipe hU
      apply ((card_le_card hu).trans (card_union_le _ _)).trans
      apply (Nat.add_le_add hf (free_next.trans (Nat.mul_le_mul_right _ (ih hn' r)))).trans
      exact le_of_eq (by ring)

def catalog (N : ℕ) [NeZero N] (n : ℕ) :=
  (plans N n (n/2)).filter (fun U => ∀ x ∈ U, -x ∉ U)

theorem catalog_card (hn : n ≤ h) :
    (catalog N n).card ≤ (1+3*h^2)^n * N^(n/2) :=
  (card_filter_le _ _).trans (plan_count hn _)

theorem catalog_mem (hu : small 0 U) (hs : ∀ x ∈ U, -x ∉ U) :
    U ∈ catalog N U.card := by
  obtain ⟨r,hr,he⟩ := hu
  exact mem_filter.mpr ⟨mem_plans.mpr ⟨rfl,r,by omega,hr⟩,hs⟩

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def draw (U : Finset (ZMod N)) : Finset (Dart N) :=
  U.biUnion fun x => U.biUnion fun y => U.image fun z => ⟨x,{x,y,z},y⟩

omit [NeZero N] in
theorem draw_card (U : Finset (ZMod N)) : (draw U).card ≤ U.card^3 := by
  apply (union_limit (n := U.card*U.card) (fun x _ =>
    union_limit (fun y _ => card_image_le))).trans
  exact le_of_eq (by ring)

theorem valid_draw (ha : valid s a) (hs : a.bag ⊆ U) : a ∈ draw U := by
  have hx := hs ha.ends.1
  have hy := hs ha.ends.2.1
  refine mem_biUnion.mpr ⟨a.src,hx,mem_biUnion.mpr ⟨a.dst,hy,?_⟩⟩
  obtain ⟨_,_,he⟩ := mem_filter.mp ha.2.2
  rcases he with ⟨_,hh⟩|⟨z,_,hh⟩
  · exact mem_image.mpr ⟨a.dst,hy,by rw [insert_eq_of_mem (mem_singleton_self _),← hh]⟩
  exact mem_image.mpr ⟨z,hs (by rw [hh];simp),by rw [← hh]⟩

def strings (U : Finset (ZMod N)) : ℕ → Finset (List (Dart N))
  | 0 => {[]}
  | n+1 => (draw U ×ˢ strings U n).image (fun p => p.1 :: p.2)

omit [NeZero N] in
theorem strings_card (U : Finset (ZMod N)) (n : ℕ) :
    (strings U n).card ≤ (U.card^3)^n := by
  induction n with
  | zero => simp [strings]
  | succ n ih =>
    rw [strings,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (draw_card _) ih

theorem strings_mem (hl : legal s u) (hu : labels u ⊆ U) : u ∈ strings U u.length := by
  induction u with
  | nil => simp [strings]
  | cons a u ih =>
    rw [labels_cons,union_subset_iff] at hu
    rw [legal] at hl
    rw [List.length_cons,strings]
    exact mem_image.mpr ⟨⟨a,u⟩,mem_product.mpr ⟨valid_draw hl.1 hu.1,ih hl.2.2 hu.2⟩,rfl⟩

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

def premium (d C : ℝ) (m : ℕ) := 4*C^2*(1+beta d m*d)

omit [NeZero m] in
theorem step_cost (hd : 0 < d) (ha : valid s a) :
    mass d C m a.bag * d^(a.bag.card-1) ≤ premium d C m := by
  have hc := ha.size
  have hb := beta_nonneg hd m
  unfold mass premium
  rcases (show a.bag.card = 2 ∨ a.bag.card = 3 by omega) with h|h
  · rw [h]
    norm_num
    field_simp
    nlinarith [show 0 ≤ C^2*(beta d m*d) by positivity]
  rw [h]
  norm_num
  field_simp
  nlinarith

omit [NeZero m] in
theorem walk_cost (hd : 0 < d) (hl : legal s u) :
    Arc.weight d C m u * d^(Arc.size u) ≤ premium d C m ^ u.length := by
  induction u with
  | nil => simp [Arc.weight,Arc.size]
  | cons a u ih =>
    rw [legal] at hl
    rw [size_cons,weight_cons,pow_add,mul_mul_mul_comm,List.length_cons,pow_succ']
    have hb := beta_nonneg hd m
    exact mul_le_mul (step_cost hd hl.1) (ih hl.2.2)
      (mul_nonneg (Arc.weight_nonneg hd _) (by positivity)) (by unfold premium;positivity)

def ticket (d : ℝ) (U X : Finset (ZMod N)) (s : Finset (ZMod N)) :=
  (1/d)^(U \ X).card * indicator (fun s => X ⊆ s ∧ U \ X ⊆ available s) s

def prize (d : ℝ) (U s : Finset (ZMod N)) :=
  ∑ X ∈ U.powerset, ticket d U X s

theorem ticket_pos (hd : 0 < d) (U X s : Finset (ZMod N)) : 0 ≤ ticket d U X s := by
  unfold ticket indicator;split <;> positivity

theorem prize_pos (hd : 0 < d) (U s : Finset (ZMod N)) : 0 ≤ prize d U s :=
  sum_nonneg fun _ _ => ticket_pos hd _ _ _

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem support_price (hd : 0 < d) (hl : legal s u) (hs : Arc.safe s u) :
    (1/d)^(labels u).card ≤ prize d (full s u) s := by
  let U := full s u
  let X := U ∩ s
  have he : U \ X = labels u := by
    rw [← labels_eq hl hs]
    ext z
    simp only [U,X,mem_sdiff,mem_inter]
    tauto
  have hq : X ⊆ s ∧ U \ X ⊆ available s := by
    refine ⟨inter_subset_right,?_⟩
    rw [he]
    intro z hz
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    exact (filled hl hs (List.mem_toFinset.mp ha)).2.2.1 hz
  have hh : ticket d U X s = (1/d)^(labels u).card := by
    unfold ticket indicator
    split
    · rw [he,mul_one]
    next h => exact False.elim (h hq)
  rw [← hh]
  exact single_le_sum (fun Y _ => ticket_pos hd U Y s)
    (mem_powerset.mpr (show X ⊆ U from inter_subset_left))

omit [NeZero m] in
theorem seed_price (hd : 1 ≤ d) (hu : u ∈ seeds s (n+2)) :
    Arc.weight d C m u ≤ premium d C m ^ (n+2) * prize d (full s u) s := by
  have hd' : 0 < d := by linarith
  have hb := beta_nonneg hd' m
  obtain ⟨hl,hs,_⟩ := seed_info hu
  have he := (mem_paths.mp (mem_filter.mp hu).1).1
  have hw := walk_cost (C := C) (m := m) hd' hl
  rw [he] at hw
  have hh : (labels u).card ≤ Arc.size u :=
    (mem_filter.mp hu).2.1.resolve_left (not_not.mpr hs)
  apply le_trans _ (mul_le_mul_of_nonneg_left (support_price hd' hl hs)
    (by unfold premium;positivity))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hh) (Arc.weight_nonneg hd' _)).trans hw

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

theorem cat_size (hu : U ∈ catalog N h) : U.card = h :=
  (mem_plans.mp (mem_filter.mp hu).1).1

set_option maxHeartbeats 800000 in
omit [NeZero m] in
theorem seed_sum (hd : 1 ≤ d) (hn : 3*(n+2) ≤ h) :
    seedCost s (n+2) d C m ≤
      premium d C m ^ (n+2) * ((h:ℝ)^3)^(n+2) *
        ∑ k ∈ range (h+1), ∑ U ∈ catalog N k, prize d U s := by
  have hd' : 0 < d := by linarith
  have hb := beta_nonneg hd' m
  have hr : ∀ u ∈ seeds s (n+2), (full s u).card ∈ range (h+1) := by
    intro u hu
    obtain ⟨hl,hs,_⟩ := seed_info hu
    have he := full_card hl hs
    rw [(mem_paths.mp (mem_filter.mp hu).1).1] at he
    exact mem_range.mpr (Nat.lt_succ_of_le (he.trans hn))
  unfold seedCost
  rw [← sum_fiberwise_of_maps_to (g := fun u => (full s u).card) hr,mul_sum]
  apply sum_le_sum
  intro k hk
  let L := (seeds s (n+2)).filter (fun u => (full s u).card = k)
  have he : ∀ u ∈ L, full s u ∈ catalog N k := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hl,hs,hc⟩ := seed_info hu
    rw [← he]
    exact catalog_mem hc (fun _ hx => distinct_signs hl hs hx)
  rw [← sum_fiberwise_of_maps_to (g := full s) he,mul_sum]
  apply sum_le_sum
  intro U hU
  let Z := L.filter (fun u => full s u = U)
  have hs : Z ⊆ strings U (n+2) := by
    intro u hu
    obtain ⟨hv,heq⟩ := mem_filter.mp hu;rw [← heq]
    have hh : u ∈ seeds s (n+2) := (mem_filter.mp hv).1
    obtain ⟨hl,hs,_⟩ := seed_info (n := n) (s := s) hh
    rw [← (mem_paths.mp (mem_filter.mp hh).1).1]
    exact strings_mem hl (labels_sub hl hs)
  apply le_trans (sum_le_sum (g := fun _ => premium d C m ^ (n+2) * prize d U s) ?_)
  · rw [sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (Z.card:ℝ)]
    have hc : (Z.card:ℝ) ≤ ((h:ℝ)^3)^(n+2) := by
      have hle := (cat_size hU).trans_le (Nat.le_of_lt_succ (mem_range.mp hk))
      exact_mod_cast (card_le_card hs).trans ((strings_card U _).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hle _) _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by unfold premium;positivity)) (prize_pos hd' _ _)
  intro u hu
  obtain ⟨hv,heq⟩ := mem_filter.mp hu;rw [← heq]
  exact seed_price (n := n) (s := s) hd (mem_filter.mp hv).1

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

variable {τ err : ℕ → ℝ} {Nlog δ jump B : ℝ}

structure Guard (G : ℕ → Finset (ZMod N) → Prop) (j h : ℕ) (d B ε : ℝ) : Prop where
  positive : 0 < d
  scale : 1 ≤ B
  cost : ∀ U : Finset (ZMod N), U.card ≤ h → (∀ x ∈ U, -x ∉ U) → ∀ X, X ⊆ U →
    restricted G (ticket d U X) j 0 ∅ ≤ (2*B/√N)^U.card * exp ε

theorem guard (hg : OrbitGuard G τ err Nlog δ jump (2*h) j)
    (hd : 0 < d) (hb : 1 ≤ B) (ht : j*exp (-Nlog+δ+3*(2*h:ℕ)*jump+2*τ j) ≤ 1)
    (hx : j*exp (-Nlog+δ+3*(2*h:ℕ)*jump) ≤ B/√N)
    (hy : exp (-3*τ j)/d ≤ B/√N) :
    Guard G j h d B (∑ i ∈ range j, err i) := by
  let ν := -Nlog+δ+3*(2*h:ℕ)*jump
  let ε := ∑ i ∈ range j, err i
  refine ⟨hd,hb,?_⟩
  intro U hu hs X hX
  let Y := U \ X
  have he : X ∪ Y = U := by
    ext x;have hx' : x ∈ X → x ∈ U := fun h => hX h
    simp [Y];tauto
  have hc : X.card + Y.card = U.card := by
    rw [← card_union_of_disjoint (show Disjoint X Y from disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)),he]
  have ho : orbitCoeff X Y ∅ = 3*(U.card:ℝ) := by
    simp only [orbitCoeff,pending,sdiff_empty,he]
    calc
      _ = ∑ _x ∈ U, (3:ℝ) := sum_congr rfl (fun x hx => by simp [orbitWeight,hs x hx])
      _ = _ := by simp [mul_comm]
  have hp := hg.probability X Y (by rw [he];omega)
  dsimp only at hp
  rw [he] at hp
  have hm : (missing U).card ≤ U.card := (card_le_card sdiff_subset).trans card_image_le
  have ha : (1+j*exp (ν+2*τ j))^(missing U).card ≤ (2:ℝ)^U.card :=
    (pow_le_pow_left₀ (by positivity) (by change j*exp (ν+2*τ j) ≤ 1 at ht;linarith) _).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hi : (1/d)^Y.card*table X Y j (τ j) ν ε =
      ((j*exp ν)^X.card * (exp (-3*τ j)/d)^Y.card)*exp ε := by
    unfold table
    rw [ho,← hc,Nat.cast_add,mul_pow,div_pow,div_pow,one_pow,← exp_nat_mul,← exp_nat_mul]
    rw [show ε + X.card*ν + (3*(X.card:ℝ) - 3*(X.card + (Y.card:ℝ)))*τ j =
      X.card*ν + Y.card*(-3*τ j) + ε by ring,exp_add,exp_add]
    ring
  unfold ticket
  rw [restricted_scale]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1/d)^Y.card)).trans
  rw [← mul_assoc,hi]
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hx X.card)
    (pow_le_pow_left₀ (by positivity) hy Y.card) (by positivity) (by positivity)
  rw [← pow_add,hc] at hh
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hh (exp_pos ε).le)
    ha (by positivity) (by positivity)).trans
  rw [mul_comm _ ((2:ℝ)^_),← mul_assoc,← mul_pow,← mul_div_assoc]

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

variable {B ε : ℝ}

theorem Guard.prize (H : Guard G j h d B ε) (hu : U ∈ catalog N k) (hk : k ≤ h) :
    restricted G (Generate.prize d U) j 0 ∅ ≤ (4*B/√N)^k*exp ε := by
  have he := cat_size hu
  unfold Generate.prize
  rw [restricted_sum G U.powerset (ticket d U)]
  apply le_trans (sum_le_sum fun X hX =>
    H.cost U (he.trans_le hk) (mem_filter.mp hu).2 X (mem_powerset.mp hX))
  rw [sum_const,nsmul_eq_mul,card_powerset,he,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  rw [show 2 * (2*B/√N) = 4*B/√N by ring]

theorem Guard.level (H : Guard G j h d B ε) (hk : k ≤ h) :
    restricted G (fun s => ∑ U ∈ catalog N k, Generate.prize d U s) j 0 ∅ ≤
      ((1+3*(h:ℝ)^2)*(4*B))^h * exp ε := by
  have hs := H.scale
  have hp : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N)))
  have ht : (N:ℝ)^(k/2) ≤ (√(N:ℝ))^k := by
    calc
      _ = (√(N:ℝ))^(2*(k/2)) := by rw [pow_mul,Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_right₀ hp (by omega)
  rw [restricted_sum G (catalog N k) (Generate.prize d)]
  apply le_trans (sum_le_sum fun U hU => H.prize hU hk)
  rw [sum_const,nsmul_eq_mul]
  have hc : ((catalog N k).card:ℝ) ≤ (1+3*(h:ℝ)^2)^k*(√(N:ℝ))^k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
    exact_mod_cast catalog_card (N := N) hk
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (4*B/√N)^k*exp ε)).trans
  rw [← mul_assoc,mul_assoc _ ((√(N:ℝ))^k),← mul_pow _ _ k,
    mul_div_cancel₀ _ (show √(N:ℝ) ≠ 0 by linarith),← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith [sq_nonneg (h:ℝ)]) hk)
    (exp_pos ε).le

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

variable {B ε : ℝ}

def budget (h : ℕ) (B ε : ℝ) :=
  ((h:ℝ)+1) * (((1+3*(h:ℝ)^2)*(4*B))^h * exp ε)

def batchRate (h k m : ℕ) (d C B ε : ℝ) :=
  (1+premium d C m * (h:ℝ)^3)^(k+1) * budget h B ε

theorem Guard.total (H : Guard G j h d B ε) :
    restricted G (fun s => ∑ k ∈ range (h+1), ∑ U ∈ catalog N k, Generate.prize d U s) j 0 ∅ ≤
      budget h B ε := by
  rw [restricted_sum G _ (fun k s => ∑ U ∈ catalog N k, Generate.prize d U s)]
  apply le_trans (sum_le_sum fun _ hk => H.level (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp [budget]

omit [NeZero m] in
theorem Guard.seed (H : Guard G j h d B ε) (hd : 1 ≤ d) (hn : n < k)
    (hh : 3*(k+1) ≤ h) :
    restricted G (fun s => seedCost s (n+2) d C m) j 0 ∅ ≤ batchRate h k m d C B ε := by
  have hb := beta_nonneg H.positive m
  have hp := H.positive
  have hs := H.scale
  have hu : 0 ≤ premium d C m := by unfold premium;positivity
  apply (restricted_mono G (fun s => seed_sum (s := s) (n := n) (m := m)
    (C := C) (h := h) hd (by omega)) j 0 ∅).trans
  rw [restricted_scale G (fun s => ∑ k ∈ range (h+1),
    ∑ U ∈ catalog N k, Generate.prize d U s),← mul_pow]
  apply (mul_le_mul_of_nonneg_left H.total (by positivity)).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) _).trans
      (pow_le_pow_right₀ (by simp;positivity) (by omega)))
    (by unfold budget;positivity)

omit [NeZero m] in
theorem Guard.batch (H : Guard G j h d B ε) (hd : 1 ≤ d) (hh : 3*(k+1) ≤ h) :
    restricted G (fun s => ∑ n ∈ range k, seedCost s (n+2) d C m) j 0 ∅ ≤
      k * batchRate h k m d C B ε := by
  rw [restricted_sum G _ (fun n s => seedCost s (n+2) d C m)]
  apply le_trans (sum_le_sum fun _ hn => H.seed (m := m) (C := C) hd (mem_range.mp hn) hh)
  simp

end Generate

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

open Auxiliary Witness
variable {w : ℕ} {δ p z price B : ℝ} {U : Config}

def level (k : ℕ) := 3*(lengthCap k + 1)

def inflation (N j k : ℕ) (U : Config) :=
  -log N+U.a+3*(2*level k:ℕ)*((j:ℝ)/N)

def errorCost (N j k : ℕ) (U : Config) :=
  j*orbitError N j (2*level k) U.B U.a (overlap U.h U.R)

def allowance (N j m k : ℕ) (U : Config) (d C A B : ℝ) :=
  (lengthCap k:ℝ) * (1+2*A)^(lengthCap k) *
  (2*A*anomalyPrice N j U + lengthCap k *
    Generate.batchRate (level k) (lengthCap k) m d C B (errorCost N j k U))

structure Cylinder (N j k : ℕ) (U : Config) (d B : ℝ) : Prop where
  local_bound : affordable N j U
  scale : 1 ≤ B
  enough : j*exp (inflation N j k U + 2*time N j) ≤ 1
  selected : j*exp (inflation N j k U) ≤ B/√N
  available : exp (-3*time N j)/d ≤ B/√N

theorem effective_bound (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    Arc.Bound s d C (S.power+1) m := by
  let F := S.F.host hs.1 hs.2.1
  have hd := F.positive
  have he : 0 ≤ S.F.E := by
    obtain ⟨v,hv⟩ := F.nonempty
    exact (Nat.cast_nonneg _).trans (F.degrees v hv).1
  have ht := S.F.cap
  have hβ := beta_nonneg hd m
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d :=
    by simpa only [← S.cost] using S.width
  have ha : rowCap d C S.F.E S.F.D m ≤ ((S.power:ℝ)+1) := by
    unfold rowCap
    rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
      (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
    rw [div_le_iff₀ hd]
    nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]
  exact Arc.bounded hd (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha

omit [NeZero m] in
theorem cylinder (S : FinalScale N j w m k U p d b δ C price z) (H : Cylinder N j k U d B) :
    Generate.Guard (U.guarded N) j (level k) d B (errorCost N j k U) := by
  have G := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  have hg := Generate.guard (G.guard le_rfl (2*level k)) S.F.box.positive H.scale
    H.enough H.selected H.available
  simpa only [Config.guarded,errorCost,sum_const,card_range,nsmul_eq_mul] using hg

theorem return_estimate (S : FinalScale N j w m k U p d b δ C price z)
    (H : Cylinder N j k U d B) :
    restricted (U.guarded N) (fun s => returns s d C m (lengthCap k)) j 0 ∅ ≤
      allowance N j m k U d C (S.power+1) B := by
  let A : ℝ := S.power+1
  let l := lengthCap k
  have hd := S.F.box.positive
  have hd' : 1 ≤ d := by
    linarith [S.horizon,log_le_sub_one_of_pos (by positivity : 0 < 1+d)]
  have hA : 0 ≤ A := by unfold A;positivity
  let g := fun s : Finset (ZMod N) => ∑ n ∈ range l, Arc.seedCost s (n+2) d C m
  calc
    _ ≤ restricted (U.guarded N) (fun s => l*(1+2*A)^l * Arc.source s l d C A m) j 0 ∅ := by
      apply restricted_last
      intro s hs
      rw [zero_add] at hs
      exact (effective_bound S hs).total hA
    _ ≤ _ := by
      rw [restricted_scale _ (fun s => Arc.source s l d C A m)]
      unfold Arc.source
      rw [Local.add _ (fun s => 2*A*badRows s) g,restricted_scale _ badRows]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (anomaly S H.local_bound) (by positivity))
        ((cylinder S H).batch hd' le_rfl)) (by positivity)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


open Auxiliary Witness
variable {w : ℕ} {δ p z price B : ℝ} {U : Config}

def scalar (N j m k : ℕ) (U : Config) (d C A B : ℝ) :=
  multiplier d A (minimum N j U.a) k *
    ((1+A)*anomalyPrice N j U + rate d A k * allowance N j m k U d C A B)

theorem comparison (S : FinalScale N j w m k U p d b δ C price z)
    (H : Cylinder N j k U d B)
    (hs : scalar N j m k U d C (S.power+1) B ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      bill N j U d C (S.power+1) m k ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  unfold bill
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (return_estimate S H)
    (by unfold rate collisionFactor directFactor premium countCap;positivity)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_numbers
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      ∃ B, Walk.Cylinder (2*(k+1)) (cutoff r k) (depth k) (U k) (d k) B ∧
        Walk.scalar (2*(k+1)) (cutoff r k) (M k) (depth k) (U k)
          (d k) (C k) (S.power+1) B ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_returns r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,B,H,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,H.local_bound,Walk.comparison S H hs⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

def excluded (N j h : ℕ) (R : ℝ) : ℝ := (54*target N j h 1 4 R+2:ℕ)
def defects (N j h : ℕ) (R : ℝ) : ℝ := (54*target N j h 1 7 R+12:ℕ)
def rejected (N j h : ℕ) (R : ℝ) : ℝ := (3*(3*(54*target N j h 1 6 R+10))+8:ℕ)
def upperD (N j : ℕ) (a : ℝ) := Row.r N j * maximum N j a
def upperH (N j : ℕ) (a : ℝ) := 5*(maximum N j a)^2/N

theorem doubled (hs : caps B h R j s) (x : ZMod N) :
    (witnessMask x s).card ≤ 3*(54*target N j h 1 6 R+10) := by
  have ht : witnessMask x s ⊆ found x false s ∪ (found (-x) false s ∪ found (-x) true s) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    rcases hb with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa [affine,sub_eq_add_neg] using h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,by
      simp only [affine,ite_true]
      rw [show -(y+y+ -x) = x-(y+y) by abel]
      exact h⟩))
  apply (card_le_card ht).trans
  have H := hs.2.2.2
  apply (card_union_le _ _).trans
  have hh := Nat.add_le_add (H x).2.2.2 ((card_union_le _ _).trans
    (Nat.add_le_add (H (-x)).2.2.2 (H (-x)).2.2.1))
  omega

omit [NeZero N] in
theorem weight (L : Row N) : 1 ≤ L.weight := by
  unfold Row.weight
  cases L.kind <;> norm_num

theorem counts (hq : available s ≠ ∅) (ht : tight j s a) (ha : a ≤ 1)
    (L : Row N) (hl : L.active s) :
    L.D s ≤ upperD N j a ∧ L.H s ≤ upperH N j a := by
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hq)
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he := ((row_below L hl j).trans ht.1).trans ha
  have hu := L.first_scale ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
  have hz := L.second_scale ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
  have hd : 0 ≤ L.D s := by rw [L.D_count];positivity
  have hh : 0 ≤ L.H s := by rw [L.H_count];positivity
  have hw := weight L
  have hm := (available_bounds ht hq).2
  constructor
  · exact (le_mul_of_one_le_left hd hw).trans (((div_le_iff₀ hp).mp hu).trans
      (mul_le_mul_of_nonneg_left hm (by unfold Row.r;positivity)))
  have hz' : L.weight*(N:ℝ)*L.H s ≤ 5*((available s).card:ℝ)^2 := by
    have hl' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hz
    rw [show L.weight*√(N:ℝ)*L.H s*√(N:ℝ) =
      L.weight*(N:ℝ)*L.H s by rw [show L.weight*√(N:ℝ)*L.H s*√(N:ℝ) =
        L.weight*√(N:ℝ)^2*L.H s by ring,sq_sqrt hn.le]] at hl'
    exact hl'
  rw [upperH,le_div_iff₀ hn]
  apply le_trans _ (hz'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hm _) (by norm_num)))
  rw [mul_comm L.weight,mul_right_comm]
  nlinarith [mul_le_mul_of_nonneg_right hw (mul_nonneg hn.le hh)]

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

structure DayData where
  N : ℕ
  B : ℕ
  q : ℝ
  Q : ℝ
  Y : ℝ
  D : ℝ
  H : ℝ
  V : ℝ
  K : ℝ
  W : ℝ
  δ : ℝ

def data (N j B h : ℕ) (a R δ : ℝ) : DayData :=
  ⟨N,B,minimum N j a,maximum N j a,excluded N j h R,upperD N j a,upperH N j a,overlap h R,
    defects N j h R,rejected N j h R,δ⟩

namespace DayData
variable (T : DayData)

def first (A : ℝ) := 3*√(T.N:ℝ)*(8*(A+T.D*T.δ)/T.q^1) + 3/√(T.N:ℝ)
def second (A : ℝ) := 3*((T.N:ℝ)/2)*(8*(A+T.H*T.δ)/T.q^2)
def expD := T.H/T.q + T.δ*T.D
def expH := (2*T.δ)*T.H
def taylor (X : ℝ) (l : ℕ) (A : ℝ) := 12*T.δ*(A/T.q^l + X/T.q^l*T.δ)
def tol := √(T.N:ℝ) * (T.V+7*((T.B:ℝ)+2)+7) / T.q
def offset := T.Y * (√(T.N:ℝ)*T.δ) / (T.q-T.Y)
def ordinary := 2*T.tol + T.offset

def priceD :=
  3*√(T.N:ℝ)*(T.taylor T.D 1 T.expD + T.W/T.q^2) +
    3*(T.D*T.ordinary + (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2))*(√(T.N:ℝ)*T.δ))/T.q +
    2*T.first (T.D+3)/T.q

def priceH :=
  3*((T.N:ℝ)/2)*(T.taylor T.H 2 T.expH +
    (T.H*((16*((T.B:ℝ)+2)+8)/T.q)+4*T.δ)/T.q^2) +
    3*√(T.N:ℝ)*(T.H*T.ordinary + (T.K+6)*(√(T.N:ℝ)*T.δ))/T.q^2 +
    2*T.second T.H/T.q

def priceLog := 2*T.δ^2+(T.tol+T.offset)/√(T.N:ℝ)+3/(2*T.N)

structure Check (j : ℕ) (J v e : ℝ) : Prop where
  room : T.Y < T.q
  scale : Row.r T.N j + 4/T.q ≤ T.δ
  half : T.δ ≤ 1/2
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  Dcap : T.first (3*T.V+fall T.B) ≤ J
  Hcap : T.second (6*T.δ*T.Q) ≤ J
  Lcap : logCap T.N j T.δ ≤ J
  Dvar : J*T.first T.expD ≤ v
  Hvar : J*T.second T.expH ≤ v
  Lvar : J*logCap T.N j T.δ ≤ v
  Derr : T.priceD ≤ e
  Herr : T.priceH ≤ e
  Lerr : T.priceLog ≤ e

end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}

structure Ready (T : DayData) [NeZero T.N] (s : Finset (ZMod T.N)) : Prop where
  q : 0 < T.q
  lower : T.q ≤ (available s).card
  upper : ((available s).card:ℝ) ≤ T.Q
  room : T.Y < T.q
  excluded : ((available s \ ordinarySet s).card:ℝ) ≤ T.Y
  overlap : 0 ≤ T.V
  positive : 0 ≤ T.δ
  records : ∀ L : Row T.N, L.active s → L.D s ≤ T.D ∧ L.H s ≤ T.H ∧
    ((L.rejected s).card:ℝ) ≤ T.W ∧ ((oppositePairs L.root s).card:ℝ) ≤ T.K

theorem Ready.ord (F : Ready T u) : T.q-T.Y ≤ (ordinarySet u).card := by
  have hi := F.lower
  have he := F.excluded
  have hh : ((available u \ ordinarySet u).card:ℝ)+(ordinarySet u).card = (available u).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show ordinarySet u ⊆ available u from filter_subset _ _)
  linarith

theorem Ready.tol (F : Ready T u) : tolerance u T.B T.V ≤ T.tol := by
  have hv := F.overlap
  have hq := F.q
  unfold tolerance DayData.tol
  gcongr
  exact F.lower

theorem Ready.offset (F : Ready T u) : exceptionPrice u T.δ ≤ T.offset := by
  have hd := F.positive
  have ho := sub_pos.mpr F.room
  have he := F.excluded
  have hy := le_trans (Nat.cast_nonneg _) he
  unfold exceptionPrice DayData.offset
  gcongr
  exact F.ord

theorem Ready.ordinary (F : Ready T u) : ordinaryPrice u T.B T.V T.δ ≤ T.ordinary :=
  add_le_add (mul_le_mul_of_nonneg_left F.tol (by norm_num)) F.offset

theorem Ready.logarithm (F : Ready T u) : logPrice u T.B T.V T.δ ≤ T.priceLog :=
  add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add F.tol F.offset)
    (by positivity))) le_rfl

theorem Ready.first (F : Ready T u) (hl : L.active u) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    L.firstPrice u T.δ x ≤ T.first y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hw := L.cap
  have hw' := L.positive
  have hu := (F.records L hl).1
  have hp : 0 ≤ L.D u := by rw [L.D_count];positivity
  have ht := hp.trans hu
  have hs := hx.trans hy
  unfold Row.firstPrice DayData.first
  gcongr

theorem Ready.second (F : Ready T u) (hl : L.active u) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    L.secondPrice u T.δ x ≤ T.second y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hw := L.cap
  have hw' := L.positive
  have hu := (F.records L hl).2.1
  have hp : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ht := hp.trans hu
  have hs := hx.trans hy
  unfold Row.secondPrice DayData.second
  gcongr

end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.firstStep (F : Ready T u) (hl : L.active u) :
    L.firstPrice u T.δ (L.H u/(available u).card+T.δ*L.D u) ≤ T.first T.expD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hD := (F.records L hl).1
  have hH := (F.records L hl).2.1
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.first hl (by positivity)
  have hg := hv.trans hH
  unfold expD
  gcongr

theorem Ready.secondStep (F : Ready T u) (hl : L.active u) :
    L.secondPrice u T.δ (2*T.δ*L.H u) ≤ T.second T.expH := by
  have hd := F.positive
  have hH := (F.records L hl).2.1
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.second hl (by positivity)
  unfold expH
  gcongr

theorem Ready.taylor (F : Ready T u) (X : Finset (ZMod T.N) → ℝ)
    {Y x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (h₁ : 0 ≤ X u) (h₂ : X u ≤ Y) (l : ℕ) :
    taylorPrice X l u T.δ x ≤ T.taylor Y l y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hh := hx.trans hy
  have he := h₁.trans h₂
  unfold taylorPrice DayData.taylor
  rw [abs_of_nonneg (by positivity : 0 ≤ X u/((available u).card:ℝ)^l)]
  gcongr

theorem Ready.dTaylor (F : Ready T u) (hl : L.active u) :
    taylorPrice L.D 1 u T.δ (L.H u/(available u).card+T.δ*L.D u) ≤ T.taylor T.D 1 T.expD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hD := (F.records L hl).1
  have hH := (F.records L hl).2.1
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.taylor L.D (by positivity) _ hu hD
  have hg := hv.trans hH
  unfold expD
  gcongr

theorem Ready.hTaylor (F : Ready T u) (hl : L.active u) :
    taylorPrice L.H 2 u T.δ (2*T.δ*L.H u) ≤ T.taylor T.H 2 T.expH := by
  have hd := F.positive
  have hH := (F.records L hl).2.1
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.taylor L.H (by positivity) _ hv hH
  unfold expH
  gcongr
end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.firstError (F : Ready T u) (hl : L.active u) :
    L.uPrice u T.B T.V T.δ ≤ T.priceD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hw := L.cap
  have hw' := L.positive
  obtain ⟨hD,hH,hW,hK⟩ := F.records L hl
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hz : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ := F.dTaylor hl
  have h₂ := F.first hl (show 0 ≤ L.D u + 3 by positivity) (add_le_add hD (le_refl 3))
  have h₃ : 3*(3*((T.B:ℝ)+2)+2) ≤
      T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2) := by linarith
  have h₄ : 0 ≤ T.first (T.D+3) := by unfold DayData.first;positivity
  have h₅ : 0 ≤ T.taylor T.D 1 T.expD := by unfold DayData.taylor expD;positivity
  have h₆ : 0 ≤ L.firstPrice u T.δ (L.D u+3) := by unfold Row.firstPrice;positivity
  have h₇ : 0 ≤ taylorPrice L.D 1 u T.δ (L.H u/(available u).card + T.δ*L.D u) :=
    by unfold taylorPrice;positivity
  unfold Row.uPrice priceD
  gcongr

theorem Ready.secondError (F : Ready T u) (hl : L.active u) :
    L.zPrice u T.B T.V T.δ ≤ T.priceH := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hw := L.cap
  have hw' := L.positive
  obtain ⟨hD,hH,hW,hK⟩ := F.records L hl
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hz : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ := F.hTaylor hl
  have h₂ := F.second hl hz hH
  have h₄ : 0 ≤ T.second T.H := by unfold DayData.second;positivity
  have h₅ : 0 ≤ T.taylor T.H 2 T.expH := by unfold DayData.taylor expH;positivity
  have h₆ : 0 ≤ L.secondPrice u T.δ (L.H u) := by unfold Row.secondPrice;positivity
  have h₇ : 0 ≤ taylorPrice L.H 2 u T.δ (2*T.δ*L.H u) := by unfold taylorPrice;positivity
  unfold Row.zPrice priceH
  gcongr

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


def regular {x : ZMod T.N} (hx : x ∈ ordinarySet u) : Row T.N :=
  ⟨.ordinary,x,available_ne_zero (mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2.1]⟩

theorem active {x : ZMod T.N} (hx : x ∈ ordinarySet u) : (regular hx).active u :=
  ⟨(mem_available.mp (mem_filter.mp hx).1).1,Or.inr (mem_filter.mp hx).2.2⟩

theorem Ready.rawD (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    rawUCap u x ≤ T.first (T.D+3) := by
  let L := regular hx
  have hl := active hx
  have hp : 0 ≤ d2 (link x) u := by rw [d2_count];positivity
  have hh : d2 (link x) u ≤ T.D := (F.records L hl).1
  have hd := F.positive
  apply le_trans _ (F.first hl (show 0 ≤ d2 (link x) u + 3 by positivity)
    (add_le_add hh (le_refl 3)))
  simp only [Row.firstPrice,regular,Row.weight,Row.D,Row.edges,one_mul,pow_one,rawUCap]
  rw [mul_div_assoc]
  gcongr
  nlinarith [mul_nonneg hp hd]

theorem Ready.rawH (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    rawZCap u x ≤ T.second T.H := by
  let L := regular hx
  have hl := active hx
  have hp : 0 ≤ L.H u := by rw [L.H_count];positivity
  have hh := (F.records L hl).2.1
  have hd := F.positive
  apply le_trans _ (F.second hl hp hh)
  change 5*(T.N:ℝ)/2 * L.H u/((available u).card:ℝ)^2 ≤ _
  unfold Row.secondPrice
  have he : L.weight = 1 := rfl
  rw [he,one_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg T.N) hp,
    mul_nonneg (Nat.cast_nonneg T.N) (mul_nonneg hp hd)]

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


set_option maxHeartbeats 750000 in
theorem Ready.ordinaryD (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    uPrice u T.B T.V T.δ x ≤ T.priceD := by
  let L := regular hx
  have hl := active hx
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hD : d2 (link x) u ≤ T.D := (F.records L hl).1
  have hH : twiceD3 (link x) u ≤ T.H := (F.records L hl).2.1
  have hW : ((missed u x).card:ℝ) ≤ T.W := (F.records L hl).2.2.1
  have hK : ((oppositePairs x u).card:ℝ) ≤ T.K := (F.records L hl).2.2.2
  have hu : 0 ≤ d2 (link x) u := by rw [d2_count];positivity
  have hz : 0 ≤ twiceD3 (link x) u := by rw [d3_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ : uTaylor u T.δ x ≤ T.taylor T.D 1 T.expD := F.dTaylor hl
  have h₂ := F.rawD hx
  have h₃ : T.V+7*((T.B:ℝ)+2)+3 ≤
      T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2) := by linarith
  have h₄ : 0 ≤ T.first (T.D+3) := by unfold DayData.first;positivity
  have h₅ : 0 ≤ T.taylor T.D 1 T.expD := by unfold DayData.taylor expD;positivity
  have h₆ : 0 ≤ rawUCap u x := by unfold rawUCap;positivity
  have h₇ : 0 ≤ uTaylor u T.δ x := by unfold uTaylor taylorPrice;positivity
  unfold uPrice priceD
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    rw [← one_mul (√(T.N:ℝ))]
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    rw [← one_mul (d2 (link x) u * ordinaryPrice u T.B T.V T.δ + (T.V+7*((T.B:ℝ)+2)+3)*(√(T.N:ℝ)*T.δ))]
  gcongr <;> norm_num

set_option maxHeartbeats 750000 in
theorem Ready.ordinaryH (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    zPrice u T.B T.V T.δ x ≤ T.priceH := by
  let L := regular hx
  have hl := active hx
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hD : d2 (link x) u ≤ T.D := (F.records L hl).1
  have hH : twiceD3 (link x) u ≤ T.H := (F.records L hl).2.1
  have hW : ((missed u x).card:ℝ) ≤ T.W := (F.records L hl).2.2.1
  have hK : ((oppositePairs x u).card:ℝ) ≤ T.K := (F.records L hl).2.2.2
  have hu : 0 ≤ d2 (link x) u := by rw [d2_count];positivity
  have hz : 0 ≤ twiceD3 (link x) u := by rw [d3_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ : zTaylor u T.δ x ≤ T.taylor T.H 2 T.expH := F.hTaylor hl
  have h₂ := F.rawH hx
  have h₄ : 0 ≤ T.second T.H := by unfold DayData.second;positivity
  have h₅ : 0 ≤ T.taylor T.H 2 T.expH := by unfold DayData.taylor expH;positivity
  have h₆ : 0 ≤ rawZCap u x := by unfold rawZCap;positivity
  have h₇ : 0 ≤ zTaylor u T.δ x := by unfold zTaylor taylorPrice;positivity
  unfold zPrice priceH
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    rw [← one_mul ((T.N:ℝ)/2)]
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    arg 1
    rw [← one_mul (√(T.N:ℝ))]
  gcongr <;> norm_num

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.capD (F : Ready T u) (hl : L.active u) (C : T.Check j J v e) :
    L.firstPrice u T.δ (3*T.V+fall T.B) ≤ J ∧
      J * L.firstPrice u T.δ (L.H u / (available u).card + T.δ*L.D u) ≤ v := by
  have h := F.overlap
  exact ⟨(F.first hl (by unfold fall;positivity) le_rfl).trans C.Dcap,
    (mul_le_mul_of_nonneg_left (F.firstStep hl) C.jump).trans C.Dvar⟩

theorem Ready.capH (F : Ready T u) (hl : L.active u) (C : T.Check j J v e) :
    L.secondPrice u T.δ (6*T.δ*(available u).card) ≤ J ∧
      J * L.secondPrice u T.δ (2*T.δ*L.H u) ≤ v := by
  have h := F.positive
  exact ⟨(F.second hl (by positivity)
    (mul_le_mul_of_nonneg_left F.upper (by positivity))).trans C.Hcap,
    (mul_le_mul_of_nonneg_left (F.secondStep hl) C.jump).trans C.Hvar⟩

def Ready.budget (F : Ready T u) (C : T.Check j J v e)
    (hl : Paths.LocalRows u T.B T.V T.δ) (hn : (ordinarySet u).Nonempty)
    (ho : ∀ x, ((plusRow u x ∩ minusRow u x).card:ℝ) ≤ T.V) :
    Budget u J v e where
  B := T.B
  δ := T.δ
  V := T.V
  rows := hl
  nonempty := hn
  jump := C.jump
  variance := C.variance
  bias := C.bias
  overlap := fun L _ => ho L.root
  first := fun _ h => F.capD h C
  second := fun _ h => F.capH h C
  prices := fun _ h => ⟨(F.firstError h).trans C.Derr,(F.secondError h).trans C.Herr⟩

def Ready.ordinaryBudget (F : Ready T u) (C : T.Check j J v e)
    (hl : Paths.LocalRows u T.B T.V T.δ) : LocalBudget u J v e where
  B := T.B
  δ := T.δ
  V := T.V
  rows := hl
  jump := C.jump
  variance := C.variance
  bias := C.bias
  first := by
    intro x hx
    have hh := F.capD (active hx) C
    have h : 0 ≤ 3*T.V := mul_nonneg (by norm_num) F.overlap
    constructor
    · apply le_trans _ hh.1
      simp only [firstPrice,Row.firstPrice,regular,Row.weight,one_mul,Row.D,Row.edges]
      gcongr
      exact le_add_of_nonneg_left h
    simpa only [firstPrice,Row.firstPrice,regular,Row.weight,one_mul,Row.D,Row.edges,Row.H]
      using hh.2
  second := by
    intro x hx
    simpa only [secondPrice,Row.secondPrice,regular,Row.weight,one_mul,Row.H,Row.edges]
      using F.capH (active hx) C
  prices := fun _ h => ⟨(F.ordinaryD h).trans C.Derr,(F.ordinaryH h).trans C.Herr⟩
end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

instance data_ne : NeZero (data N j B h a R δ).N := ⟨NeZero.ne N⟩

theorem ready (hs : caps B h R j s) (ht : tight j s a) (ha : a ≤ 1)
    (hq : available s ≠ ∅) (C : (data N j B h a R δ).Check j J v e) :
    (data N j B h a R δ).Ready s := by
  obtain ⟨hm,hM⟩ := available_bounds ht hq
  refine ⟨exp_pos _,hm,hM,C.room,Nat.cast_le.mpr hs.2.2.1,
    by simp only [data,overlap];positivity,?_,?_⟩
  · apply le_trans _ C.scale
    simp only [data,Row.r,minimum]
    positivity
  intro L hl
  obtain ⟨hD,hH⟩ := counts hq ht ha L hl
  refine ⟨hD,hH,?_,Nat.cast_le.mpr (hs.2.2.2 L.root).2.1⟩
  exact Nat.cast_le.mpr ((L.missed_count hl).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (doubled hs _)) _))

theorem step (hs : caps B h R j s) (ht : tight j s a) (ha : a ≤ 1)
    (hq : a < log N - 3*time N j) (C : (data N j B h a R δ).Check j J v e) :
    (ordinarySet s).Nonempty ∧ Paths.LocalRows s B (overlap h R) δ ∧ legalSize j s :=
  local_bounds hs ht le_rfl ha hq C.room C.scale C.half

structure Terms (N n B h : ℕ) (a R V J : ℝ) where
  δ : ℕ → ℝ
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  small : a ≤ 1
  alive : a < log N - 3*time N n
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  check : ∀ i < n, (data N i B h a R (δ i)).Check i (jump i) (variance i) (bias i)

namespace Terms
variable (T : Terms N n B h a R V J)

omit [NeZero N] in
include T in
theorem alive_at {i : ℕ} (hi : i ≤ n) : a < log N - 3*time N i :=
  T.alive.trans_le (by linarith [time_mono N hi])

def control (o : ℕ) (I : ℝ) :
    Control (guard (N := N) B h o R I a) n V J where
  jump := T.jump
  variance := T.variance
  bias := T.bias
  positive := T.positive
  cap := T.cap
  nonneg := T.nonneg
  error := T.error
  total := T.total
  budget := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).budget
      (T.check _ hi) (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.1
      (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).1 (overlap_at hs.1)
  size := fun _ hi _ hs => (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.2
end Terms
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}



namespace Terms
variable (T : Terms N n B h a R V J)

def ordinary (o : ℕ) (I : ℝ) :
    TimeBudget (guard (N := N) B h o R I a) n V J where
  jump := T.jump
  variance := T.variance
  bias := T.bias
  positive := T.positive
  cap := T.cap
  nonneg := T.nonneg
  error := T.error
  total := T.total
  budget := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).ordinaryBudget
      (T.check _ hi) (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.1

theorem logarithm (o : ℕ) (I : ℝ) : LogControl (T.control o I) where
  jump := fun _ hi _ _ => (T.check _ hi).Lcap
  variance := fun _ hi _ _ => (T.check _ hi).Lvar
  cost := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).logarithm.trans
      (T.check _ hi).Lerr

def margin (b : ℝ) := 2*b + ∑ i ∈ range n, T.bias i

theorem begin_chain (S : Scales N n B h a R) (hb : 0 < b) (o : ℕ)
    (he : extend N 0 n (60/N) (T.margin b) ≤ a) :
    Chain N (guard B h o R a a) n (exp (-37*log N)+penalty N V J b) :=
  start S T.alive (T.logarithm o a) hb (Initial.empty (by have := S.large;omega)) he

end Terms
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

def firstPrice (N : ℕ) (V J b : ℝ) := exp (-37*log N)+penalty N V J b

def renewal {u p y : ℝ} {err : ℕ → ℝ}
    (S : RestartScale N o j B h R I u p y err) (V J : ℝ) :=
  4*N*exp (-(S.b^2)/(4*V+2*S.b*(2*J))) + ∑ i ∈ interval o j, S.ω i * S.e i

inductive Schedule (N B h o : ℕ) (R I : ℝ) : ℕ → ℝ → ℝ → Prop
| initial {n : ℕ} {V J b p : ℝ} (S : Scales N n B h I R)
    (T : Terms N n B h I R V J) (hb : 0 < b)
    (he : extend N 0 n (60/N) (T.margin b) ≤ I)
    (hp : firstPrice N V J b ≤ p) : Schedule N B h o R I n I p
| renew {n j : ℕ} {V J b p p' u y a V' J' : ℝ}
    (previous : Schedule N B h o R I (o+j) u p)
    (T : Terms N (o+j) B h u R V J)
    (S : RestartScale N o j B h R I u p y T.bias)
    (A : Scales N n B h a R) (Z : Terms N n B h a R V' J')
    (hb : 0 < b) (hj : o+j ≤ n) (hj' : 0 < j) (ha : u ≤ a) (hn : 0 ≤ y)
    (he : extend N (o+j) (n-(o+j)) (update N o j I (Z.margin b) y) (Z.margin b) ≤ a)
    (hp : p + renewal S V J + firstPrice N V' J' b ≤ p') :
    Schedule N B h o R I n a p'

theorem Schedule.build (H : Schedule N B h o R I n a p) :
    Chain N (guard B h o R I a) n p := by
  induction H with
  | initial S T hb he hp => exact (T.begin_chain S hb o he).loosen hp
  | renew previous T S A Z hb hj hj' ha hn he hp ih =>
    let F := RestartScale.build ih (T.ordinary o I) S
    exact (advance A Z.alive ih F (Z.logarithm o I) hb hj hj' ha hn he).loosen hp

def satisfies (N n : ℕ) (U : Config) (p : ℝ) :=
  Schedule N U.B U.h U.o U.R U.I n U.a p
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_schedules
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hdays : ∀ᶠ k in atTop, Day.satisfies (2*(k+1)) (cutoff r k) (U k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      ∃ B, Walk.Cylinder (2*(k+1)) (cutoff r k) (depth k) (U k) (d k) B ∧
        Walk.scalar (2*(k+1)) (cutoff r k) (M k) (depth k) (U k)
          (d k) (C k) (S.power+1) B ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_numbers r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize ?_ hfinal
  filter_upwards [hdays] with k hk
  exact Day.Schedule.build hk

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Term (E x : ℝ) : Prop where
  nonneg : 0 ≤ x
  cap : x ≤ exp E

theorem small (h : 1000 ≤ μ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1000) : Term μ x :=
  ⟨hx,by linarith [add_one_le_exp μ]⟩

theorem natural (h : (j:ℝ) ≤ exp E) : Term E (j:ℝ) := ⟨by positivity,h⟩

theorem exponential (E : ℝ) : Term E (exp E) := ⟨(exp_pos _).le,le_rfl⟩

theorem Term.weak (h : Term E₀ x₀) (he : E₀ ≤ E) : Term E x₀ :=
  ⟨h.nonneg,h.cap.trans (exp_le_exp.mpr he)⟩

theorem Term.mul (h : Term E₀ x₀) (g : Term E₁ x₁) : Term (E₀+E₁) (x₀*x₁) := by
  refine ⟨mul_nonneg h.nonneg g.nonneg,?_⟩
  rw [exp_add]
  exact mul_le_mul h.cap g.cap g.nonneg (exp_pos _).le

theorem Term.div (h : Term E₀ x₀) (g : exp E₁ ≤ x₁) : Term (E₀-E₁) (x₀/x₁) := by
  have hp := (exp_pos _).trans_le g
  refine ⟨div_nonneg h.nonneg hp.le,?_⟩
  rw [exp_sub]
  exact (div_le_div_of_nonneg_right h.cap hp.le).trans (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) g)

theorem Term.reduce (h : Term E₀ x₀) (g : 1 ≤ x₁) : Term E₀ (x₀/x₁) :=
  ⟨div_nonneg h.nonneg (by linarith),(div_le_self h.nonneg g).trans h.cap⟩

theorem Term.sq (h : Term E₀ x₀) : Term (2*E₀) (x₀^2) := by
  simpa only [two_mul,pow_two] using h.mul h

theorem Term.sum (h : Term E₀ x₀) (g : Term E₁ x₁)
    (ha : E₀+1 ≤ E) (hb : E₁+1 ≤ E) : Term E (x₀+x₁) := by
  have hle := (h.weak (show E₀ ≤ E-1 by linarith)).cap
  have hge := (g.weak (show E₁ ≤ E-1 by linarith)).cap
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  rw [show exp E = exp (E-1)*exp 1 by rw [← exp_add];ring_nf]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (E-1)).le]

theorem lower_sq (h : exp E ≤ x₀) : exp (2*E) ≤ x₀^2 := by
  rw [two_mul,exp_add,sq]
  exact mul_self_le_mul_self (exp_pos _).le h

theorem theta {T : DayData} (h : exp (L+t-μ) ≤ T.q) (hq : Term (L+10*μ) T.Y)
    (hr : 20*μ ≤ t) (hm : 1000 ≤ μ) : exp (L+t-2*μ) ≤ T.q-T.Y := by
  have hh : Term (L+t-μ) (exp (L+t-2*μ)+T.Y) :=
    (exponential _).sum hq (by linarith) (by linarith)
  exact le_sub_iff_add_le.mpr (hh.cap.trans h)

end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Regime (T : DayData) (L t μ : ℝ) : Prop where
  large : 1000 ≤ μ
  late : 5000*μ ≤ t
  early : t ≤ L
  volume : (T.N:ℝ) = exp (2*L)
  root : √(T.N:ℝ) = exp L
  lower : exp (L+t-μ) ≤ T.q
  upper : Term (L+t+μ) T.Q
  rep : Term (10*μ) (T.B:ℝ)
  overlap : Term (10*μ) T.V
  excluded : Term (L+10*μ) T.Y
  defect : Term (t+10*μ) T.K
  rejected : Term (t+10*μ) T.W
  degree : Term (t+5*μ) T.D
  pairs : Term (2*t+5*μ) T.H
  frac : Term (-L+5*μ) T.δ

variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)

include F

theorem num : Term (2*L) (T.N:ℝ) := by rw [F.volume];exact exponential _
theorem sqr : Term L (√(T.N:ℝ)) := by rw [F.root];exact exponential _
theorem ordinary_low : exp (L+t-2*μ) ≤ T.q-T.Y :=
  theta F.lower F.excluded (by linarith only [F.large,F.late,F.early]) F.large

theorem birth : Term (t-L+12*μ) T.expD :=
  (F.pairs.div F.lower).sum (F.frac.mul F.degree) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem death : Term (2*t-L+12*μ) T.expH :=
  (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac).mul F.pairs).weak (by linarith only [F.large,F.late,F.early])

theorem repeats : Term (12*μ) ((T.B:ℝ)+2) :=
  F.rep.sum (small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem loss : Term (16*μ) (fall T.B) := by
  have h : Term (15*μ) (16*((T.B:ℝ)+2)+8) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul h).weak (by linarith only [F.large,F.late,F.early])

theorem deviation : Term (-t+16*μ) T.tol := by
  have h : Term (14*μ) (T.V+7*((T.B:ℝ)+2)) :=
    F.overlap.sum ((small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul F.repeats) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' : Term (15*μ) (T.V+7*((T.B:ℝ)+2)+7) := h.sum (small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((F.sqr.mul h').div F.lower).weak (by linarith only [F.large,F.late,F.early])

theorem outside : Term (-t+17*μ) T.offset :=
  ((F.excluded.mul (F.sqr.mul F.frac)).div F.ordinary_low).weak (by linarith only [F.large,F.late,F.early])

theorem center : Term (-t+19*μ) T.ordinary :=
  ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.deviation).sum F.outside (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem first {y u : ℝ} (hy : Term u y) (hu : t-L+10*μ ≤ u) :
    Term (-t+u+6*μ) (T.first y) := by
  have ha : Term (u+μ) (y+T.D*T.δ) := hy.sum (F.degree.mul F.frac)
    (by linarith only [F.large]) (by linarith only [F.large,hu])
  unfold DayData.first
  rw [pow_one]
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul (((small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul ha).div F.lower)).sum
    ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div F.root.ge) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,hu])

theorem second {y u : ℝ} (hy : Term u y) (hu : 2*t-L+10*μ ≤ u) :
    Term (-2*t+u+6*μ) (T.second y) := by
  have ha : Term (u+μ) (y+T.H*T.δ) := hy.sum (F.pairs.mul F.frac)
    (by linarith only [F.large]) (by linarith only [F.large,hu])
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.num.reduce (by norm_num : (1:ℝ) ≤ 2))).mul
    (((small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul ha).div (lower_sq F.lower))).weak (by linarith only [F.large,F.late,F.early])

theorem firstCap : Term (-t+25*μ) (T.first (3*T.V+fall T.B)) := by
  have ha : Term (18*μ) (3*T.V+fall T.B) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.overlap).sum F.loss (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (F.first ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondCap : Term (-t+25*μ) (T.second (6*T.δ*T.Q)) := by
  have ha : Term (t+12*μ) (6*T.δ*T.Q) :=
    (((small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)).mul F.frac).mul F.upper).weak (by linarith only [F.large,F.late,F.early])
  exact (F.second ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem firstMean : Term (-L+18*μ) (T.first T.expD) :=
  (F.first F.birth (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondMean : Term (-L+18*μ) (T.second T.expH) :=
  (F.second F.death (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem firstRaw : Term (18*μ) (T.first (T.D+3)) := by
  have ha : Term (t+12*μ) (T.D+3) := F.degree.sum (small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (F.first ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondRaw : Term (18*μ) (T.second T.H) := by
  have ha : Term (2*t+12*μ) T.H := F.pairs.weak (by linarith only [F.large,F.late,F.early])
  exact (F.second ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem taylorD : Term (-3*L+21*μ) (T.taylor T.D 1 T.expD) := by
  have ha : Term (-2*L+14*μ) (T.expD/T.q + T.D/T.q*T.δ) :=
    (F.birth.div F.lower).sum ((F.degree.div F.lower).mul F.frac) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  unfold DayData.taylor
  rw [pow_one]
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul F.frac).mul ha).weak (by linarith only [F.large,F.late,F.early])

theorem taylorH : Term (-4*L+22*μ) (T.taylor T.H 2 T.expH) := by
  have ha : Term (-3*L+15*μ) (T.expH/T.q^2 + T.H/T.q^2*T.δ) :=
    (F.death.div (lower_sq F.lower)).sum ((F.pairs.div (lower_sq F.lower)).mul F.frac)
      (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul F.frac).mul ha).weak (by linarith only [F.large,F.late,F.early])

theorem uDefect : Term (17*μ) (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2)) := by
  have h : Term (14*μ) (T.V+7*((T.B:ℝ)+2)) :=
    F.overlap.sum ((small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul F.repeats) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' : Term (15*μ) (T.V+7*((T.B:ℝ)+2)+3) := h.sum (small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hl : Term (15*μ) (3*((T.B:ℝ)+2)+2) := ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h'.sum ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hl) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem uCost : Term (-L-t+30*μ) T.priceD := by
  have hl : Term (-2*L-t+22*μ) (T.taylor T.D 1 T.expD + T.W/T.q^2) :=
    F.taylorD.sum (F.rejected.div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hh : Term (25*μ) (T.D*T.ordinary +
      (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2))*(√(T.N:ℝ)*T.δ)) :=
    (F.degree.mul F.center).sum (F.uDefect.mul (F.sqr.mul F.frac)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul hl).sum (E := -L-t+29*μ) (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hh).div F.lower)
    (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h.sum (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.firstRaw).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem zCost : Term (-L-t+32*μ) T.priceH := by
  have ho : Term (14*μ) (16*((T.B:ℝ)+2)+8) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hi := (F.pairs.mul (ho.div F.lower)).sum (E := t-L+21*μ)
    ((small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.frac) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hl := F.taylorH.sum (E := -3*L-t+24*μ) (hi.div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hk := F.defect.sum (E := t+11*μ) (small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hh := (F.pairs.mul F.center).sum (E := t+25*μ) (hk.mul (F.sqr.mul F.frac))
    (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.num.reduce (by norm_num : (1:ℝ) ≤ 2))).mul hl).sum
    (E := -L-t+30*μ) ((((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul hh).div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h.sum (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.secondRaw).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem correction : Term (-2*L+μ) (3/(2*T.N)) := by
  have h : exp (2*L) ≤ 2*T.N := F.volume.ge.trans (by nlinarith)
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div h).weak (by linarith only [F.large,F.late,F.early])

theorem logCost : Term (-L-t+25*μ) T.priceLog := by
  have h := F.deviation.sum (E := -t+18*μ) F.outside (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' := ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac.sq).sum (E := -L-t+21*μ) (h.div F.root.ge) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h'.sum F.correction (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem logBound (hj : Term (L+μ) (j:ℝ)) :
    Term (-L+10*μ) (logCap T.N j T.δ) := by
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hj).div F.volume.ge).sum (E := -L+5*μ) F.correction (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac).sum h (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem check (hj : Term (L+μ) (j:ℝ)) (hδ : T.δ = exp (-L+5*μ))
    (hr : r ≤ t) : T.Check j (exp (-r+30*μ)) (exp (-L-r+50*μ)) (exp (-L-r+50*μ)) := by
  have hx := (exponential (-r+30*μ))
  have hd := F.logBound hj
  have hh : Term (-L+4*μ) (Row.r T.N j) := by
    have he := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hj).div F.root.ge).sum (E := 3*μ) (small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
    exact (he.div F.root.ge).weak (by linarith only [F.large,F.late,F.early])
  have ht : 0 < T.q-T.Y := (exp_pos _).trans_le F.ordinary_low
  have hu := F.frac.cap.trans (exp_le_exp.mpr (show -L+5*μ ≤ -1 by
    linarith only [F.large,F.early,F.late]))
  rw [exp_neg] at hu
  have hf : T.δ ≤ 1/2 := hu.trans (by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1]))
  refine ⟨sub_pos.mp ht,?_,hf,hx.nonneg,(exp_pos _).le,(exp_pos _).le,
    (F.firstCap.weak ?_).cap,(F.secondCap.weak ?_).cap,(hd.weak ?_).cap,
    ((hx.mul F.firstMean).weak ?_).cap,((hx.mul F.secondMean).weak ?_).cap,
    ((hx.mul hd).weak ?_).cap,(F.uCost.weak ?_).cap,(F.zCost.weak ?_).cap,(F.logCost.weak ?_).cap⟩
  · rw [hδ]
    exact (hh.sum ((small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])).cap
  all_goals linarith only [F.large,F.early,hr]

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Stage (N n B h : ℕ) (L r μ a R : ℝ) : Prop where
  large : 1000 ≤ μ
  room : 5000*μ ≤ r
  growth : R ≤ 5000*μ
  volume : log N = 2*L
  small : 0 ≤ a
  loose : a ≤ 1
  length : Term (L+μ) (n:ℝ)
  terminal : r ≤ L - 3*time N n
  rep : Term μ (B:ℝ)
  order : Term μ (h:ℝ)

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem num : (N:ℝ) = exp (2*L) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [← F.volume,exp_log hn]

theorem sqr : √(N:ℝ) = exp L := by
  rw [F.num,two_mul,exp_add,sqrt_mul_self (exp_pos _).le]

omit [NeZero N] in
theorem early : r ≤ L :=
  F.terminal.trans (sub_le_self _ (by unfold time;positivity))

omit [NeZero N] in
theorem late (hj : j ≤ n) : r ≤ L - 3*time N j :=
  F.terminal.trans (by linarith [time_mono N hj])

omit [NeZero N] in
theorem indices (hj : j ≤ n) : Term (L+μ) (j:ℝ) :=
  natural ((Nat.cast_le.mpr hj).trans F.length.cap)

theorem mask (hj : j ≤ n) {c w : ℝ} (hw : 0 ≤ w)
    (hc : L + (3-c)*time N j ≤ w) :
    Term (w+7*μ) (target N j h 1 c R : ℝ) := by
  have hf : Term (w+μ) (scale N j 1 c (time N j)) := by
    unfold scale
    simp only [Nat.cast_one,pow_one]
    exact (((natural F.num.le).mul (F.indices hj)).mul (exponential _)).weak
      (by rw [F.volume];linarith)
  have hg : Term (4*μ) (exp (R/1500)) :=
    (exponential _).weak (by linarith [F.large,F.growth])
  have hh := (hg.mul hf).sum (E := w+6*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])
  have hz := F.order.sum (E := w+7*μ) hh (by linarith [F.large]) (by linarith [F.large])
  refine ⟨by positivity,?_⟩
  unfold target
  rw [Nat.cast_add]
  exact (add_le_add le_rfl (Nat.ceil_lt_add_one (mul_nonneg hg.nonneg hf.nonneg)).le).trans hz.cap

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

theorem marks {m : ℕ} {w : ℝ} (hm : Term (w+7*μ) (m:ℝ))
    (hμ : 1000 ≤ μ) (hw : 0 ≤ w) {x : ℝ} (hx : 0 ≤ x)
    (hb : x ≤ 500*m+100) : Term (w+10*μ) x := by
  have hh : Term μ 500 := small hμ (by norm_num) (by norm_num)
  have hg : Term μ 100 := small hμ (by norm_num) (by norm_num)
  exact ⟨hx,hb.trans ((hh.mul hm).sum hg (by linarith) (by linarith)).cap⟩

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem nonneg (hj : j ≤ n) : 0 ≤ L - 3*time N j := by
  linarith [F.large,F.room,F.late hj]

theorem lowCount (hj : j ≤ n) : Term (L+10*μ) (excluded N j h R) := by
  have hw := F.early
  have ht : 0 ≤ time N j := by unfold time;positivity
  have hi := F.mask hj (c := 4) (w := L) (by linarith [F.large,F.room]) (by linarith)
  apply marks hi F.large (by linarith [F.large,F.room]) (by unfold excluded;positivity)
  unfold excluded
  push_cast
  linarith

theorem opposite (hj : j ≤ n) : Term ((L-3*time N j)+10*μ) (defects N j h R) := by
  have ht : 0 ≤ time N j := by unfold time;positivity
  have hi := F.mask hj (c := 7) (F.nonneg hj) (by linarith)
  apply marks hi F.large (F.nonneg hj) (by unfold defects;positivity)
  unfold defects
  push_cast
  linarith

theorem misses (hj : j ≤ n) : Term ((L-3*time N j)+10*μ) (rejected N j h R) := by
  have hi := F.mask hj (c := 6) (F.nonneg hj) (by linarith)
  apply marks hi F.large (F.nonneg hj) (by unfold rejected;positivity)
  unfold rejected
  push_cast
  linarith

omit [NeZero N] in
theorem overlaps : Term (10*μ) (overlap h R) := by
  have hg : Term (4*μ) (exp (R/1500)) :=
    (exponential _).weak (by linarith [F.large,F.growth])
  have hh := F.order.sum (E := 6*μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hg) (by linarith [F.large]) (by linarith [F.large])
  have hi := hh.sum (E := 7*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 54) (by norm_num)).mul hi).sum (Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)) (by linarith [F.large]) (by linarith [F.large])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem min (j : ℕ) : exp (L+(L-3*time N j)-μ) ≤ minimum N j a := by
  unfold minimum
  apply exp_le_exp.mpr
  linarith [F.volume,F.loose,F.large]

omit [NeZero N] in
theorem max (j : ℕ) : Term (L+(L-3*time N j)+μ) (maximum N j a) := by
  unfold maximum
  exact (exponential _).weak (by linarith [F.volume,F.loose,F.large])

theorem degree (hj : j ≤ n) : Term ((L-3*time N j)+5*μ) (upperD N j a) := by
  have h := (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.indices hj)).div F.sqr.ge).sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num))
    (by linarith [F.large]) (by linarith [F.large])
  exact ((h.div F.sqr.ge).mul (F.max j)).weak (by linarith [F.large])

theorem pairs (j : ℕ) : Term (2*(L-3*time N j)+5*μ) (upperH N j a) :=
  (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).mul (F.max j).sq).div F.num.ge).weak (by linarith [F.large])

theorem profile (hj : j ≤ n) :
    Regime (data N j B h a R (exp (-L+5*μ))) L (L-3*time N j) μ :=
  ⟨F.large,F.room.trans (F.late hj),sub_le_self _ (by unfold time;positivity),
    F.num,F.sqr,F.min j,F.max j,F.rep.weak (by linarith [F.large]),
    F.overlaps,F.lowCount hj,F.opposite hj,F.misses hj,F.degree hj,F.pairs _,exponential _⟩

theorem daily (hj : j ≤ n) :
    (data N j B h a R (exp (-L+5*μ))).Check j
      (exp (-r+30*μ)) (exp (-L-r+50*μ)) (exp (-L-r+50*μ)) :=
  (F.profile hj).check (F.indices hj) rfl (F.late hj)

omit [NeZero N] in
theorem overall :
    (∑ _i ∈ range n, exp (-L-r+50*μ)) ≤ exp (-r+51*μ) := by
  rw [sum_const,card_range,nsmul_eq_mul]
  exact ((F.length.mul (exponential _)).weak (by linarith)).cap

omit [NeZero N] in
theorem alive : a < log N - 3*time N n := by
  linarith [F.volume,F.terminal,F.early,F.loose,F.large,F.room]

def terms : Terms N n B h a R (exp (-r+51*μ)) (exp (-r+30*μ)) where
  δ := fun _ => exp (-L+5*μ)
  jump := fun _ => exp (-r+30*μ)
  variance := fun _ => exp (-L-r+50*μ)
  bias := fun _ => exp (-L-r+50*μ)
  small := F.loose
  alive := F.alive
  positive := exp_pos _
  cap := fun _ _ => le_rfl
  nonneg := fun _ => (exp_pos _).le
  error := fun _ => (exp_pos _).le
  total := F.overall
  check := fun _ hi => F.daily hi.le

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem scaleBound {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    Term (35*μ) (overlapCost k B (overlap h R)) := by
  have hl := F.rep.sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hh := F.overlaps.sum (E := 11*μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul hl) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hv := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul hl).sum (E := 6*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact (hk.mul hh).sum ((hk.sq.mul hv).reduce (by norm_num : (1:ℝ) ≤ 2)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem lagBound (ha : Term (-100*μ) a) : Term (-L-99*μ) (lag N a) := by
  have h : exp (2*L) ≤ 2*N := F.num.ge.trans (by nlinarith)
  exact (ha.div F.sqr.ge).sum ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div h) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem error {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ)) :
    Term (-L-85*μ) (orbitError N n k B a (overlap h R)) :=
  (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hk).mul (F.lagBound ha)).sum ((F.scaleBound hk).div (F.min n))
    (by linarith only [F.large,F.room,F.early]) (by linarith only [F.terminal,F.large,F.room])

theorem cumulative {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ))
    (hj : j ≤ n) :
    Term (-84*μ) (j*orbitError N n k B a (overlap h R)) :=
  ((F.indices hj).mul (F.error ha hk)).weak (by linarith only [F.large,F.room,F.early])

theorem ν {k : ℕ} (ha : Term (-100*μ) a) (hk : Term (10*μ) (k:ℝ)) :
    Term (-95*μ) (a+3*k*((n:ℝ)/N)) :=
  ha.sum (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hk).mul (F.length.div F.num.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

omit [NeZero N] in
theorem rare :
    Term (-100*μ) (n*exp (-log N+2+2*time N n)) :=
  (F.length.mul (exponential _)).weak (by linarith [F.volume,F.terminal,F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem scales (ha : Term (-100*μ) a) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R) :
    Scales N n B h a R := by
  have hl : 100000 ≤ L := by linarith [F.large,F.room,F.early]
  have hn : 14 ≤ N := by
    have hp := add_one_le_exp (2*L)
    rw [← F.num] at hp
    exact_mod_cast (show (14:ℝ) ≤ N by linarith)
  have hd : n ≤ N := by
    have ht := F.length.weak (show L+μ ≤ 2*L by linarith [F.large,F.room,F.early])
    exact_mod_cast ht.cap.trans F.num.ge
  have ho : Term (10*μ) (((6*h:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)).mul F.order).weak (by linarith [F.large])
  refine ⟨hn,hd,F.small,F.loose,hg,hb,hh,?_,?_,?_⟩
  · exact (F.ν ha ho).cap.trans
      ((exp_le_one_iff.mpr (by linarith [F.large])).trans (by norm_num))
  · exact F.rare.cap.trans (exp_le_one_iff.mpr (by linarith [F.large]))
  exact (F.cumulative ha ho le_rfl).cap.trans
    ((exp_le_one_iff.mpr (by linarith [F.large])).trans (by linarith [F.volume]))

theorem margin :
    Term (-2*r/5+2*μ) (F.terms.margin (exp (-2*r/5))) := by
  have hs : Term (-r+51*μ) (∑ _i ∈ range n, exp (-L-r+50*μ)) :=
    ⟨by positivity,F.overall⟩
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).sum hs (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

omit [NeZero N] in
theorem denominator :
    Term (-r+55*μ) (4 * exp (-r+51*μ) + 2 * exp (-2*r/5) * (2 * exp (-r+30*μ))) :=
  ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (exponential _)).sum (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).mul ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)))
    (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

omit [NeZero N] in
theorem noise (hl : Term μ L) :
    -(exp (-2*r/5)^2) /
      (4 * exp (-r+51*μ) + 2 * exp (-2*r/5) * (2 * exp (-r+30*μ))) ≤ -100*L := by
  rw [neg_div,neg_mul (100:ℝ) L,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  rw [sq,← exp_add]
  exact ((((Rates.small F.large (by norm_num : (0:ℝ) ≤ 100) (by norm_num)).mul hl).mul F.denominator).weak (by linarith only [F.large,F.room,F.early])).cap

theorem penaltyBound (hl : Term μ L) :
    Term (-90*L) (penalty N (exp (-r+51*μ)) (exp (-r+30*μ)) (exp (-2*r/5))) := by
  have he := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul (natural F.num.le)).sum (E := 2*L+2*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact (he.mul ((exponential _).weak (F.noise hl))).weak (by linarith only [F.large,F.room,F.early])

theorem price (hl : Term μ L) :
    Term (-70*L) (firstPrice N (exp (-r+51*μ)) (exp (-r+30*μ)) (exp (-2*r/5))) :=
  (exponential _).sum (F.penaltyBound hl) (by linarith [F.volume,F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

theorem Term.max (h : Term E₀ x₀) (g : Term E₁ x₁)
    (ha : E₀ ≤ E) (hb : E₁ ≤ E) : Term E (max x₀ x₁) :=
  ⟨h.nonneg.trans (le_max_left _ _),max_le (h.weak ha).cap (g.weak hb).cap⟩

theorem Term.total {f : ℕ → ℝ} (h : Term E₀ (n:ℝ)) (hf : ∀ i < n, Term E₁ (f i)) :
    Term (E₀+E₁) (∑ i ∈ range n, f i) := by
  refine ⟨sum_nonneg (fun i hi => (hf i (mem_range.mp hi)).nonneg),?_⟩
  apply (sum_le_sum (fun i hi => (hf i (mem_range.mp hi)).cap)).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  exact (h.mul (exponential _)).cap

theorem amp (N i : ℕ) [NeZero N] :
    amplification N i ≤ 6*(time N (i+1)-time N i)+14/√(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold amplification feedback Row.r time
  push_cast
  field_simp
  nlinarith [congrArg (fun z : ℝ => z * (2*(i:ℝ)+1)) (sq_sqrt hn.le)]

theorem amplification_sum (N o j : ℕ) [NeZero N] :
    (∑ l ∈ range j, amplification N (o+l)) ≤
       6*(time N (o+j)-time N o) + 14*((j:ℝ)/√(N:ℝ)) := by
  apply (sum_le_sum (fun l _ => amp N (o+l))).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h := sum_range_sub (fun l => time N (o+l)) j
  simp only [← Nat.add_assoc,Nat.add_zero] at h
  rw [h]
  exact le_of_eq (by ring)

namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem feedbackBound (hj : j ≤ n) : Term (-L+6*μ) (feedback N j) := by
  have h := (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.indices hj)).div F.sqr.ge).sum (E := 3*μ) (Rates.small F.large (by norm_num : (0:ℝ) ≤ 1) (by norm_num))
    (by linarith [F.large]) (by linarith [F.large])
  exact ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (h.div F.sqr.ge)).sum ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).div F.sqr.ge) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem updateBound (hj : o+j ≤ n) (hi : Term (-r/10) I) (hy : Term (-r/10) y) :
    Term (-r/10+14*μ) (update N o j I (F.terms.margin (exp (-2*r/5))) y) := by
  have hj' := F.indices (show j ≤ n by omega)
  let M := F.terms.margin (exp (-2*r/5))
  have hm : Term (-2*r/5+2*μ) M := F.margin
  have he := hi.sum (E := -r/10+μ) hm (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hh := he.sum (E := -r/10+3*μ) (hj'.mul (hy.div F.sqr.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hz : Term (-r/10+5*μ) (improvedZ N j I M y) :=
    he.sum (hj'.mul (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).div F.sqr.ge).mul ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hy))) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hu : ∀ l < j, Term (-L-r/10+8*μ)
      (2/√(N:ℝ)*improvedZ N j I M y + feedback N (o+l)*y) :=
    fun _ hl => (((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).div F.sqr.ge).mul hz).sum ((F.feedbackBound (by omega)).mul hy)
      (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hw := hi.sum (E := -r/10+μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hm) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  have hf := hw.sum (E := -r/10+11*μ) (hj'.total hu) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact hf.max hh (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

theorem extendBound (hj : j ≤ n) (hi : Term E I) (he : -r/3 ≤ E)
    (hd : 6*(time N (o+j)-time N o) + 14*((j:ℝ)/√(N:ℝ)) ≤ r/50) :
    Term (E + r/50 + 6*μ) (extend N o j I (F.terms.margin (exp (-2*r/5)))) := by
  have hle : -2*r/5+3*μ+1 ≤ E+μ := by linarith [F.large,F.room]
  have hu := hi.sum (E := E+μ) ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.margin) (by linarith only [F.large,F.room,F.early]) (by linarith only [hle])
  have hv := hi.sum (E := E+μ) F.margin (by linarith only [F.large,F.room,F.early]) (by linarith [F.large])
  have hg := ((exponential _).weak ((amplification_sum N o j).trans hd))
  have hr := hu.mul hg
  have hs := hv.sum (E := E+r/50+4*μ) ((F.indices hj).mul (hr.div F.sqr.ge)) (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])
  exact hr.max hs (by linarith only [F.large,F.room,F.early]) (by linarith only [F.large,F.room,F.early])

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem initial (hl : Term μ L) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R)
    (hr : 999*L/1000 ≤ r) (ha : a = exp (-L/5)) (hp : exp (-70*L) ≤ p)
    (hn : (n:ℝ)/√(N:ℝ) ≤ μ) (o : ℕ) :
    Schedule N B h o R a n a p := by
  have hs : Term (-100*μ) a := by rw [ha];exact (exponential _).weak (by linarith only [F.large,F.room,F.early])
  have h0 : Term (-r/3) (60/N) := ((Rates.small F.large (by norm_num : (0:ℝ) ≤ 60) (by norm_num)).div F.num.ge).weak (by linarith only [F.large,F.room,F.early])
  have hd : 6*(time N (0+n)-time N 0) + 14*((n:ℝ)/√(N:ℝ)) ≤ r/50 := by
    rw [zero_add,show time N 0 = 0 by simp [time]]
    linarith only [F.large,F.room,F.early,F.terminal,hr,hn]
  have he := F.extendBound le_rfl h0 le_rfl hd
  apply Schedule.initial (F.scales hs hg hb hh) F.terms (exp_pos (-2*r/5)) _ ((F.price hl).cap.trans hp)
  exact (he.weak (show _ ≤ -L/5 by linarith only [F.room,F.large,F.early,hr])).cap.trans ha.ge

theorem restart (hj : o+j ≤ n) (hi : Term (-r/10) I) (hy : Term (-r/10) y)
    (hd : 6*(time N n - time N (o+j)) + 14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r/50) :
    extend N (o+j) (n-(o+j))
      (update N o j I (F.terms.margin (exp (-2*r/5))) y)
      (F.terms.margin (exp (-2*r/5))) ≤ exp (-r/30) := by
  have hh := F.extendBound (o := o+j) (j := n-(o+j)) (by omega) (F.updateBound hj hi hy)
    (by linarith only [F.large,F.room,F.early]) (by rw [Nat.add_sub_of_le hj];exact hd)
  exact (hh.weak (by linarith only [F.large,F.room,F.early])).cap

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Stage
variable (F : Stage N n B h L r μ a R)
include F

theorem renew {u r₀ μ₀ p' : ℝ} (hl : Term μ L) (hg : 100000 ≤ R)
    (hb : exp 2*(n*Row.r N n)+40*log N ≤ B) (hh : 100000*log N ≤ h*R)
    (ha : a = exp (-r/30)) (hu : u ≤ a)
    (H : Stage N (o+j) B h L r₀ μ₀ u R) (P : Schedule N B h o R I (o+j) u p)
    (S : RestartScale N o j B h R I u p y H.terms.bias)
    (hp : p + renewal S (exp (-r₀+51*μ₀)) (exp (-r₀+30*μ₀)) + exp (-70*L) ≤ p')
    (hj : o+j ≤ n) (hj' : 0 < j) (hi : Term (-r/10) I) (hy : Term (-r/10) y)
    (hd : 6*(time N n - time N (o+j)) + 14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r/50) :
    Schedule N B h o R I n a p' := by
  have hs : Term (-100*μ) a := by rw [ha];exact (exponential _).weak (by linarith only [F.large,F.room,F.early])
  exact Schedule.renew P H.terms S (F.scales hs hg hb hh) F.terms (exp_pos (-2*r/5)) hj hj' hu hy.nonneg
    ((F.restart hj hi hy hd).trans ha.ge) ((add_le_add le_rfl (F.price hl).cap).trans hp)

end Stage
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def d (j : ℕ) (t : ℝ) := 3*j*exp (-3*t)
def excess (N m : ℕ) (g : ℝ) :=
  ((m:ℝ)+1)^2*complexity m*exp (-g*log N)/(3:ℝ)^m
def bulk (j m : ℕ) (t ν ε α : ℝ) :=
  exp (ε + m*α)*(1+(j:ℝ)*exp (ν+2*t))^(2*m)

theorem normalized (N m j : ℕ) (t ν ε g α : ℝ) (hv : ν+log N=α) (hn : 0 < N) :
    momentCost N m j t ν ε g =
      d j t ^m * bulk j m t ν ε α * (1+excess N m g) := by
  have he : exp (ε+m*ν-3*m*t)*(N:ℝ)^m =
      exp (-3*t)^m * exp (ε+m*α) := by
    nth_rw 1 [← exp_log (by exact_mod_cast hn : 0 < (N:ℝ))]
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← hv]
    congr 1
    ring
  unfold momentCost principalCost d bulk excess
  rw [show (j:ℝ)^m * exp (ε+m*ν-3*m*t) * (1+j*exp (ν+2*t))^(2*m)*(N:ℝ)^m =
    j^m * (exp (ε+m*ν-3*m*t)*(N:ℝ)^m) * (1+j*exp (ν+2*t))^(2*m) by ring,
    he,mul_pow (3*j:ℝ),mul_pow (3:ℝ)]
  field_simp

theorem gross (j m : ℕ) (t ν ε α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    bulk j m t ν ε α * (1+x) ≤
      exp (ε + m*α + 2*m*(j*exp (ν+2*t)) + x) := by
  unfold bulk
  conv_rhs => rw [exp_add,exp_add]
  rw [show (2:ℝ)*m*((j:ℝ)*exp (ν+2*t)) =
    ((2*m:ℕ):ℝ)*((j:ℝ)*exp (ν+2*t)) by push_cast;rfl,exp_nat_mul]
  have h₁ : 1+j*exp (ν+2*t) ≤ exp (j*exp (ν+2*t)) := by linarith [add_one_le_exp (j*exp (ν+2*t))]
  have h₂ : 1+x ≤ exp x := by linarith [add_one_le_exp x]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _)
    (exp_pos _).le) h₂ (by positivity) (by positivity)

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) : exp x ≤ 1+2*x := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))).2
  nlinarith

theorem exp_saving {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp x)
    (show 0 ≤ 1-x/2 by linarith)
  nlinarith

def base (μ : ℝ) := exp (-exp (-75*μ))

theorem base_slack (hm : 1000 ≤ μ) : base μ ≤ 1-exp (-75*μ)/2 :=
  exp_saving (exp_pos _).le (exp_le_one_iff.mpr (by linarith))

theorem base_below (hk : Term μ (m:ℝ)) :
    1-exp (-74*μ) ≤ (base μ)^m := by
  unfold base
  rw [← exp_nat_mul]
  have hh := (hk.mul (exponential (-75*μ))).weak (show μ+ -75*μ ≤ -74*μ by linarith)
  linarith [hh.cap,add_one_le_exp ((m:ℝ)* -exp (-75*μ))]

theorem cost_price (hm : 1000 ≤ μ) (hk : Term μ (m:ℝ)) (hp : 0 ≤ p)
    (h : x₀ ≤ exp (exp (-70*μ))) :
    x₀ - (base μ)^m * (1-p) ≤ exp (-68*μ) + p := by
  have hg : (base μ)^m ≤ 1 := pow_le_one₀ (by unfold base;positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  have he := exp_small (exp_pos (-70*μ)).le (exp_le_one_iff.mpr (by linarith))
  have ha : 2*exp (-70*μ)+exp (-74*μ) ≤ exp (-68*μ) :=
    (((Rates.small hm (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _)).sum (exponential _) (by linarith) (by linarith)).cap
  linarith [mul_le_mul_of_nonneg_right hg hp,base_below hk]

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
omit [NeZero N] in

theorem gross_limit (hm : 1000 ≤ μ) (hk : Term μ (m:ℝ)) (hε : Term (-84*μ) ε)
    (hα : Term (-95*μ) α) (hρ : Term (-100*μ) (j*exp (x₁+2*t)))
    (he : Term (-80*μ) (excess N m g)) :
    bulk j m t x₁ ε α * (1+excess N m g) ≤ exp (exp (-70*μ)) := by
  apply (gross j m t x₁ ε α he.nonneg).trans
  apply exp_le_exp.mpr
  have h0 := hε.sum (E := -82*μ) (hk.mul hα) (by linarith) (by linarith)
  have h1 := h0.sum (E := -81*μ) (((Rates.small hm (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hk).mul hρ) (by linarith) (by linarith)
  exact (h1.sum he (by linarith) (by linarith)).cap

theorem moment_limit (hm : 1000 ≤ μ) (hj : 0 < j) (hk : Term μ (m:ℝ))
    (hp : 0 ≤ p) (hε : Term (-84*μ) ε)
    (hα : Term (-95*μ) (x₁+log N)) (hρ : Term (-100*μ) (j*exp (x₁+2*t)))
    (he : Term (-80*μ) (excess N m g)) :
    momentCost N m j t x₁ ε g / d j t ^m - base μ ^m * (1-p) ≤ exp (-68*μ)+p := by
  apply cost_price hm hk hp
  rw [normalized N m j t x₁ ε g _ rfl (NeZero.pos N),mul_assoc]
  rw [mul_div_cancel_left₀ _ (show d j t ^m ≠ 0 by unfold d;positivity)]
  exact gross_limit hm hk hε hα hρ he

omit [NeZero N] in
theorem excess_limit (hm : 1000 ≤ μ) (hg : 5000*μ ≤ g*log N)
    (hc : ((m:ℝ)+1)^2*complexity m ≤ exp (100*μ)) :
    Term (-80*μ) (excess N m g) := by
  have hh : Term (100*μ) (((m:ℝ)+1)^2*complexity m) :=
    ⟨by unfold complexity;positivity,hc⟩
  exact ((hh.mul (exponential _)).reduce (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).weak
    (by linarith)

end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def norm (N j : ℕ) := d j (time N j)
def intensity (N j : ℕ) := N/(6*(j:ℝ)^2)

structure Window (N n B h j : ℕ) (L r μ a R : ℝ) : Prop where
  stage : Stage N n B h L r μ a R
  before : j ≤ n
  start : √(N:ℝ) ≤ j
  accuracy : Term (-100*μ) a

namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem low : exp (L-3*time N j) ≤ norm N j := by
  have hp := F.start
  rw [F.stage.sqr] at hp
  unfold norm d
  rw [sub_eq_add_neg,exp_add,neg_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_pos L]) (exp_pos _).le

theorem minimum_eq : minimum N j a = √(N:ℝ)*exp (L-3*time N j)*exp (-a) := by
  rw [minimum,F.stage.volume,F.stage.sqr,← exp_add,← exp_add];congr 1;ring

theorem maximum_eq : maximum N j a = √(N:ℝ)*exp (L-3*time N j)*exp a := by
  rw [maximum,F.stage.volume,F.stage.sqr,← exp_add,← exp_add];congr 1;ring

theorem size_low : 3*j*minimum N j a/N = norm N j*exp (-a) := by
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  unfold minimum norm d
  rw [show log N - 3*time N j - a = log N + (-3*time N j) + -a by ring,
    exp_add,exp_add,exp_log hn]
  field_simp

theorem size_high : 3*j*maximum N j a/N = norm N j*exp a := by
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  unfold maximum norm d
  rw [show log N - 3*time N j + a = log N + (-3*time N j) + a by ring,
    exp_add,exp_add,exp_log hn]
  field_simp

omit [NeZero N] in
theorem half : a ≤ 1/2 := by
  apply F.accuracy.cap.trans
  rw [neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (100*μ),F.stage.large])

theorem gap : gapD N j a (norm N j) ≤ norm N j*(4*a) := by
  have hd := (exp_pos _).trans_le F.low
  have ha := F.stage.small
  have hn : 0 < (N:ℝ) := (exp_pos _).trans_eq F.stage.num.symm
  have hs : maximum N j a/√(N:ℝ) ≤ 2*norm N j := by
    rw [F.maximum_eq,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
    have h : exp a ≤ 2 := (exp_small ha F.stage.loose).trans (by linarith [F.half])
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul F.low h (exp_pos _).le hd.le
  have hp := mul_le_mul_of_nonneg_left hs ha
  unfold gapD lowD highD
  rw [F.size_low,F.size_high]
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) hd.le]
  nlinarith [mul_le_mul_of_nonneg_left (exp_small ha F.stage.loose) hd.le]

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

omit [NeZero N] in
theorem atTime : 5000*μ ≤ L-3*time N j :=
  F.stage.room.trans (F.stage.late F.before)

theorem correctionBound : correction B h R ≤ norm N j*exp (-100*μ) := by
  have hf := F.stage
  have hb := hf.rep.sum (E := 3*μ) (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith [hf.large]) (by linarith [hf.large])
  have hu := hf.overlaps.sum (E := 12*μ) ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul hb) (by linarith [hf.large])
    (by linarith [hf.large])
  have he := hu.sum (E := 14*μ) (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith [hf.large]) (by linarith [hf.large])
  apply le_trans _ (mul_le_mul_of_nonneg_right F.low (exp_pos (-100*μ)).le)
  rw [← exp_add]
  exact (he.weak (by linarith [F.atTime,hf.large])).cap

theorem lower : base μ * norm N j ≤ lowD N j a - correction B h R := by
  have hp := F.stage.large
  have hd := (exp_pos _).trans_le F.low
  have he : 4*a+exp (-100*μ) ≤ exp (-75*μ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    have hu := ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.accuracy).sum (E := -97*μ) (exponential (-100*μ))
      (by linarith) (by linarith)
    exact ((hu.mul (Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).weak (by linarith)).cap
  have hl := (le_max_left _ _).trans F.gap
  nlinarith [mul_le_mul_of_nonneg_left he hd.le,
    mul_le_mul_of_nonneg_left (base_slack hp) hd.le,F.correctionBound]

theorem high : highD N j a ≤ 2 * norm N j := by
  have hp := F.stage.large
  have hd := (exp_pos _).trans_le F.low
  have he : 4*a ≤ 1 :=
    ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.accuracy).cap.trans (exp_le_one_iff.mpr (by linarith))
  have hl := (le_max_right _ _).trans F.gap
  nlinarith [mul_le_mul_of_nonneg_left he hd.le]

theorem room : excluded N j h R < minimum N j a := by
  apply (F.stage.lowCount F.before).cap.trans_lt
  apply lt_of_lt_of_le _ (F.stage.min j)
  exact exp_lt_exp.mpr (by linarith [F.atTime,F.stage.large])

theorem box : Box N j B h a R (norm N j) (base μ) 2 :=
  ⟨F.stage.alive.trans_le (by linarith [time_mono N F.before]),
    F.room,(exp_pos _).trans_le F.low,(exp_pos _).le,by norm_num,F.lower,F.high⟩

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def cutoffPrice (μ : ℝ) (k : ℕ) := exp (-(μ/1000000)/(2*k:ℕ))
def lossRate (L r : ℝ) := r/(2*L)
def shift (N n k : ℕ) (a : ℝ) := -log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N)

structure Order (L r μ : ℝ) (k : ℕ) : Prop where
  half : 0 < k
  order : Term μ ((2*k:ℕ):ℝ)
  long : 4+4*lossRate L r ≤ ((2*k:ℕ):ℝ)*lossRate L r
  cost : (((2*k:ℕ):ℝ)+1)^2*complexity (2*k) ≤ exp (100*μ)

namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem enough : 0 < j := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  exact Nat.cast_pos.mp ((Real.sqrt_pos.mpr hn).trans_le F.start)

theorem lowLog (k : ℕ) : -log N/2 ≤ log j + shift N n k a := by
  have h := F.start
  rw [F.stage.sqr] at h
  have hh := log_le_log (exp_pos _) h
  rw [log_exp] at hh
  unfold shift
  linarith [F.stage.small,F.stage.volume,
    show 0 ≤ 3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N) by positivity]

omit [NeZero N] in
theorem indexBound (K : Order L r μ k) : Term (10*μ) (((4*(2*k):ℕ):ℝ)) := by
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul K.order).weak (by linarith [F.stage.large])

theorem shifted (K : Order L r μ k) : Term (-95*μ) (shift N n k a + log N) := by
  unfold shift
  rw [show -log N+a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N)+log N =
    a+3*((4*(2*k):ℕ):ℝ)*((n:ℝ)/N) by ring]
  exact F.stage.ν F.accuracy (F.indexBound K)

theorem highLog (K : Order L r μ k) :
    Term (-100*μ) (j*exp (shift N n k a+2*time N j)) := by
  have hh : shift N n k a + log N ≤ 1 :=
    (F.shifted K).cap.trans (exp_le_one_iff.mpr (by linarith [F.stage.large]))
  refine ⟨by positivity,le_trans ?_ F.stage.rare.cap⟩
  apply mul_le_mul (Nat.cast_le.mpr F.before) _ (by positivity) (by positivity)
  exact exp_le_exp.mpr (by linarith [time_mono N F.before])

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

omit [NeZero N] in
theorem positive : 0 < L := by linarith [F.stage.room,F.stage.large,F.stage.early]

def trace (K : Order L r μ k) :
    TraceScale N n j B h k a R (norm N j) (base μ) (cutoffPrice μ k) 2 where
  box := F.box
  half := K.half
  positive := exp_pos _
  β := (3*time N j)/(2*L)
  g := lossRate L r
  scale := div_nonneg (by unfold time;positivity) (by have := F.positive;positivity)
  gap := div_pos (by linarith [F.stage.room,F.stage.large]) (by have := F.positive;positivity)
  slack := by
    unfold lossRate
    rw [← add_div,div_le_iff₀ (by have := F.positive;positivity)]
    linarith [F.stage.late F.before]
  length := K.long
  start := F.enough
  exponent := by
    rw [F.stage.volume,div_mul_cancel₀ _ (by have := F.positive;positivity)]
  low := F.lowLog k
  high := (F.highLog K).cap.trans (exp_le_one_iff.mpr (by linarith [F.stage.large]))

theorem moment (K : Order L r μ k) (hp : 0 ≤ p) :
    (F.trace K).total / (norm N j)^(2*k) - (base μ)^(2*k)*(1-p) ≤ exp (-68*μ)+p := by
  have hk := F.stage.cumulative F.accuracy (F.indexBound K) F.before
  have hg : 5000*μ ≤ lossRate L r*log N := by
    unfold lossRate
    rw [F.stage.volume,div_mul_cancel₀ _ (by have := F.positive;positivity)]
    exact F.stage.room
  exact moment_limit F.stage.large F.enough K.order hp hk (F.shifted K) (F.highLog K)
    (excess_limit F.stage.large hg K.cost)

theorem trace_price (hm : 1000000 ≤ μ) (K : Order L r μ k) (hp : Term (-20*μ) p) :
    (F.trace K).price p ≤ exp (-20*μ+μ/100000) := by
  have he : cutoffPrice μ k ^ (2*k) = exp (-(μ/1000000)) := by
    have hk := K.half
    rw [cutoffPrice,← exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
  unfold TraceScale.price
  rw [he]
  have ha := F.moment K hp.nonneg
  have hh := (exponential (-68*μ)).sum (E := -20*μ+1) hp
    (by linarith [F.stage.large]) (by linarith)
  apply (div_le_div_of_nonneg_right ha (exp_pos _).le).trans
  exact ((hh.div (le_refl (exp (-(μ/1000000))))).weak (by linarith [hm])).cap

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

def width (N j : ℕ) := √(N:ℝ)*exp (-3*time N j)

theorem width_eq : width N j = exp (L-3*time N j) := by
  rw [width,F.stage.sqr,sub_eq_add_neg,exp_add,neg_mul]

theorem qmin : √(N:ℝ) * width N j / 2 ≤ minimum N j a := by
  rw [F.width_eq,F.minimum_eq]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [F.half,add_one_le_exp (-a)]) (by positivity)

theorem qmax : maximum N j a ≤ 2 * √(N:ℝ) * width N j := by
  rw [F.width_eq,F.maximum_eq,mul_assoc (2:ℝ),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((exp_small F.stage.small F.stage.loose).trans
    (by linarith [F.half])) (by positivity)

theorem norm_eq : norm N j = 3*((j:ℝ)/√(N:ℝ))*width N j := by
  have hn := F.stage.num
  have hp : 0 < (N:ℝ) := hn.symm ▸ exp_pos _
  unfold norm d width
  field_simp

theorem norm_cap (hn : (n:ℝ)/√(N:ℝ) ≤ μ) :
    norm N j ≤ 3*μ*width N j := by
  rw [F.norm_eq]
  have h : ((j:ℝ)/√(N:ℝ)) ≤ μ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr F.before) (by positivity)).trans hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (by unfold width;positivity)

theorem Hbound : highH N j a ≤ 10*(width N j)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh := pow_le_pow_left₀ (by unfold maximum;positivity) F.qmax 2
  rw [mul_pow,mul_pow,sq_sqrt hn.le] at hh
  unfold highH
  have ha := mul_le_mul_of_nonneg_right F.stage.loose
    (by positivity : 0 ≤ (maximum N j a)^2 / N)
  field_simp at ha ⊢
  nlinarith

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Window
variable (F : Window N n B h j L r μ a R)
include F

theorem growth {c : ℝ} (hc : 0 ≤ c) (hd : D ≤ c * width N j) :
    maxGrowth N j a D (2*highH N j a) ≤ (162+4*c)/√(N:ℝ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hm : 0 < minimum N j a := exp_pos _
  have h1 : 1/minimum N j a*(2*D) ≤ 4*c/√(N:ℝ) := by
    have hl := mul_le_mul_of_nonneg_left F.qmin hc
    have hu := mul_le_mul_of_nonneg_left hd (sqrt_nonneg (N:ℝ))
    field_simp
    linarith
  have h2 : √(N:ℝ)/(minimum N j a)^2*(2*(2*highH N j a)) ≤ 160/√(N:ℝ) := by
    have hl := pow_le_pow_left₀ (by unfold width;positivity) F.qmin 2
    rw [div_pow,mul_pow,sq_sqrt hn.le] at hl
    have hu := mul_le_mul_of_nonneg_left F.Hbound hn.le
    field_simp
    rw [sq_sqrt hn.le]
    linarith
  unfold maxGrowth
  apply (add_le_add (add_le_add le_rfl h1) h2).trans
  exact le_of_eq (by ring)

theorem slow (hn : (n:ℝ)/√(N:ℝ) ≤ μ) :
    maxGrowth N j a (highD N j a) (2*highH N j a) ≤ 200/√(N:ℝ) + 24*μ/√(N:ℝ) := by
  have hh := F.high.trans (mul_le_mul_of_nonneg_left (F.norm_cap hn) (by norm_num))
  rw [show 2*(3*μ*width N j) = 6*μ*width N j by ring] at hh
  apply (F.growth (by linarith [F.stage.large]) hh).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem fast (hn : (n:ℝ)/√(N:ℝ) ≤ μ) {ξ : ℝ} {l : ℕ}
    (hx : (2*(2:ℝ)+l)*ξ ≤ 1/μ) :
    maxGrowth N j a (boundary B h R (norm N j) 2 l ξ) (2*highH N j a) ≤ 200/√(N:ℝ) := by
  have hm := F.stage.large
  have hp : 0 < μ := by linarith
  have hq : 0 < norm N j := F.box.positive
  have h1 : exp (-100*μ) ≤ 1/μ := by
    rw [neg_mul,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le hp (by linarith [add_one_le_exp (100*μ)])
  have h2 := F.correctionBound.trans (mul_le_mul_of_nonneg_left h1 hq.le)
  have h3 := mul_le_mul_of_nonneg_left hx hq.le
  have he : boundary B h R (norm N j) 2 l ξ ≤ 6*width N j := by
    unfold boundary
    unfold correction at h2
    have hh := F.norm_cap hn
    have hu : norm N j*(1/μ) ≤ 3*width N j := by field_simp;linarith
    linarith
  exact (F.growth (by norm_num) he).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Window
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

structure Base (N o j B h : ℕ) (L r μ a R I : ℝ) (k q : ℕ) : Prop where
  stage : Stage N (o+j) B h L r μ a R
  early : √(N:ℝ) ≤ o
  endTime : ((o+j:ℕ):ℝ)/√(N:ℝ) ≤ μ
  large : 1000000 ≤ μ
  accuracy : Term (-100*μ) a
  initial : Term (-r/5) I
  order : Order L r μ k
  volume : Term μ ((N:ℝ)^(((q+2:ℕ):ℝ)⁻¹))

namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

omit [NeZero N] in
theorem window {i : ℕ} (hi : i ∈ interval o j) :
    Window N (o+j) B h i L r μ a R := by
  refine ⟨F.stage,below hi,?_,F.accuracy⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact F.early.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

omit [NeZero N] in
theorem range_bound {l : ℕ} (hl : l ≤ j) :
    (l:ℝ)/√(N:ℝ) ≤ μ :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (show l ≤ o+j by omega)) (by positivity)).trans
    F.endTime

omit [NeZero N] in
theorem growth {l : ℕ} (hl : l ≤ j) :
    (∑ _i ∈ range l, 200/√(N:ℝ)) + 1 ≤ 201*μ := by
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_left_comm]
  linarith [F.range_bound hl,F.large]

theorem drift {l : ℕ} (hl : l ≤ j) :
    Term (-r+51*μ) (∑ i ∈ range l, F.stage.terms.bias (o+i)) := by
  have hn := F.stage.indices (show l ≤ o+j by omega)
  exact (hn.total (fun _ _ => exponential (-L-r+50*μ))).weak (by linarith)

theorem estimate {l : ℕ} (hl : l ≤ j) :
    limitError N q l I (exp (-2*r/5)) 1 (fun _ => 200/√(N:ℝ))
      (fun i => F.stage.terms.bias (o+i)) ≤ exp (-r/10) := by
  have hm := F.large
  have hr := F.stage.room
  have he := F.initial.sum (E := -r/5+μ) ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential (-2*r/5)))
    (by linarith) (by linarith)
  have hh := he.sum (E := -r/5+2*μ) (F.drift hl) (by linarith) (by linarith)
  have ht := (F.volume.mul ((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hh)).mul ((exponential _).weak (F.growth hl))
  exact (ht.weak (by linarith)).cap

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

def noise (μ : ℝ) := 2*exp (-20*μ+μ/100000)

theorem trace (hp : Term (-20*μ) p) {i : ℕ} (hi : i ∈ interval o j) :
    p + ((F.window hi).trace F.order).price p ≤ noise μ := by
  unfold noise
  rw [two_mul]
  exact add_le_add (hp.weak (by linarith [F.large])).cap
    ((F.window hi).trace_price F.large F.order hp)

theorem rows {l : ℕ} (hl : l < j) :
    0 < highD N (o+l) a ∧ 0 < 2*highH N (o+l) a := by
  have ha := F.stage.small
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := (F.window (show o+l ∈ interval o j from
    mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).enough
  unfold highD highH maximum
  have h : 0 < ((o+l:ℕ):ℝ) := Nat.cast_pos.mpr hp
  constructor <;> positivity

def refineRows (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) :
    RestartScale N o j B h R I a p (exp (-r/10)) F.stage.terms.bias where
  q := q
  d := norm N
  c := fun _ => base μ
  δ := fun _ => cutoffPrice μ k
  k := fun _ => k
  r := fun _ => 200/√(N:ℝ)
  ω := fun _ => 24*μ/√(N:ℝ)
  e := fun _ => noise μ
  L := fun _ => 2
  K := 1
  b := exp (-2*r/5)
  hb := exp_pos _
  hi := F.initial.nonneg
  hc := zero_le_one
  nonneg := F.accuracy.nonneg
  openAt := F.stage.alive
  hw := by intros;have := F.large;positivity
  hr := by intros;positivity
  positive := fun _ hl => F.rows hl
  F := fun _ hi => (F.window hi).trace F.order
  D := fun _ _ => D
  fast := fun l hl => (F.window (show o+l ∈ interval o j from
    mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).fast F.endTime hx
  slow := fun l hl => by
    rw [one_mul]
    exact (F.window (show o+l ∈ interval o j from
      mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩)).slow F.endTime
  ht := fun _ hi => F.trace hp hi
  bound := fun _ hl => F.estimate hl

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

omit [NeZero N] in
theorem contribution (hh : 48*μ^2 ≤ exp (μ/100000)) :
    Term (-20*μ+μ/50000)
      (∑ _i ∈ interval o j, 24*μ/√(N:ℝ)*noise μ) := by
  have hp : 0 < μ := by linarith [F.large]
  have hj : (interval o j).card ≤ j := card_image_le.trans (card_range _).le
  have hn := F.range_bound (le_refl j)
  rw [sum_const,nsmul_eq_mul]
  unfold noise
  refine ⟨by positivity,?_⟩
  have hu : ((interval o j).card:ℝ)/√(N:ℝ) ≤ μ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans hn
  have hv : ((interval o j).card:ℝ)*(24*μ/√(N:ℝ)*2) ≤ exp (μ/100000) := by
    apply le_trans _ hh
    rw [show ((interval o j).card:ℝ)*(24*μ/√(N:ℝ)*2) = 48*(μ*(((interval o j).card:ℝ)/√(N:ℝ))) by ring]
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  rw [← mul_assoc (24*μ/√(N:ℝ)),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans
  rw [← exp_add];exact le_of_eq (by congr 1;ring)

theorem cost (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) (hl : Term μ L)
    (hh : 48*μ^2 ≤ exp (μ/100000)) :
    Term (-20*μ+μ/50000+1)
      (renewal (F.refineRows hp D hx) (exp (-r+51*μ)) (exp (-r+30*μ))) := by
  have hm := F.large
  have hs := F.stage.room.trans F.stage.early
  have he := (((Rates.small F.stage.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (natural F.stage.num.le)).mul
    ((exponential _).weak (F.stage.noise hl)))
  exact he.sum (F.contribution hh) (by linarith) (by linarith)

theorem paid (hp : Term (-20*μ) p) (D : Levels N q 2 (cutoffPrice μ k))
    (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ) (hl : Term μ L)
    (hh : 48*μ^2 ≤ exp (μ/100000)) {μ' : ℝ} (hs : μ' ≤ 9999*μ/10000) :
    p + renewal (F.refineRows hp D hx) (exp (-r+51*μ)) (exp (-r+30*μ)) + exp (-70*L)
      ≤ exp (-20*μ') := by
  have hm := F.large
  have ht := F.stage.room.trans F.stage.early
  have hu := hp.sum (E := -20*μ+μ/50000+2) (F.cost hp D hx hl hh) (by linarith) (by linarith)
  exact (hu.sum (exponential _) (by linarith) (by linarith)).cap
end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Base
variable {q : ℕ} (F : Base N o j B h L r μ a R I k q)
include F

theorem advance {r' μ' : ℝ}
    (P : Schedule N B h o R I (o+j) a (exp (-20*μ)))
    (D : Levels N q 2 (cutoffPrice μ k)) (hx : (2*(2:ℝ)+D.levels)*D.ξ ≤ 1/μ)
    (hl : Term μ L) (hh : 48*μ^2 ≤ exp (μ/100000)) (hs : μ' ≤ 9999*μ/10000)
    (A : Stage N n B h L r' μ' (exp (-r'/30)) R) (hl' : Term μ' L)
    (hg : 100000 ≤ R) (hb : exp 2*(n*Row.r N n)+40*log N ≤ B)
    (hB : 100000*log N ≤ h*R) (ha : a ≤ exp (-r'/30))
    (hr : r' ≤ r) (hj : o+j ≤ n) (hj' : 0 < j)
    (hd : 6*(time N n-time N (o+j))+14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r'/50) :
    Schedule N B h o R I n (exp (-r'/30)) (exp (-20*μ')) := by
  have he := exponential (-20*μ)
  have hw : Term (-r'/10) I := F.initial.weak (by linarith [A.room,A.large])
  exact A.renew hl' hg hb hB rfl ha F.stage P (F.refineRows he D hx)
    (F.paid he D hx hl hh hs) hj hj' hw ((exponential _).weak (by linarith)) hd

end Base
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

structure Parameters (L r μ σ : ℝ) : Prop where
  large : 1000000 ≤ μ
  size : 5000*μ ≤ r
  room : r ≤ L
  log : exp σ = L
  high : 100 ≤ σ
  low : 1000000*σ ≤ μ
  scale : 10000000000 * σ * L^2 ≤ μ^3

def index (L μ : ℝ) := ⌈2*L/μ⌉₊
def bins (L : ℝ) := ⌈10*L⌉₊

namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem left : 0 < μ := by linarith [A.large]
theorem right : 0 < L := by linarith [A.large,A.size,A.room]

theorem below : 2*L ≤ (index L μ:ℝ)*μ := by
  rw [← div_le_iff₀ A.left]
  exact Nat.le_ceil _

theorem above : (index L μ:ℝ)*μ ≤ 3*L := by
  have h : (index L μ:ℝ) ≤ 2*L/μ+1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith [A.right]) A.left.le)).le
  have hh := mul_le_mul_of_nonneg_right h A.left.le
  rw [add_mul,div_mul_cancel₀ _ A.left.ne'] at hh
  linarith [A.size,A.room,A.large]

theorem positive : 0 < index L μ := by
  by_contra! h
  have hh := A.below
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hh
  linarith [A.right]

theorem cap : (index L μ:ℝ) ≤ L := by
  apply le_of_mul_le_mul_right _ A.left
  exact A.above.trans (by nlinarith [A.right,A.large])

theorem small : Term μ L :=
  ⟨A.right.le,A.log.symm.le.trans (exp_le_exp.mpr (by linarith [A.high,A.low]))⟩

theorem simple {x : ℝ} (hx : 0 ≤ x) (he : x ≤ 100*L) : Term (2*σ) x := by
  refine ⟨hx,he.trans ?_⟩
  rw [two_mul,exp_add,A.log]
  exact mul_le_mul_of_nonneg_right (by rw [← A.log];linarith [A.high,add_one_le_exp σ]) A.right.le

theorem span : 10000000*σ*((index L μ:ℝ)+2)^2 ≤ μ := by
  have hs : ((index L μ:ℝ)+2)*μ ≤ 4*L := by linarith [A.above,A.size,A.room,A.large]
  have hl := pow_le_pow_left₀ (mul_nonneg (by positivity) A.left.le) hs 2
  apply le_of_mul_le_mul_right _ (pow_pos A.left 2)
  rw [mul_assoc (10000000*σ),← mul_pow]
  apply (mul_le_mul_of_nonneg_left hl (by linarith [A.high] : 0 ≤ 10000000*σ)).trans
  nlinarith [A.scale,mul_nonneg (show 0 ≤ σ by linarith [A.high]) (sq_nonneg L)]
end Parameters
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

theorem powTerm (h : Term E x₀) (m : ℕ) : Term (m*E) (x₀^m) := by
  refine ⟨pow_nonneg h.nonneg m,?_⟩
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ h.nonneg h.cap _

namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem total : Term (2*σ) (((2*index L μ:ℕ):ℝ)) :=
  A.simple (by positivity) (by push_cast;linarith [A.cap,A.right])

theorem bill :
    (((2*index L μ:ℕ):ℝ)+1)^2*complexity (2*index L μ) ≤ exp (100*μ) := by
  let k := index L μ
  let m : ℕ := 2*k
  have hp : (m:ℝ) = 2*(k:ℝ) := by unfold m;push_cast;rfl
  have hk : (k:ℝ) ≤ L := A.cap
  have hh : 100 ≤ L := by linarith [A.large,A.room,A.size]
  have h1 := A.simple (x := (m:ℝ)+1) (by positivity) (by linarith)
  have h2 := A.simple (x := 1+3*(m:ℝ)) (by positivity) (by linarith)
  have h3 := A.simple (x := 6*m+6) (by positivity) (by linarith)
  apply ((h1.sq.mul (h2.mul (powTerm h3 m))).weak _).cap
  have hs : 10000000*σ*((k:ℝ)+2)^2 ≤ μ := A.span
  rw [hp]
  have ho : 0 ≤ σ := by linarith [A.high]
  nlinarith [mul_nonneg ho (sq_nonneg (k:ℝ)),mul_nonneg ho (Nat.cast_nonneg k)]

theorem order : Order L r μ (index L μ) := by
  refine ⟨A.positive,A.total.weak (by linarith [A.high,A.low]),?_,A.bill⟩
  unfold lossRate
  push_cast
  have hl := A.right
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left A.size (Nat.cast_nonneg (index L μ)),
    A.room,A.below]

theorem top : (bins L:ℝ) ≤ 10*L+1 :=
  (Nat.ceil_lt_add_one (by linarith [A.right])).le

omit A in
theorem start : 10*L ≤ (bins L:ℝ) := Nat.le_ceil _

theorem root {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    Term μ ((N:ℝ)^(((index L μ+2:ℕ):ℝ)⁻¹)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [rpow_def_of_pos hp,hn,← div_eq_mul_inv]
  apply (exponential _).weak
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith [A.below,A.left]

end Parameters
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem xi :
    (4*(2:ℝ))^(index L μ) * cutoffPrice μ (index L μ)^2 ≤
      exp (-5*σ)^(index L μ + 2) := by
  let k := index L μ
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.positive
  have hu : (4*(2:ℝ)) ≤ exp σ := by linarith [A.high,add_one_le_exp σ]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu _)
    (sq_nonneg _)).trans
  unfold cutoffPrice
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  change (k:ℝ)*σ + 2*(-(μ/1000000)/(2*k)) ≤ ((k:ℝ)+2)*(-5*σ)
  field_simp
  have hs : 10000000*σ*((k:ℝ)+2)^2 ≤ μ := A.span
  have hh : 0 ≤ σ := by linarith [A.high]
  nlinarith [mul_nonneg hh (sq_nonneg (k:ℝ)),mul_nonneg hh hk.le]

theorem layers {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    3 * (N:ℝ)^(((index L μ+2:ℕ):ℝ)⁻¹) ≤ 2^(bins L) * exp (-5*σ) := by
  have hle : exp (1/2) ≤ 2 := by
    linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  apply (mul_le_mul (by linarith [A.high,add_one_le_exp σ] : (3:ℝ) ≤ exp σ)
    (A.root hn).cap (A.root hn).nonneg (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le hle _) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith [start (L := L),A.size,A.room,A.low,A.high]

def levels {N : ℕ} [NeZero N] (hn : Real.log N = 2*L) :
    Levels N (index L μ) 2 (cutoffPrice μ (index L μ)) where
  levels := bins L
  ξ := exp (-5*σ)
  scale := (exp_pos _).le
  small := A.xi
  volume := A.layers hn

theorem mixing : (2*(2:ℝ)+bins L)*exp (-5*σ) ≤ 1/μ := by
  have h1 := A.simple (x := 2*2+bins L) (by positivity)
    (by linarith [A.top,A.size,A.room,A.large])
  have h2 := A.simple A.left.le (by linarith [A.size,A.room,A.large])
  rw [le_div_iff₀ A.left]
  exact ((h1.mul (exponential _)).mul h2).cap.trans
    (exp_le_one_iff.mpr (by linarith [A.high]))
end Parameters
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Parameters
variable {σ : ℝ} (A : Parameters L r μ σ)
include A

theorem weighting : 48*μ^2 ≤ exp (μ/100000) := by
  have ht : Term σ μ := ⟨A.left.le,by rw [A.log];linarith [A.size,A.room,A.large]⟩
  have hs : Term σ 48 := ⟨by norm_num,by linarith [A.high,add_one_le_exp σ]⟩
  exact ((hs.mul ht.sq).weak (by linarith [A.low,A.high])).cap

theorem step (P : Schedule N B h o R I (o+j) a (exp (-20*μ)))
    (F : Stage N (o+j) B h L r μ a R) (ho : √(N:ℝ) ≤ o)
    (hF : ((o+j:ℕ):ℝ)/√(N:ℝ) ≤ μ)
    (hm : Term (-100*μ) a) (hi : Term (-r/5) I)
    {r' μ' : ℝ} (A' : Parameters L r' μ' σ)
    (hs : μ' ≤ 9999*μ/10000)
    (Z : Stage N n B h L r' μ' (exp (-r'/30)) R)
    (hg : 100000 ≤ R) (hb : exp 2*(n*Row.r N n)+40*Real.log N ≤ B)
    (hB : 100000*Real.log N ≤ h*R) (ha : a ≤ exp (-r'/30))
    (hr : r' ≤ r) (hj : o+j ≤ n) (hj' : 0 < j)
    (hd : 6*(time N n-time N (o+j))+14*(((n-(o+j):ℕ):ℝ)/√(N:ℝ)) ≤ r'/50) :
    Schedule N B h o R I n (exp (-r'/30)) (exp (-20*μ')) := by
  have H : Base N o j B h L r μ a R I (index L μ) (index L μ) :=
    ⟨F,ho,hF,A.large,hm,hi,A.order,A.root F.volume⟩
  exact H.advance P (A.levels F.volume) A.mixing A.small A.weighting hs Z A'.small
    hg hb hB ha hr hj hj' hd

end Parameters
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def distance (N : ℕ) (L : ℝ) (n : ℕ) := L - 3*time N n
def margin (N : ℕ) (L : ℝ) (n : ℕ) := distance N L n/5000
def origin (N : ℕ) := ⌈√(N:ℝ)⌉₊
def tolerance (N : ℕ) (L : ℝ) (n : ℕ) :=
  if 999*L/1000 ≤ distance N L n then exp (-L/5) else exp (-distance N L n/30)
def limit (L : ℝ) := ⌈1000000*L⌉₊

structure Horizon (N : ℕ) (L R σ : ℝ) : Prop where
  logN : Real.log N = 2*L
  scale : Parameters L R (R/5000) σ

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

omit [NeZero N] in
theorem large : 1000000 ≤ L := by linarith [H.scale.large,H.scale.room]

omit [NeZero N] in
theorem growth : 100000 ≤ R := by linarith [H.scale.large]

omit [NeZero N] in
theorem param (hr : R ≤ distance N L n) :
    Parameters L (distance N L n) (margin N L n) σ := by
  have h : R/5000 ≤ margin N L n := by unfold margin;linarith
  refine ⟨H.scale.large.trans h,by unfold margin;linarith,?_,H.scale.log,
    H.scale.high,H.scale.low.trans h,H.scale.scale.trans (pow_le_pow_left₀ ?_ h _)⟩
  · unfold distance
    exact sub_le_self _ (by unfold time;positivity)
  linarith [H.scale.large]

omit [NeZero N] in
theorem root_small : √L ≤ R/5000 := by
  let z := R/5000
  have hp : 0 < z := by unfold z;linarith [H.scale.large]
  have hl : 0 < L := H.scale.right
  have hh : z ≤ L := by unfold z;linarith [H.scale.large,H.scale.room]
  have hs : 10000000000*σ*L^2 ≤ z^3 := H.scale.scale
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp.le,?_⟩
  apply le_of_mul_le_mul_left _ hl
  change L*L ≤ L*z^2
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg z),
    mul_le_mul_of_nonneg_right H.scale.high (sq_nonneg L)]

theorem ratio (hr : R ≤ distance N L n) :
    ((n:ℝ)/√(N:ℝ))^2 ≤ L := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : 0 ≤ distance N L n := by linarith [H.growth]
  rw [div_pow,sq_sqrt hn.le]
  unfold distance time at hh
  field_simp at hh ⊢
  nlinarith

theorem count (hr : R ≤ distance N L n) :
    (n:ℝ)/√(N:ℝ) ≤ R/5000 := by
  exact (Real.le_sqrt_of_sq_le (H.ratio hr)).trans H.root_small

end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

omit [NeZero N] in
theorem cap (hr : R ≤ distance N L n) : Term (margin N L n) (limit L:ℝ) := by
  have hp := H.param hr
  have hm := H.large
  have ht : (limit L:ℝ) ≤ 1000000*L+1 := (Nat.ceil_lt_add_one (by linarith)).le
  refine ⟨by positivity,ht.trans ?_⟩
  have hl : 1000001 ≤ exp σ * exp σ * exp σ * exp σ := by
    rw [H.scale.log];nlinarith [show 1000000^2 ≤ L^2 from pow_le_pow_left₀ (by norm_num) hm 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) hm 4]
  have hu : 1000000*L+1 ≤ 1000001*L := by linarith
  apply (hu.trans (mul_le_mul_of_nonneg_right hl H.scale.right.le)).trans
  rw [← H.scale.log,← exp_add,← exp_add,← exp_add,← exp_add]
  exact exp_le_exp.mpr (by rw [H.scale.log];linarith [hp.low,hp.high])

omit [NeZero N] in
theorem order : 100000*log N ≤ limit L*R := by
  have hp := (Nat.le_ceil (1000000*L))
  change 1000000*L ≤ (limit L:ℝ) at hp
  nlinarith [H.logN,H.growth,H.large]

theorem rep (hr : R ≤ distance N L n) :
    exp 2*(n*Row.r N n)+40*log N ≤ limit L := by
  have he : exp 2 ≤ 16 := by
    have ha : exp (1/2) ≤ 2 := by linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    have ht := pow_le_pow_left₀ (exp_pos _).le ha 4
    rw [← exp_nat_mul] at ht
    norm_num at ht
    exact ht
  have hl : (n:ℝ)/√(N:ℝ) ≤ L := (H.count hr).trans
    (by linarith [H.scale.room,H.scale.large])
  have hh : n*Row.r N n ≤ 4*L := by
    unfold Row.r
    rw [show (n:ℝ)*((3*n/√(N:ℝ)+1)/√(N:ℝ)) =
      3*((n:ℝ)/√(N:ℝ))^2+n/√(N:ℝ) by ring]
    linarith [H.ratio hr]
  have hu := mul_le_mul he hh (by unfold Row.r;positivity) (by norm_num)
  exact (show exp 2*(n*Row.r N n)+40*log N ≤ 1000000*L by
    linarith [H.logN,H.large]).trans (Nat.le_ceil _)

end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem num : (N:ℝ) = exp (2*L) := by
  rw [← H.logN,exp_log (by exact_mod_cast NeZero.pos N : 0 < (N:ℝ))]

theorem sqr : √(N:ℝ) = exp L := by
  rw [H.num,two_mul,exp_add,sqrt_mul_self (exp_pos _).le]

theorem endTime (hr : R ≤ distance N L n) :
    (n:ℝ)/√(N:ℝ) ≤ margin N L n :=
  (H.count hr).trans (by unfold margin;linarith)

theorem length (hr : R ≤ distance N L n) : Term (L+margin N L n) (n:ℝ) := by
  have hh := H.endTime hr
  rw [H.sqr,div_le_iff₀ (exp_pos _)] at hh
  refine ⟨by positivity,hh.trans ?_⟩
  rw [exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (margin N L n)]) (exp_pos _).le

theorem horizon (hr : R ≤ distance N L n) : n ≤ N := by
  have hp := H.param hr
  have hm := (H.length hr).weak (show L+margin N L n ≤ 2*L by
    linarith [hp.room,hp.size,hp.large])
  exact_mod_cast hm.cap.trans H.num.ge

theorem stage (hr : R ≤ distance N L n) (ha : 0 ≤ a) (he : a ≤ 1) :
    Stage N n (limit L) (limit L) L (distance N L n) (margin N L n) a R :=
  ⟨by linarith [(H.param hr).large],(H.param hr).size,by unfold margin;linarith,H.logN,ha,he,
    H.length hr,le_rfl,H.cap hr,H.cap hr⟩

omit [NeZero N] in
theorem toleranceCost (hr : R ≤ distance N L n) :
    Term (-100*margin N L n) (tolerance N L n) := by
  have hp := H.param hr
  unfold tolerance
  split <;> exact (exponential _).weak (by linarith [hp.room,hp.size,hp.large])

theorem period (hr : R ≤ distance N L n) :
    Stage N n (limit L) (limit L) L (distance N L n) (margin N L n) (tolerance N L n) R := by
  have ht := H.toleranceCost hr
  exact H.stage hr ht.nonneg (ht.cap.trans (exp_le_one_iff.mpr (by linarith [(H.param hr).large])))

end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem origin_size (ht : distance N L n ≤ 9999*L/10000) : origin N < n := by
  by_contra! hn
  have h0 : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ho : 1 ≤ √(N:ℝ) := one_le_sqrt.mpr (by
    exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
  have hb : (origin N:ℝ) ≤ √(N:ℝ)+1 := (Nat.ceil_lt_add_one (sqrt_nonneg _)).le
  have h1 : (n:ℝ) ≤ 2*√(N:ℝ) := by linarith [show (n:ℝ) ≤ origin N by exact_mod_cast hn]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow,sq_sqrt h0.le] at h2
  have he : time N n ≤ 2 := by
    rw [time,div_le_iff₀ (by positivity)]
    linarith
  unfold distance at ht
  linarith [H.large]

theorem previous (hr : R ≤ distance N L n) (ht : distance N L n < 999*L/1000) :
    ∃ m < n, 10002*distance N L n/10000 ≤ distance N L m ∧
      distance N L m ≤ 10003*distance N L n/10000 := by
  let x := 10002*distance N L n/10000
  have hx : distance N L n < x := by unfold x;linarith [H.growth]
  have hh : x < L := by unfold x;linarith [H.large]
  have he : ∃ i, distance N L i < x := ⟨n,hx⟩
  have hp := Nat.find_spec he
  have hm : Nat.find he ≤ n := Nat.find_min' he hx
  have hn : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,show distance N L 0 = L by simp [distance,time]] at hp
    linarith
  let m := Nat.find he - 1
  have h1 : m < Nat.find he := by unfold m;omega
  have h2 : m+1 = Nat.find he := by unfold m;omega
  refine ⟨m,h1.trans_le hm,le_of_not_gt (Nat.find_min he h1),?_⟩
  have h3 : m+1 ≤ N := h2.trans_le (hm.trans (H.horizon hr))
  have h4 : time N (m+1)-time N m ≤ 1 := by
    have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    have h5 : (m:ℝ)+1 ≤ N := by exact_mod_cast h3
    unfold time
    push_cast
    field_simp
    nlinarith
  rw [← h2] at hp
  have hd : distance N L m ≤ distance N L (m+1)+3 := by unfold distance;linarith
  unfold x at hp
  linarith [H.growth]
end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def track (N : ℕ) (L R : ℝ) (n : ℕ) :=
  Schedule N (limit L) (limit L) (origin N) R (exp (-L/5))
    n (tolerance N L n) (exp (-20*margin N L n))

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem beginTrack (hr : R ≤ distance N L n) (he : 999*L/1000 ≤ distance N L n) :
    track N L R n := by
  have A := H.param hr
  have ha : tolerance N L n = exp (-L/5) := by simp [tolerance,he]
  have hh := (H.period hr).initial A.small H.growth (H.rep hr) H.order he ha
    (show exp (-70*L) ≤ exp (-20*margin N L n) from exp_le_exp.mpr
      (by linarith [A.size,A.room,A.large])) (H.endTime hr) (origin N)
  unfold track
  rw [ha] at hh ⊢
  exact hh

theorem renewTrack (hr : R ≤ distance N L n) (he : distance N L n < 999*L/1000)
    (hj : 0 < j) (hm : origin N + j ≤ n)
    (hlo : 10002*distance N L n/10000 ≤ distance N L (origin N+j))
    (hhi : distance N L (origin N+j) ≤ 10003*distance N L n/10000)
    (h : track N L R (origin N+j)) : track N L R n := by
  let m := origin N+j
  have hh : distance N L n ≤ distance N L m := by unfold m;linarith [H.growth]
  have hR := hr.trans hh
  have A := H.param hR
  have F := H.param hr
  have ho : √(N:ℝ) ≤ origin N := Nat.le_ceil _
  have hi : Term (-distance N L m/5) (exp (-L/5)) :=
    (exponential _).weak (by linarith [A.room])
  have hs : margin N L n ≤ 9999*margin N L m/10000 := by
    unfold margin m;linarith [H.growth]
  have ha : tolerance N L m ≤ exp (-distance N L n/30) := by
    unfold tolerance
    split <;> apply exp_le_exp.mpr <;> linarith [F.room,F.size,F.large]
  have hg : exp (-distance N L n/30) = tolerance N L n := by
    simp [tolerance,not_le.mpr he]
  have hz := H.period hr
  rw [← hg] at hz
  have hd : 6*(time N n-time N m)+14*(((n-m:ℕ):ℝ)/√(N:ℝ)) ≤ distance N L n/50 := by
    have hy := (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le n m)) (show 0 ≤ √(N:ℝ) by positivity)).trans (H.count hr)
    change distance N L m ≤ _ at hhi
    unfold distance at hhi hr ⊢
    linarith [H.growth]
  unfold track
  rw [← hg]
  exact A.step h (H.period hR) ho (H.endTime hR) (H.toleranceCost hR) hi F hs
    hz H.growth (H.rep hr) H.order ha hh hm hj hd

end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}

def model (N : ℕ) (L R : ℝ) (n : ℕ) : Config :=
  ⟨limit L,limit L,origin N,R,exp (-L/5),tolerance N L n⟩

namespace Horizon
variable {σ : ℝ} (H : Horizon N L R σ)
include H

theorem iteration (hr : R ≤ distance N L n) : track N L R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 999*L/1000 ≤ distance N L n
    · exact H.beginTrack hr ht
    obtain ⟨m,hm,hl,hh⟩ := H.previous hr (lt_of_not_ge ht)
    have he : origin N < m := H.origin_size (by linarith [H.large])
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he.le
    subst m
    have hn := ih (origin N+j) hm (by linarith [H.growth])
    exact H.renewTrack hr (lt_of_not_ge ht) (by omega) hm.le hl hh hn

theorem trajectory (hr : R ≤ distance N L n) :
    satisfies N n (model N L R n) (exp (-20*margin N L n)) := H.iteration hr

theorem failure (hr : R ≤ distance N L n) :
    loss ((model N L R n).guarded N) n ≤ exp (-20*margin N L n) :=
  (Schedule.build (H.trajectory hr)).bound

end Horizon
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}

structure Last (N j : ℕ) (L R σ r μ : ℝ) : Prop where
  global : Horizon N L R σ
  actual : r = distance N L j
  scale : μ = r/5000
  distance : R ≤ r
  tiny : 10^70 * σ * r ≤ L
  large : 10^80 ≤ σ

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem params : Parameters L r μ σ := by
  rw [Z.scale,Z.actual]
  exact Z.global.param (Z.actual ▸ Z.distance)

omit [NeZero N] in
theorem huge : 10^80 ≤ μ := by linarith [Z.params.low,Z.large]

omit [NeZero N] in
theorem short : 10^70 * r ≤ L := by nlinarith [Z.large,Z.tiny,Z.params.size,Z.params.large]

omit [NeZero N] in
theorem cutoff : tolerance N L j = exp (-r/30) := by
  rw [tolerance,← Z.actual]
  have h : ¬999*L/1000 ≤ r := by linarith [Z.short,Z.global.large]
  simp [h]

theorem phase : Stage N j (limit L) (limit L) L r μ (tolerance N L j) R := by
  rw [Z.scale,Z.actual]
  exact Z.global.period (Z.actual ▸ Z.distance)

theorem time_eq : (j:ℝ)^2 = (2/3)*(N:ℝ)*(L-r) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [Z.actual,Spectral.distance,time]
  field_simp
  ring

theorem atLeast : √(N:ℝ) ≤ j := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [Z.time_eq]
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  nlinarith [mul_le_mul_of_nonneg_left
    (show 2 ≤ L-r by linarith [Z.short,Z.global.large]) hn.le]

theorem finish :
    Window N j (limit L) (limit L) j L r μ (tolerance N L j) R := by
  refine ⟨Z.phase,le_rfl,Z.atLeast,?_⟩
  rw [Z.cutoff]
  exact (exponential _).weak (by linarith [Z.params.large,Z.params.size])

theorem rho : 0 ≤ intensity N j ∧ intensity N j ≤ 1/L := by
  have hj := Z.finish.enough
  have hh : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := Z.params.right
  refine ⟨by unfold intensity;positivity,?_⟩
  unfold intensity
  rw [div_le_div_iff₀ (by positivity) hp,Z.time_eq]
  nlinarith [mul_le_mul_of_nonneg_left (show r ≤ L/2 by linarith [Z.short,Z.global.large]) hh.le]

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}

def mesh (N : ℕ) := 4*N^2
def span (d : ℝ) := 3*log (1+d)/2
def rad (d : ℝ) (L : ℝ) := 4*d^2/L
def tiny (μ : ℝ) := exp (-80*μ)
def alpha (μ : ℝ) := exp (-70*μ)
def epsilon (μ : ℝ) := exp (-20*μ)

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem low : exp r ≤ norm N j := by
  have h := Z.finish.low
  rwa [← show r = L-3*time N j from Z.actual] at h

theorem high : norm N j ≤ exp (r+2*σ) := by
  have ht := Z.finish.norm_cap (Z.global.endTime
    (Z.actual ▸ Z.distance) |>.trans (by rw [margin,← Z.actual,Z.scale]))
  rw [Z.finish.width_eq,← show r = L-3*time N j from Z.actual] at ht
  rw [add_comm,exp_add]
  apply ht.trans
  exact mul_le_mul_of_nonneg_right (Z.params.simple (x := 3*μ)
    (by linarith [Z.huge]) (by linarith [Z.params.size,Z.params.room,Z.huge])).cap
    (exp_pos _).le

theorem horizon : 4 ≤ log (1+norm N j) := by
  have hd := Z.finish.box.positive
  have hh := Z.low
  rw [← exp_le_exp,exp_log (by positivity)]
  exact (exp_le_exp.mpr (show (4:ℝ) ≤ r by linarith [Z.huge,Z.params.size])).trans
    (hh.trans (by linarith))

theorem log_d : log (1+norm N j) ≤ 2*r := by
  have hd := Z.finish.box.positive
  rw [← exp_le_exp,exp_log (by positivity)]
  have h : Term (r+2*σ) (norm N j) := ⟨hd.le,Z.high⟩
  have hl : Term 0 1 := ⟨zero_le_one,by simp⟩
  exact (hl.sum h (by linarith [Z.huge,Z.params.size])
    (by linarith [Z.params.low,Z.params.size,Z.large])).cap

theorem nominal : norm N j ≤ N :=
  Z.high.trans ((exp_le_exp.mpr
    (by linarith [Z.params.low,Z.params.size,Z.short,Z.large] : r+2*σ ≤ 2*L)).trans Z.global.num.ge)

theorem mesh_small : norm N j / mesh N * exp 2 * 2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : exp 2 ≤ 2*(N:ℝ) :=
    (exp_le_exp.mpr (by linarith [Z.global.large] : (2:ℝ) ≤ 2*L)).trans
      (Z.global.num.ge.trans (by linarith))
  unfold mesh;push_cast
  field_simp
  nlinarith [mul_le_mul Z.nominal hh (exp_pos _).le hn.le]

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem grid : scalarGrid (intensity N j) (norm N j/mesh N) (mesh N) ≤ span (norm N j) := by
  have hN := NeZero.pos N
  have hm : NeZero (mesh N) := ⟨by unfold mesh;positivity⟩
  have hd := Z.finish.box.positive
  have hh : norm N j/mesh N ≤ 1/2 := by
    have h1 : norm N j/mesh N ≤ norm N j/mesh N * exp 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_exp (by norm_num))
    linarith [Z.mesh_small]
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (scalar_endpoint Z.rho.1 hd hh Z.horizon)

theorem span_bound : 0 ≤ span (norm N j) ∧ span (norm N j)+1 ≤ 4*r := by
  unfold span
  constructor <;> linarith [Z.horizon,Z.log_d,Z.huge,Z.params.size]

theorem Zsize : Term (2*σ) (span (norm N j)+1) :=
  Z.params.simple (by linarith [Z.span_bound.1]) (by linarith [Z.span_bound.2,Z.params.room,Z.global.large])

theorem inverse : Term (-r) (1/norm N j) := by
  rw [show -r = 0-r by ring]
  exact (show Term 0 1 from ⟨zero_le_one,by simp⟩).div Z.low

theorem step : Term (2*σ-r) ((span (norm N j)+1)/norm N j) :=
  Z.Zsize.div Z.low

theorem sparse : (span (norm N j)+1)/norm N j ≤ 1/4 := by
  have hh := Z.step.weak (show 2*σ-r ≤ -4 by
    linarith [Z.params.low,Z.params.size,Z.large])
  apply hh.cap.trans
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])

theorem slope : intensity N j*(2*span (norm N j)+1) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right Z.rho.2 (by linarith [Z.span_bound.1] :
    0 ≤ 2*span (norm N j)+1)).trans
  rw [one_div,inv_mul_le_iff₀ Z.params.right]
  linarith [Z.short,Z.span_bound.2,Z.params.size,Z.huge]

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem mean : norm N j ^ 2 * intensity N j = 3/2 * (exp r)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hj := Z.finish.enough
  have he : Window.width N j = exp r := by rw [Z.finish.width_eq,Z.actual];rfl
  rw [Z.finish.norm_eq,he,intensity]
  field_simp
  rw [sq_sqrt hn.le]
  ring

theorem gapH : Witness.gapH N j (tolerance N L j) (norm N j) (intensity N j) ≤
    10*tolerance N L j*(exp r)^2 := by
  let a := tolerance N L j
  have hp := Z.phase.small
  have hu := Z.finish.half
  have hq : exp a^2 ≤ 1+4*a := by
    rw [sq,← exp_add]
    linarith [exp_small (x := a+a) (by unfold a;linarith) (by unfold a;linarith)]
  have hl : 1-2*a ≤ exp (-a)^2 := by
    rw [sq,← exp_add]
    linarith [add_one_le_exp (-a + -a)]
  have hh : exp a^2 ≤ 3 := hq.trans (by unfold a;linarith)
  have h1 := mul_le_mul_of_nonneg_left hh hp
  change a * exp a^2 ≤ a*3 at h1
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h2 : (minimum N j a)^2/N = (exp r)^2 * exp (-a)^2 := by
    unfold a
    rw [Z.finish.minimum_eq,← show r = L-3*time N j from Z.actual,mul_pow,mul_pow,sq_sqrt hn.le]
    field_simp
  have h3 : (maximum N j a)^2/N = (exp r)^2 * exp a^2 := by
    unfold a
    rw [Z.finish.maximum_eq,← show r = L-3*time N j from Z.actual,mul_pow,mul_pow,sq_sqrt hn.le]
    field_simp
  have h4 : ∀ x : ℝ, 3*x^2/(2*N) = 3/2*(x^2/N) := fun _ => by ring
  rw [Witness.gapH,lowH,highH,Z.mean,h4,h4]
  change max (_ - (3/2*((minimum N j a)^2/N) - a*((maximum N j a)^2/N)))
    (3/2*((maximum N j a)^2/N) + a*((maximum N j a)^2/N) - _) ≤ 10*a*(exp r)^2
  rw [h2,h3]
  have h5 := sq_nonneg (exp r)
  have h6 := mul_le_mul_of_nonneg_right h1 h5
  have h7 := mul_le_mul_of_nonneg_right hq h5
  have h8 := mul_le_mul_of_nonneg_right hl h5
  have h9 := mul_nonneg (show 0 ≤ a from hp) h5
  apply max_le <;> linarith

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem graph : gapD N j (tolerance N L j) (norm N j) + correction (limit L) (limit L) R ≤
    norm N j*Endpoint.tiny μ := by
  have h := add_le_add Z.finish.gap Z.finish.correctionBound
  rw [← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul Z.finish.accuracy).sum (exponential _) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap)
    Z.finish.box.positive.le)

theorem triple :
    Witness.gapH N j (tolerance N L j) (norm N j) (intensity N j) +
      (54*target N j (limit L) 1 7 R+12:ℕ) + 6 ≤ norm N j^2*Endpoint.tiny μ := by
  have h1 : Term (r+10*μ) (defects N j (limit L) R) := by
    have hh := Z.phase.opposite (j := j) le_rfl
    rwa [← show r = L-3*time N j from Z.actual] at hh
  have he := (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).mul Z.finish.accuracy
  have h2 := (he.mul (exponential r).sq).sum (E := 2*r-96*μ) h1 (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
  have h3 := h2.sum (E := 2*r-80*μ) (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
  apply (add_le_add (add_le_add Z.gapH le_rfl) le_rfl).trans
  apply h3.cap.trans
  rw [sub_eq_add_neg,exp_add,Endpoint.tiny,neg_mul]
  exact mul_le_mul_of_nonneg_right (lower_sq Z.low) (exp_pos _).le

omit [NeZero N] in
theorem eta : Endpoint.tiny μ ≤ 1/L := by
  have hl : L ≤ exp (80*μ) := Z.params.small.cap.trans
    (exp_le_exp.mpr (by linarith [Z.huge]))
  unfold Endpoint.tiny
  rw [neg_mul,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le Z.params.right hl

theorem boundD : 2*norm N j^2*(intensity N j+Endpoint.tiny μ) ≤ rad (norm N j) L := by
  apply (mul_le_mul_of_nonneg_left (add_le_add Z.rho.2 Z.eta)
    (by positivity : 0 ≤ 2*norm N j^2)).trans
  unfold rad
  exact le_of_eq (by ring)

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem raw : Term (r+2*σ) (norm N j) := ⟨Z.finish.box.positive.le,Z.high⟩

theorem taylor :
    (2*norm N j)*(12*((span (norm N j)+1)/norm N j)^2)
    + (rad (norm N j) L/2)*(20*((span (norm N j)+1)/norm N j)^3) ≤ alpha μ := by
  have hh : Term (2*(r+2*σ)+μ) (rad (norm N j) L/2) := by
    unfold rad
    exact (((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul Z.raw.sq).reduce (by linarith [Z.global.large] : 1 ≤ L)).reduce
      (by norm_num : (1:ℝ) ≤ 2)).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]))
  unfold alpha
  exact ((((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul Z.raw).mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul Z.step.sq)).sum
    (hh.mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 20) (by norm_num)).mul (powTerm Z.step 3))) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])
      (by push_cast;linarith only [Z.params.low,Z.params.size,Z.huge,Z.large])).cap

theorem bias : Endpoint.tiny μ*(span (norm N j)+1) + Endpoint.tiny μ*(span (norm N j)+1)^2 ≤ alpha μ := by
  unfold alpha Endpoint.tiny
  exact (((exponential _).mul Z.Zsize).sum ((exponential _).mul Z.Zsize.sq)
    (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap

theorem absorb : 2*alpha μ ≤
    (3*(1/μ)+3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L)*epsilon μ := by
  have hm := Z.params.left
  have hh : Term σ μ := ⟨hm.le,by rw [Z.params.log];linarith [Z.params.room,Z.params.size]⟩
  have ht : 2*alpha μ ≤ (1/μ)*epsilon μ := by
    rw [one_div,le_inv_mul_iff₀ hm]
    unfold alpha epsilon
    exact ((hh.mul ((Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul (exponential _))).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large])).cap
  have hr := Z.span_bound.1
  have hl := Z.params.right
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact le_add_of_le_of_nonneg (by linarith [show 0 < 1/μ by positivity]) (by unfold rad;positivity)

theorem boundE : norm N j*(1+Endpoint.tiny μ) ≤ 2*norm N j := by
  have ht : Endpoint.tiny μ ≤ 1 := Z.eta.trans (by rw [div_le_iff₀ Z.params.right];linarith [Z.global.large])
  nlinarith [Z.finish.box.positive]

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

def endScale : EndScale N j (limit L) (limit L) (index L μ)
    (tolerance N L j) R (norm N j) (intensity N j) (span (norm N j))
    (base μ) (cutoffPrice μ (index L μ)) where
  L := 2
  box := Z.finish.box
  q := index L μ
  levels := Z.params.levels Z.global.logN
  η := Endpoint.tiny μ
  E := 2*norm N j
  D := rad (norm N j) L
  γ := 1/μ
  α := alpha μ
  ε := epsilon μ
  rate := by have := Z.params.left;positivity
  noise := (exp_pos _).le
  mix := Z.rho.1
  horizon := Z.span_bound.1
  slope := Z.slope
  sparse := Z.sparse
  cap := by
    have hd := Z.finish.box.positive
    have hL := Z.params.right
    unfold rad
    positivity
  error := (exp_pos _).le
  absorb := Z.absorb
  taylor := Z.taylor
  bias := Z.bias
  graph := Z.graph
  triple := Z.triple
  boundE := Z.boundE
  boundD := Z.boundD
  steps := Z.params.positive
  mixing := Z.params.mixing

theorem radBound : Z.endScale.rad ≤ 10 := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  have hh : 8*((span (norm N j)+1)/L) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith [Z.short,Z.span_bound.2,Z.params.size,Z.huge]
  have h1 : 2*norm N j*(2/norm N j) = 4 := by field_simp; ring
  have h2 : 4*((span (norm N j)+1)/norm N j^2)*(rad (norm N j) L/2) =
      8*((span (norm N j)+1)/L) := by
    unfold rad
    field_simp; ring
  have h3 : alpha μ ≤ 1 := exp_le_one_iff.mpr (by linarith [Z.huge])
  change 2*norm N j*(2/norm N j) + 4*((span (norm N j)+1)/norm N j^2)*
    (rad (norm N j) L/2)+2*alpha μ ≤ 10
  linarith

theorem cost : exp (2+Z.endScale.rad) ≤ 10^10 := by
  have hh : exp (1/2) ≤ 2 := by
    linarith [exp_small (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  apply (exp_le_exp.mpr (show 2+Z.endScale.rad ≤ (24:ℕ)*(1/2:ℝ) by
    push_cast;linarith [Z.radBound])).trans
  rw [exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le hh _).trans (by norm_num)

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem rate : Z.endScale.rateSum ≤ 1/10^20 := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  have hm := Z.params.left
  have he : 3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L =
      12*(span (norm N j)+1)/L := by
    unfold rad
    field_simp; ring
  have h1 : 12*(span (norm N j)+1)/L ≤ 1/10^21 := by
    rw [div_le_iff₀ hL]
    linarith [Z.short,Z.span_bound.2,Z.huge,Z.params.size]
  have h2 : 1/μ ≤ 1/10^21 := one_div_le_one_div_of_le (by norm_num) (by linarith [Z.huge])
  change 3*(1/μ) + 3*((span (norm N j)+1)/norm N j^2)*rad (norm N j) L ≤ _
  linarith

theorem response :
    (3*exp (2+Z.endScale.rad)*Z.endScale.rateSum) * span (norm N j) ≤ μ := by
  have hr := mul_le_mul_of_nonneg_left Z.rate
    (show 0 ≤ 3*exp (2+Z.endScale.rad) by positivity)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Z.cost
    (by norm_num : (0:ℝ) ≤ 3)) (by norm_num : (0:ℝ) ≤ 1/10^20)
  apply (mul_le_mul (hr.trans hc)
    (show span (norm N j) ≤ 4*r by linarith [Z.span_bound.2]) Z.span_bound.1 (by positivity)).trans
  linarith [Z.scale,Z.huge]

theorem radius :
    ((N:ℝ)^(((Z.endScale.q+2:ℕ):ℝ)⁻¹)+1)*
      (Z.endScale.ε*exp ((3*exp (2+Z.endScale.rad)*Z.endScale.rateSum)*span (norm N j))) ≤ 1 := by
  have hp := Z.params.root Z.global.logN
  have h1 := hp.sum (E := 2*μ) (show Term 0 1 from ⟨zero_le_one,by simp⟩)
    (by linarith [Z.huge]) (by linarith [Z.huge])
  have h2 := ((exponential (-20*μ)).mul ((exponential _).weak Z.response))
  exact (h1.mul h2).cap.trans (exp_le_one_iff.mpr (by linarith [Z.huge]))

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
def power : ℕ := 10^25
def depth (r : ℝ) := ⌈10^30*r⌉₊
def costC (d L μ : ℝ) := 2*exp (2+(2*d*(2/d) + 4*((span d+1)/d^2)*(rad d L/2)+2*alpha μ))

namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem betaBound : norm N j * beta (norm N j) (mesh N) ≤ 3*r := by
  have hd := Z.finish.box.positive
  have hh : norm N j / mesh N ≤ 1 := by
    nlinarith [Z.mesh_small,one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2),
      show 0 ≤ norm N j / mesh N by positivity]
  rw [beta,mul_div_cancel₀ _ hd.ne']
  linarith [Z.log_d,Z.huge,Z.params.size]

theorem betaD : rad (norm N j) L * beta (norm N j) (mesh N) ≤ norm N j := by
  have hd := Z.finish.box.positive
  have hL := Z.params.right
  rw [rad,div_mul_eq_mul_div,div_le_iff₀ hL]
  have hh : 4*(norm N j * beta (norm N j) (mesh N)) ≤ L := by
    linarith [Z.betaBound,Z.short,Z.huge,Z.params.size]
  linarith [mul_le_mul_of_nonneg_left hh hd.le]

theorem width :
    8*(2*exp (2+Z.endScale.rad))^2*(Z.endScale.E+Z.endScale.D*beta (norm N j) (mesh N))
       ≤ ((power:ℝ)+1)*norm N j := by
  have hd := Z.finish.box.positive
  have hh : Z.endScale.E+Z.endScale.D*beta (norm N j) (mesh N) ≤ 3*norm N j := by
    change 2*norm N j+rad (norm N j) L*beta (norm N j) (mesh N) ≤ _
    linarith [Z.betaD]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  unfold power
  push_cast
  linarith [pow_le_pow_left₀ (show 0 ≤ 2*exp (2+Z.endScale.rad) by positivity)
      (mul_le_mul_of_nonneg_left Z.cost (by norm_num : (0:ℝ) ≤ 2)) 2]

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem oneD : Term (2*r) (1+norm N j) := by
  have hd := Z.finish.box.positive
  exact ⟨by positivity,(log_le_iff_le_exp (by positivity)).mp Z.log_d⟩

theorem trunc : (1/2:ℝ)^depth r * (1+norm N j)^(power+2) ≤ 1/(16*norm N j) := by
  have hd := Z.finish.box.positive
  have hh : Term (-(1/2)) (1/2) := ⟨by norm_num,by linarith [add_one_le_exp (-(1/2))]⟩
  have ht : Term σ 16 := ⟨by norm_num,by linarith [add_one_le_exp σ,Z.large]⟩
  rw [le_div_iff₀ (by positivity)]
  refine (((powTerm hh (depth r)).mul (powTerm Z.oneD (power+2))).mul
    (ht.mul Z.raw)).cap.trans (exp_le_one_iff.mpr ?_)
  have hv : 10^30*r ≤ depth r := Nat.le_ceil _
  unfold power
  push_cast
  linarith [Z.params.size,Z.huge,Z.params.low]

theorem size : maximum N j (tolerance N L j) ≤ 2*N*exp (-3*time N j) := by
  apply Z.finish.qmax.trans
  rw [Window.width,← mul_assoc, mul_assoc (2:ℝ),mul_self_sqrt (by positivity)]

def final : FinalScale N j (index L μ) (mesh N) (depth r) (model N L R j)
    (exp (-3*time N j)) (norm N j) (base μ) (cutoffPrice μ (index L μ))
    (costC (norm N j) L μ) (exp (-20*μ)) (exp (-20*μ+μ/100000)) where
  ρ := intensity N j
  Z := span (norm N j)
  F := Z.endScale
  A := Z.finish.trace Z.params.order
  nonneg := Z.phase.small
  size := Z.size
  horizon := Z.horizon
  trace := Z.finish.trace_price (by linarith [Z.huge]) Z.params.order (exponential _)
  small := Z.mesh_small
  grid := Z.grid
  radius := Z.radius
  cost := rfl
  power := power
  width := Z.width
  trunc := Z.trunc

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem lengths : ((2*level (depth r):ℕ):ℝ) ≤ 10^33*r := by
  have hr : 0 ≤ r := by linarith [Z.huge,Z.params.size]
  have hl : (depth r:ℝ) < 10^30*r+1 := Nat.ceil_lt_add_one (by positivity)
  unfold level lengthCap
  push_cast
  linarith [Z.huge,Z.params.size]

omit [NeZero N] in
theorem levels : Term (2*σ) ((2*level (depth r):ℕ):ℝ) := by
  have hl : 10^33 ≤ exp σ := by linarith [Z.large,add_one_le_exp σ]
  refine ⟨by positivity,Z.lengths.trans ?_⟩
  rw [two_mul,exp_add,Z.params.log] 
  rw [Z.params.log] at hl
  exact mul_le_mul hl Z.params.room (by linarith [Z.huge,Z.params.size]) Z.params.right.le

omit [NeZero N] in
theorem exponent : r = L-3*time N j := Z.actual

theorem count : Term (L+σ) (j:ℝ) := by
  have hh := Z.global.endTime (Z.actual ▸ Z.distance)
  rw [Z.global.sqr,div_le_iff₀ (exp_pos _),margin,← Z.actual,← Z.scale] at hh
  refine ⟨by positivity,hh.trans ?_⟩
  rw [exp_add,Z.params.log,mul_comm (exp L)]
  exact mul_le_mul_of_nonneg_right (by linarith [Z.params.size,Z.params.room,Z.huge]) (exp_pos _).le

theorem inflated {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    -log N+tolerance N L j+3*k*((j:ℝ)/N) ≤ -2*L+1 := by
  have he := (Z.phase.ν Z.finish.accuracy hk).cap.trans
    (exp_le_one_iff.mpr (by linarith [Z.huge]))
  rw [Z.global.logN]
  linarith

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem cylinder :
    Cylinder N j (depth r) (model N L R j) (norm N j) (exp (2*σ)) := by
  have hh := Z.inflated (Z.levels.weak (by linarith [Z.params.low,Z.large]))
  change inflation N j (depth r) (model N L R j) ≤ -2*L+1 at hh
  have hs : 1 ≤ exp (2*σ) := one_le_exp_iff.mpr (by linarith [Z.large])
  refine ⟨?_,hs,?_,?_,?_⟩
  · unfold affordable model
    dsimp
    have hf := Z.inflated (k := 8) (by push_cast; exact (Rates.small Z.phase.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).weak (by linarith [Z.huge]))
    exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_one_iff.mpr (by push_cast at *;linarith [Z.exponent,Z.params.low,Z.params.size,Z.huge]))
  · exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_one_iff.mpr (by linarith [Z.exponent,Z.params.low,Z.params.size,Z.huge,Z.short]))
  · rw [Z.global.sqr,← exp_sub]
    exact (Z.count.mul (exponential _)).cap.trans
      (exp_le_exp.mpr (by linarith [Z.large]))
  · have hs' : 0 < √(N:ℝ) := by rw [Z.global.sqr];exact exp_pos _
    have hp := Z.finish.box.positive
    rw [div_le_div_iff₀ hp hs']
    apply le_trans _ (le_mul_of_one_le_left hp.le hs)
    unfold norm d
    rw [mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right (by linarith [Z.atLeast]) (exp_pos _).le

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem cn {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 10^40) : Term σ x :=
  ⟨hx,by linarith [Z.large,add_one_le_exp σ]⟩

theorem err {k : ℕ} (hk : Term (10*μ) (k:ℝ)) :
    j*orbitError N j k (limit L) (tolerance N L j) (overlap (limit L) R) ≤ 1 :=
  (Z.phase.cumulative Z.finish.accuracy hk le_rfl).cap.trans (exp_le_one_iff.mpr (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))

theorem anomaly : Term (7*L/10) (anomalyPrice N j (model N L R j)) := by
  have he := Z.err (k := 8) (by push_cast;exact (Z.cn (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))
  let x := j*orbitError N j 8 (limit L) (tolerance N L j) (overlap (limit L) R)
  have hn : Term (2*L) (N:ℝ) := natural Z.global.num.le
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-4*time N j)).weak
    (show x-4*time N j ≤ 1-4*time N j from sub_le_sub he le_rfl))
  have hb := (Z.cn (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-5*time N j)).weak
    (sub_le_sub he le_rfl)))
  have hc := hn.mul ((Z.cn (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 256) (by norm_num)).mul ((exponential (x-10*time N j)).weak
    (sub_le_sub he le_rfl))))
  have hh := (ha.sum hb (E := -133*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])).sum hc
    (E := -132*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact (Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).sum (hn.mul hh) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

omit [NeZero N] in
theorem volume : ((2*level (depth r):ℕ):ℝ)*σ ≤ L/10^30 := by
  have hh := mul_le_mul_of_nonneg_right Z.lengths (by linarith [Z.large] : 0 ≤ σ)
  linarith [Z.tiny,Z.params.right]

omit [NeZero N] in
theorem moderate {i : ℕ} (hi : i ≤ 2*level (depth r)) : Term (2*σ) (i:ℝ) :=
  natural (le_trans (by exact_mod_cast hi) Z.levels.cap)

omit [NeZero N] in
theorem many {i : ℕ} (hi : i ≤ 2*level (depth r)) : (i:ℝ)*σ ≤ L/10^30 :=
  (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ ((2*level (depth r):ℕ):ℝ) by exact_mod_cast hi)
    (by linarith [Z.large])).trans Z.volume

theorem batchPremium : Term (6*σ)
    (Generate.premium (norm N j) (costC (norm N j) L μ) (mesh N)) := by
  have hd := Z.finish.box.positive
  have hC : Term σ (costC (norm N j) L μ) := by
    change Term σ (2*exp (2+Z.endScale.rad))
    exact ⟨by positivity,by linarith [Z.cost,Z.large,add_one_le_exp σ]⟩
  have hb : Term (2*σ) (1+beta (norm N j) (mesh N)*norm N j) := by
    rw [mul_comm (beta _ _)]
    refine ⟨add_nonneg zero_le_one (mul_nonneg hd.le (beta_nonneg hd _)),?_⟩
    have hh : 4*L ≤ exp (2*σ) := by
      rw [two_mul,exp_add,Z.params.log]
      exact mul_le_mul_of_nonneg_right (by linarith [Z.params.room,Z.huge,Z.params.size]) Z.params.right.le
    linarith [Z.betaBound,Z.params.room,Z.params.size,Z.huge]
  exact (((Z.cn (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul hC.sq).mul hb).weak (by linarith only [Z.large])

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem batch :
    Term (L/100) (Generate.batchRate (level (depth r)) (lengthCap (depth r)) (mesh N)
      (norm N j) (costC (norm N j) L μ) (exp (2*σ)) (errorCost N j (depth r) (model N L R j))) := by
  have h1 : level (depth r) ≤ 2*level (depth r) := by omega
  have h2 : lengthCap (depth r)+1 ≤ 2*level (depth r) := by unfold level;omega
  have hh := Z.moderate h1
  have he : Term 1 (exp (errorCost N j (depth r) (model N L R j))) :=
    (exponential _).weak (Z.err (Z.levels.weak (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])))
  have ht := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum (Z.batchPremium.mul (powTerm hh 3)) (E := 13*σ) (by linarith only [Z.large])
    (by push_cast; linarith [Z.large]))
  have hu := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum ((Z.cn (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hh.sq) (E := 6*σ) (by linarith only [Z.large]) (by linarith only [Z.large])).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul (exponential (2*σ)))
  have hv := hh.sum (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (E := 3*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact ((powTerm ht (lengthCap (depth r)+1)).mul (hv.mul ((powTerm hu (level (depth r))).mul he))).weak
    (by linarith [Z.many h1,Z.many h2,Z.large,Z.params.low,Z.params.size,Z.short])

omit [NeZero N] in
theorem arm : Term σ ((power:ℝ)+1) := Z.cn (by positivity) (by unfold power;norm_num)



end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem paid : Term (3*L/4) (allowance N j (mesh N) (depth r) (model N L R j)
      (norm N j) (costC (norm N j) L μ) (power+1) (exp (2*σ))) := by
  have hi : lengthCap (depth r) ≤ 2*level (depth r) := by unfold level;omega
  have hh := Z.moderate hi
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul Z.arm
  have hz := (ha.mul Z.anomaly).sum (hh.mul Z.batch) (E := 71*L/100) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  have hc := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum ha (E := 3*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact ((hh.mul (powTerm hc (lengthCap (depth r)))).mul hz).weak
    (by linarith [Z.many hi,Z.params.low,Z.params.size,Z.huge,Z.short])

theorem factor : Term (L/100) (Walk.rate (norm N j) (power+1) (depth r)) := by
  have hi : depth r+1+1 ≤ 2*level (depth r) := by unfold level lengthCap;omega
  have hc := (Z.moderate (i := depth r+1) (by omega)).mul (Z.moderate hi)
  have hb : Term (15*r) (premium (norm N j)) :=
    ((powTerm Z.oneD 3).mul (powTerm Z.raw 4)).weak
      (by push_cast;linarith [Z.params.low,Z.params.size,Z.huge])
  have hp := ((Z.cn (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul hb.sq).mul hc
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  have hm := hp.sum (hb.mul (Z.arm.sum (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)) (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large]))) (E := 32*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  have hn := ((ha.mul hm).sum hp (E := 34*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])).sum Z.raw.sq
    (E := 35*r) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact (ha.mul (powTerm Z.raw 6)).sum hn
    (by push_cast; linarith [Z.short,Z.params.low,Z.params.size,Z.huge]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Walk
namespace Last
variable (Z : Last N j L R σ r μ)
include Z

theorem mult_bound :
    Term (-(9*L/10)) (Transport.multiplier (norm N j) (power+1) (minimum N j (tolerance N L j)) (depth r)) := by
  have hm : exp L ≤ minimum N j (tolerance N L j) := by
    rw [minimum,Z.global.logN,exp_le_exp]
    linarith [Z.phase.loose,Z.exponent,Z.params.size,Z.huge]
  have hi : depth r ≤ 2*level (depth r) := by unfold level lengthCap;omega
  have ha := (Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])
  exact (((powTerm Z.oneD 3).mul (powTerm ha (depth r))).div hm).weak
    (by push_cast;linarith [Z.many hi,Z.short,Z.params.size,Z.huge])

theorem total :
    scalar N j (mesh N) (depth r) (model N L R j) (norm N j)
      (costC (norm N j) L μ) (power+1) (exp (2*σ)) ≤ 1/(16*norm N j) := by
  have hd := Z.finish.box.positive
  rw [le_div_iff₀ (by positivity)]
  have ha := ((Z.cn (by norm_num : (0:ℝ) ≤ 1) (by norm_num)).sum Z.arm (E := 2*σ) (by linarith only [Z.large]) (by linarith only [Z.large])).mul Z.anomaly
  have hb := ha.sum (Z.factor.mul Z.paid) (E := 8*L/10) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]) (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent])
  exact ((Z.mult_bound.mul hb).mul ((Z.cn (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul Z.raw)).cap.trans
    (exp_le_one_iff.mpr (by linarith only [Z.params.low,Z.params.size,Z.params.room,Z.huge,Z.large,Z.short,Z.exponent]))

end Last
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

def size (i : ℕ) := 2*(i+1)
instance (i : ℕ) : NeZero (size i) := ⟨by unfold size;omega⟩
def lambda (i : ℕ) := log (2*parameter i)/2
def tau (i : ℕ) := log (lambda i)
def gap (i : ℕ) := lambda i / tau i ^2
def last (i : ℕ) := Response.SumFree.cutoff gap i
def rem (i : ℕ) := distance (size i) (lambda i) (last i)
def amount (i : ℕ) := rem i/5000

theorem size_eq (i : ℕ) : (size i : ℝ) = 2*parameter i := by
  unfold size parameter
  push_cast
  ring

theorem top : Tendsto (fun i => 2*parameter i) atTop atTop :=
  parameter_top.const_mul_atTop (by norm_num : (0:ℝ) < 2)

theorem lambda_top : Tendsto lambda atTop atTop :=
  (tendsto_log_atTop.comp top).atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem tau_top : Tendsto tau atTop atTop := tendsto_log_atTop.comp lambda_top

theorem negligible : Tendsto (fun i => gap i/log (parameter i)) atTop (nhds 0) := by
  have hh := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_log_atTop.comp parameter_top)
  have ht := ((hh.add_const 1).div_const 2).div_atTop (tau_top.atTop_mul_atTop₀ tau_top)
  apply ht.congr'
  filter_upwards [parameter_top.eventually (eventually_gt_atTop 1)] with i h
  change (log 2/log (parameter i)+1)/2/(tau i * tau i) = gap i/log (parameter i)
  have hp := log_pos h
  rw [← sq,gap,lambda,log_mul (by norm_num) (by linarith : parameter i ≠ 0),div_right_comm _ (tau i^2)]
  congr 1
  field_simp
end Sequence
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

theorem existScale : ∀ᶠ i in atTop, Horizon (size i) (lambda i) (gap i) (tau i) ∧
    10^80 ≤ tau i := by
  filter_upwards [tau_top.eventually (eventually_ge_atTop (10^80)),
    lambda_top.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_exp_div_pow_atTop 7).comp tau_top).eventually (eventually_ge_atTop (10^30))]
    with i hσ hl hx
  have he : exp (tau i) = lambda i := exp_log hl
  have hs : 1 ≤ tau i := by linarith
  have hp : 0 < tau i := by linarith
  change 10^30 ≤ exp (tau i)/tau i^7 at hx
  rw [he,le_div_iff₀ (by positivity)] at hx
  have hr : 10^30*tau i ≤ gap i := by
    rw [gap,le_div_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ hs (by decide : (3:ℕ) ≤ 7)]
  refine ⟨⟨?_,⟨by linarith,by linarith,?_,he,by linarith,by linarith,?_⟩⟩,hσ⟩
  · rw [size_eq,lambda]
    ring
  · exact div_le_self hl.le (one_le_pow₀ hs)
  · unfold gap


    field_simp
    linarith only [hx,hl]

end Sequence
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
namespace Spectral
variable {u w m k : ℕ} {α ρ ε g b D : ℝ}
namespace Endpoint
variable {σ : ℝ} {j : ℕ} {M : ℕ}
open Filter
namespace Sequence
variable {i : ℕ}

theorem rounded (H : Horizon (size i) (lambda i) (gap i) (tau i)) :
    gap i ≤ rem i ∧ rem i ≤ gap i+5 := by
  have hp : 0 < parameter i := by unfold parameter;positivity
  have hn : 0 < (size i:ℝ) := by rw [size_eq];positivity
  have hl : 0 ≤ lambda i-gap i := sub_nonneg.mpr H.scale.room
  have hz : (cutoffReal gap i)^2 = (2*(size i:ℝ)/3)*(lambda i-gap i) := by
    have hq : 0 ≤ 4*parameter i/3*(lambda i-gap i) := by positivity
    unfold lambda at hq
    rw [cutoffReal,sq_sqrt hq,size_eq,lambda]
    ring
  have hr : 0 ≤ cutoffReal gap i := sqrt_nonneg _
  have ha : (last i:ℝ) ≤ cutoffReal gap i := Nat.floor_le hr
  have hs : (last i:ℝ)^2 ≤ (2*(size i:ℝ)/3)*(lambda i-gap i) :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans hz.le
  have hb : gap i ≤ rem i := by
    unfold rem distance time
    field_simp
    linarith
  have ht : cutoffReal gap i < (last i:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := pow_le_pow_left₀ hr ht.le 2
  rw [hz] at hh
  have hw : (last i:ℝ) ≤ size i := by exact_mod_cast H.horizon hb
  have hu : 1 ≤ (size i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos (size i))
  refine ⟨hb,?_⟩
  unfold rem distance time
  field_simp
  linarith


theorem terminal : ∀ᶠ i in atTop,
    Last (size i) (last i) (lambda i) (gap i) (tau i) (rem i) (amount i) ∧
    log (1+norm (size i) (last i)) ≤ 2*gap i := by
  filter_upwards [existScale] with i h
  obtain ⟨H,hs⟩ := h
  obtain ⟨hr,hu⟩ := rounded H
  have hp : 0 < tau i := by linarith
  have hg : 1000000*tau i ≤ gap i/5000 := H.scale.low
  have hv : rem i ≤ 2*gap i := by linarith
  have hh : 10^70*tau i*rem i ≤ lambda i := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans
    rw [gap]
    have hl := H.scale.right
    field_simp
    linarith only [hs]
  let Z : Last (size i) (last i) (lambda i) (gap i) (tau i) (rem i) (amount i) :=
    ⟨H,rfl,rfl,hr,hh,hs⟩
  refine ⟨Z,?_⟩
  have hd := Z.finish.box.positive
  apply (log_le_iff_le_exp (by positivity)).mpr
  have ht : Term 0 1 := ⟨zero_le_one,by simp⟩
  exact (ht.sum Z.raw (E := 2*gap i) (by linarith) (by linarith)).cap

theorem growing : Tendsto amount atTop atTop := by
  apply tendsto_atTop_mono' _ _ tau_top
  filter_upwards [terminal] with i h
  linarith [h.1.params.low,h.1.large]


def price (i : ℕ) := exp (-20*amount i)
def error (i : ℕ) := exp (-20*amount i+amount i/100000)
def probability (i : ℕ) := exp (-3*time (size i) (last i))
def degree (i : ℕ) := norm (size i) (last i)
def U (i : ℕ) := model (size i) (lambda i) (gap i) (last i)
def order (i : ℕ) := index (lambda i) (amount i)

theorem price_zero : Tendsto price atTop (nhds 0) :=
  tendsto_exp_atBot.comp (growing.const_mul_atTop_of_neg (by norm_num : (-20:ℝ) < 0))

theorem error_zero : Tendsto error atTop (nhds 0) := by
  have ht := tendsto_exp_atBot.comp
    (growing.const_mul_atTop_of_neg (by norm_num : (-20+1/100000:ℝ) < 0))
  apply ht.congr
  intro i
  change exp ((-20+1/100000)*amount i) = _
  unfold error
  congr 1
  ring

end Sequence
end Endpoint
end Spectral
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Filter Real Auxiliary.Witness.Day.Rates.Spectral.Endpoint
open Auxiliary.Witness.Day.Rates.Spectral (base cutoffPrice)
open Auxiliary.Witness.Day.Rates.Spectral.Endpoint.Sequence

/-- Bennett's Conjecture 4 for the uniform sum-free process in ℤ/(2n). -/
theorem bennett : Bennett := by
  refine bennett_of_schedules gap probability degree U (fun i => depth (rem i)) (fun i => mesh (size i))
    (fun i => costC (degree i) (lambda i) (amount i)) (fun i => base (amount i))
    (fun i => cutoffPrice (amount i) (order i)) order error error_zero price price_zero
    ?_ negligible ?_ ?_ ?_ ?_
  · filter_upwards [terminal] with i h
    linarith [h.1.global.scale.large]
  · filter_upwards [terminal] with i h
    exact ⟨exp_pos _,rfl,h.2⟩
  · filter_upwards with i
    unfold Residues
    rw [ZMod.card]
    unfold mesh size
    push_cast
    exact le_rfl
  · filter_upwards [terminal] with i h
    exact h.1.global.trajectory h.1.distance
  · filter_upwards [terminal] with i h
    exact ⟨h.1.final,exp (2*tau i),h.1.cylinder,h.1.total⟩

end Response.SumFree
