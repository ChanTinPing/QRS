module

public import Response.SumFree.Core.Mixing
import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

def steps (x y : ZMod N) : Finset (ZMod N) := {x+y,x-y,y-x}

def walk (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) :
    ℕ → Finset (ZMod N) → Finset (ZMod N) → ZMod N → ZMod N → ℝ
  | 0, X, Y, x, y => if x = y then f X Y else 0
  | m+1, X, Y, x, y => ∑ z ∈ univ.erase x, ∑ w ∈ steps x z,
      walk f m (insert w X) (insert x Y) z y

def cycles (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) (m : ℕ) :=
  ∑ x : ZMod N, walk f m ∅ ∅ x x

theorem walk_nonneg (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) (hf : ∀ X Y, 0 ≤ f X Y)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) : 0 ≤ walk f m X Y x y := by
  induction m generalizing x X Y with
  | zero => rw [walk];split;exact hf _ _;exact le_rfl
  | succ m ih =>
    rw [walk]
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ih _ _ _))

def active (s X Y : Finset (ZMod N)) := indicator (fun t => X ⊆ t ∧ Y ⊆ ordinarySet t) s

theorem active_nonneg (s X Y : Finset (ZMod N)) : 0 ≤ active s X Y := by
  unfold active indicator
  split <;> norm_num

theorem entry_walk (hd : 0 < d) (m : ℕ) (X Y : Finset (ZMod N))
    (hX : X ⊆ s) (hY : Y ⊆ ordinarySet s) (x y : ordinarySet s) :
    d^m * ((Mixing.restrictMatrix (ordinarySet s) (edgeWeight s d))^m) x y ≤
      walk (active s) m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    simp only [pow_zero,one_mul,Matrix.one_apply,walk,active,indicator,hX,hY,and_self,
      Subtype.val_inj]
    simp
  | succ m ih =>
    rw [pow_succ' (Mixing.restrictMatrix _ _),Matrix.mul_apply,mul_sum,walk]
    let F := fun z : ZMod N => ∑ w ∈ steps x z, walk (active s) m (insert w X) (insert (x:ZMod N) Y) z y
    have hf : ∀ z, 0 ≤ F z := fun _ =>
      sum_nonneg (fun _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _)
    let H := fun z : ZMod N => if z = x then 0 else F z
    apply le_trans (b := ∑ z : ordinarySet s, H z)
    · apply sum_le_sum
      intro z _
      change d^(m+1) * (edgeWeight s d x z * _) ≤ H z
      by_cases hz : (z:ZMod N) ∈ trimmed s x
      · obtain ⟨hne,hz⟩ := mem_erase.mp hz
        obtain ⟨w,hw,hw'⟩ : ∃ w ∈ steps (x:ZMod N) z, w ∈ s := by
          obtain h|h|h := (mem_arith.mp (mem_inter.mp hz).1).2
          · exact ⟨_,by simp [steps],h⟩
          · exact ⟨_,by simp [steps],h⟩
          · exact ⟨_,by simp [steps],h⟩
        have he := ih (insert w X) (insert (x:ZMod N) Y) (insert_subset hw' hX)
          (insert_subset x.property hY) z
        have hmem : (z:ZMod N) ∈ trimmed s x := mem_erase.mpr ⟨hne,hz⟩
        simp only [H,hne,ite_false,edgeWeight,hmem,ite_true]
        rw [pow_succ,← mul_assoc,mul_assoc (d^m),mul_one_div_cancel hd.ne',mul_one]
        exact he.trans (single_le_sum (f := fun w =>
          walk (active s) m (insert w X) (insert (x:ZMod N) Y) z y)
          (fun _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _) hw)
      simp only [edgeWeight,hz,ite_false,zero_mul,mul_zero,H]
      split
      · exact le_rfl
      exact hf _
    rw [sum_coe_sort]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := H)
      (fun z _ _ => by unfold H;split;exact le_rfl;exact hf z)).trans
    rw [← add_sum_erase univ H (mem_univ (x:ZMod N))]
    have hh : H x = 0 := by simp [H]
    rw [hh,zero_add]
    apply sum_le_sum
    intro z hz
    simp [H,(mem_erase.mp hz).1,F]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Matrix
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d : ℝ}

theorem trace_walk (hd : 0 < d) (m : ℕ) (s : Finset (ZMod N)) :
    d^m * graphTrace s d m ≤ cycles (active s) m := by
  unfold graphTrace Matrix.trace
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun x _ => entry_walk hd m ∅ ∅ (empty_subset s)
    (empty_subset _) x x)).trans
  rw [sum_coe_sort (ordinarySet s) (fun i => walk (active s) m ∅ ∅ i i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => walk_nonneg _ (active_nonneg s) _ _ _ _ _)

theorem walk_mono {f g : Finset (ZMod N) → Finset (ZMod N) → ℝ}
    {h : ℕ} (hf : ∀ X Y, X.card+Y.card ≤ h → f X Y ≤ g X Y)
    (m : ℕ) (X Y : Finset (ZMod N)) (hn : X.card+Y.card+2*m ≤ h)
    (x y : ZMod N) : walk f m X Y x y ≤ walk g m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    rw [walk,walk]
    split
    · exact hf _ _ (by omega)
    exact le_rfl
  | succ m ih =>
    rw [walk,walk]
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro w _
    apply ih
    have h₁ := card_insert_le w X
    have h₂ := card_insert_le x Y
    omega

theorem restrict_walk (guard : ℕ → Finset (ZMod N) → Prop) (j : ℕ) (m : ℕ)
    (X Y : Finset (ZMod N)) (x y : ZMod N) :
    restricted guard (fun t => walk (active t) m X Y x y) j 0 ∅ =
      walk (fun V W => restricted guard (fun t => active t V W) j 0 ∅) m X Y x y := by
  induction m generalizing X Y x with
  | zero =>
    simp only [walk]
    split
    · exact rfl
    have h := restricted_scale guard (fun _ => 1) 0 j 0 ∅
    simpa using h
  | succ m ih =>
    simp only [walk,restricted_sum,ih]

theorem trace_walk_restricted (guard : ℕ → Finset (ZMod N) → Prop) (j : ℕ)
    (hd : 0 < d) (m : ℕ) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      cycles (fun X Y => restricted guard (fun t => active t X Y) j 0 ∅) m := by
  rw [← restricted_scale]
  apply (restricted_mono guard (fun t => trace_walk hd m t) j 0 ∅).trans
  simp only [cycles,restricted_sum,restrict_walk,le_refl]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def possible (X Y : Finset (ZMod N)) : Prop :=
  ∀ y ∈ Y, y ≠ -y ∧ y ∉ X ∧ -y ∉ X ∧ 0 ∉ X

theorem activation_possible {s X Y : Finset (ZMod N)}
    (hX : X ⊆ s) (hY : Y ⊆ ordinarySet s) : possible X Y := by
  intro y hy
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp (hY hy)
  obtain ⟨hm,hl⟩ := mem_available.mp ha
  refine ⟨hn,fun h => hm (hX h),fun h => ho (hX h),?_⟩
  intro h
  have hz : (0:ZMod N) ∈ insert y s := mem_insert_of_mem (hX h)
  exact hl 0 hz 0 hz (by simpa using hz)

open scoped Classical in
def cycleWeight (j : ℕ) (t ν ε : ℝ) (X Y : Finset (ZMod N)) :=
  if possible X Y then table X Y j t ν ε *
      (1+(j:ℝ)*exp (ν+2*t))^(missing (X ∪ Y)).card else 0

theorem OrbitGuard.active_bound {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (X Y : Finset (ZMod N))
    (hxy : 2*(X ∪ Y).card ≤ h) :
    restricted guard (fun t => active t X Y) j 0 ∅ ≤
      cycleWeight j (τ j) (-Nlog + δ + 3*h*jump) (∑ i ∈ range j, err i) X Y := by
  unfold cycleWeight
  split
  · apply le_trans _ (hG.probability X Y hxy)
    apply restricted_mono
    intro t
    by_cases ha : X ⊆ t ∧ Y ⊆ ordinarySet t
    · have hy : Y ⊆ available t := ha.2.trans (filter_subset _ _)
      simp [active,indicator,ha,hy]
    simp only [active,indicator,ha,ite_false]
    split <;> norm_num
  next hn =>
    have he : (fun t => active t X Y) = fun _ => 0 := by
      funext t
      have h : ¬(X ⊆ t ∧ Y ⊆ ordinarySet t) :=
        fun hh => hn (activation_possible hh.1 hh.2)
      simp [active,indicator,h]
    rw [he]
    have hz := restricted_scale guard (fun _ => 1) 0 j 0 ∅
    exact (show restricted guard (fun _ => 0) j 0 ∅ = 0 by simpa using hz).le

theorem OrbitGuard.trace_bound {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog δ jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog δ jump h j) (hd : 0 < d)
    (m : ℕ) (hm : 4*m ≤ h) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      cycles (N := N) (cycleWeight j (τ j) (-Nlog + δ + 3*h*jump)
        (∑ i ∈ range j, err i)) m := by
  apply (trace_walk_restricted guard j hd m).trans
  unfold cycles
  apply sum_le_sum
  intro x _
  apply walk_mono (h := 2*m) _ _ _ _ (by simp)
  intro X Y hxy
  apply hG.active_bound
  have hcard := card_union_le X Y
  omega

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {c : ℝ}

omit [NeZero N] in
theorem steps_card (x y : ZMod N) : (steps x y).card ≤ 3 := by
  unfold steps
  have h₁ := card_insert_le (x+y) ({x-y,y-x} : Finset (ZMod N))
  have h₂ := card_insert_le (x-y) ({y-x} : Finset (ZMod N))
  rw [card_singleton] at h₂
  omega

omit [NeZero N] in
theorem steps_sum_le (x y : ZMod N) (hc : 0 ≤ c) (f : ZMod N → ℝ)
    (hf : ∀ w, f w ≤ c) : ∑ w ∈ steps x y, f w ≤ 3*c := by
  apply (sum_le_sum (fun w _ => hf w)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast steps_card x y) hc

theorem walk_uniform (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (hc : 0 ≤ c) (hf : ∀ X Y, f X Y ≤ c)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) :
    walk f (m+1) X Y x y ≤ (3*(N:ℝ))^m * (3*c) := by
  induction m generalizing x X Y with
  | zero =>
    rw [walk,pow_zero,one_mul]
    let g := fun z : ZMod N => if z = y then 3*c else 0
    apply le_trans (b := ∑ z ∈ univ.erase x, g z)
    · apply sum_le_sum
      intro z _
      unfold g
      split
      next he =>
        simp only [walk,he,ite_true]
        exact steps_sum_le x y hc (fun w => f (insert w X) (insert x Y)) (fun _ => hf _ _)
      next he => simp [walk,he]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => by unfold g;split <;> positivity)).trans
    simp [g]
  | succ m ih =>
    rw [walk]
    have h := sum_le_sum (s := univ.erase x)
      (fun z _ => steps_sum_le x z (by positivity : 0 ≤ (3*(N:ℝ))^m * (3*c))
        (fun w => walk f (m+1) (insert w X) (insert x Y) z y) (fun _ => ih _ _ _))
    apply h.trans
    rw [sum_const,nsmul_eq_mul,pow_succ]
    have hn : ((univ.erase x).card:ℝ) ≤ N := by
      exact_mod_cast (show (univ.erase x).card ≤ N by
        simp)
    apply (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    exact le_of_eq (by ring)

theorem cycles_uniform (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (hc : 0 ≤ c) (hf : ∀ X Y, f X Y ≤ c)
    {m : ℕ} (hm : 0 < m) : cycles f m ≤ (3*(N:ℝ))^m * c := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold cycles
  apply (sum_le_sum (fun x _ => walk_uniform f hc hf m ∅ ∅ x x)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,pow_succ]
  exact le_of_eq (by ring)

theorem walk_add (f g : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (m : ℕ) (X Y : Finset (ZMod N)) (x y : ZMod N) :
    walk (fun V W => f V W + g V W) m X Y x y =
      walk f m X Y x y + walk g m X Y x y := by
  induction m generalizing x X Y with
  | zero => simp only [walk];split <;> simp
  | succ m ih => simp only [walk,ih,sum_add_distrib]

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def principal (m : ℕ) (X Y : Finset (ZMod N)) : Prop :=
  X.card = m ∧ Y.card = m ∧ (X ∪ Y).card = 2*m ∧ ∀ y ∈ X ∪ Y, -y ∉ X ∪ Y

def principalCost (m j : ℕ) (t ν ε : ℝ) :=
  (j:ℝ)^m * exp (ε + m*ν - 3*m*t) * (1+(j:ℝ)*exp (ν+2*t))^(2*m)

omit [NeZero N] in
theorem principal_bound (m j : ℕ) (t ν ε : ℝ)
    (X Y : Finset (ZMod N)) (hp : principal m X Y) :
    cycleWeight j t ν ε X Y ≤ principalCost m j t ν ε := by
  unfold cycleWeight principalCost
  split
  · obtain ⟨hx,_,hc,ho⟩ := hp
    have hw : orbitCoeff X Y ∅ = (2*(m:ℝ))*3 := by
      simp only [orbitCoeff,pending,sdiff_empty]
      have he : ∀ y ∈ X ∪ Y, orbitWeight (X ∪ Y) ∅ y = 3 :=
        fun y hy => by simp [orbitWeight,ho y hy]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc]
      push_cast
      rfl
    have hh : (missing (X ∪ Y)).card ≤ 2*m := by
      apply (card_le_card (sdiff_subset : missing (X ∪ Y) ⊆ (X ∪ Y).image Neg.neg)).trans
      exact card_image_le.trans hc.le
    unfold table
    rw [hx,hw,show ε + (m:ℝ)*ν + (3*m-2*m*3)*t = ε + m*ν - 3*m*t by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (by positivity)) hh) (by positivity)
  positivity

def remainder (N m j : ℕ) [NeZero N] (t ν ε : ℝ) :=
  cycles (N := N)
    (fun X Y => if principal m X Y then 0 else cycleWeight j t ν ε X Y) m

theorem cycles_split (N m j : ℕ) [NeZero N] (t ν ε : ℝ) (hm : 0 < m) :
    cycles (N := N) (cycleWeight j t ν ε) m ≤
      (3*(N:ℝ))^m * principalCost m j t ν ε + remainder N m j t ν ε := by
  let f := fun X Y : Finset (ZMod N) => if principal m X Y then cycleWeight j t ν ε X Y else 0
  let g := fun X Y : Finset (ZMod N) => if principal m X Y then 0 else cycleWeight j t ν ε X Y
  have he : (cycleWeight j t ν ε : Finset (ZMod N) → _ → _) = fun X Y => f X Y + g X Y := by
    funext X Y
    unfold f g
    split <;> simp
  have hb : 0 ≤ principalCost m j t ν ε := by unfold principalCost;positivity
  have hf : ∀ X Y, f X Y ≤ principalCost m j t ν ε := by
    intro X Y
    unfold f
    split
    · exact principal_bound _ _ _ _ _ _ _ (by assumption)
    exact hb
  rw [he]
  simp only [cycles,walk_add,sum_add_distrib]
  exact add_le_add (cycles_uniform f hb hf hm) le_rfl

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Real Classical Filter
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {d : ℝ}

def charge (N m j : ℕ) [NeZero N] (t ν ε : ℝ) :=
  (3*(N:ℝ))^m * principalCost m j t ν ε + remainder N m j t ν ε

theorem OrbitGuard.trace_interval {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog η jump : ℝ} {h j : ℕ}
    (hG : OrbitGuard guard τ err Nlog η jump h j) (hd : 0 < d)
    (k : ℕ) (hk : 0 < k) (hm : 4*(2*k) ≤ h) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hr : ∀ s, guard j s → (ordinarySet s).Nonempty ∧
      ∀ i ∈ ordinarySet s, b ≤ graphDegree s i/d) :
    let p := restricted guard (fun _ => 1) j 0 ∅
    let t := (restricted guard (fun s => graphTrace s d (2*k)) j 0 ∅ - b^(2*k)*p) / δ^(2*k)
    let U := charge N (2*k) j (τ j) (-Nlog + η + 3*h*jump) (∑ i ∈ range j, err i)
    0 ≤ t ∧ t ≤ (U/d^(2*k) - b^(2*k)*p) / δ^(2*k) := by
  intro p t U
  constructor
  · apply div_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    unfold p
    rw [← restricted_scale]
    apply restricted_last
    intro s hs
    rw [zero_add] at hs
    obtain ⟨hn,hw⟩ := hr s hs
    rw [mul_one]
    exact graphTrace_base hn hd hb hw k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub _ le_rfl
  rw [le_div_iff₀ (by positivity : 0 < d^(2*k)),mul_comm]
  exact (hG.trace_bound hd (2*k) hm).trans (cycles_split N _ _ _ _ _ (by omega))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter
noncomputable section

theorem bennett_of_cycles
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hcycles : ∀ᶠ k in Filter.atTop, ∃ (τ err : ℕ → ℝ) (Nlog η jump : ℝ) (h : ℕ),
      OrbitGuard (trackingGuard r g k) τ err Nlog η jump h (cutoff r k) ∧
      0 < w k ∧ 4*(2*w k) ≤ h ∧
      (charge (2*(k+1)) (2*w k) (cutoff r k) (τ (cutoff r k))
         (-Nlog + η + 3*h*jump) (∑ i ∈ range (cutoff r k), err i) / d k^(2*w k) -
       b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
       δ k^(2*w k) ≤ z k)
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
  refine bennett_of_expected_trace r p d g depth M C b δ w hpar ?_ hr hsmall hscale hsize
    hbad hc hl
  have hh : ∀ᶠ k in Filter.atTop,
      let t := (restricted (trackingGuard r g k) (fun s => graphTrace s (d k) (2*w k))
          (cutoff r k) 0 ∅ -
        b k^(2*w k)*restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅) /
        δ k^(2*w k)
      0 ≤ t ∧ t ≤ z k := by
    filter_upwards [hcycles,hpar,hl,hc] with k hcy hb hd hst
    obtain ⟨τ,err,Nlog,η,jump,h,hG,hw,hm,hz'⟩ := hcy
    have ht := hG.trace_interval hd.1 (w k) hw hm hb.1 hb.2 (by
      intro s hs
      obtain ⟨_,_,_,ρ,Z,B,_⟩ := hst s hs
      exact ⟨B.nonempty,fun i hi => (B.rows i hi).1⟩)
    exact ⟨ht.1,ht.2.trans hz'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end
end Response.SumFree

namespace Response.SumFree.Protected
open Finset Real Classical
noncomputable section
variable {N : ℕ} [NeZero N]

abbrev History (N : ℕ) := List (ZMod N × ZMod N)

def route : ℕ → ZMod N → ZMod N → (History N → ℝ) → ℝ
  | 0, x, y, f => if x = y then f [] else 0
  | m+1, x, y, f => ∑ z ∈ univ.erase x, ∑ w ∈ steps x z,
      route m z y (fun p => f ((x,w)::p))

def tours (m : ℕ) (f : History N → ℝ) := ∑ x : ZMod N, route m x x f

def chosen (p : History N) := (p.map Prod.snd).toFinset
def vertices (p : History N) := (p.map Prod.fst).toFinset

theorem route_walk (m : ℕ) (x y : ZMod N) (f : Finset (ZMod N) → Finset (ZMod N) → ℝ)
    (X Y : Finset (ZMod N)) :
    walk f m X Y x y = route m x y (fun p => f (X ∪ chosen p) (Y ∪ vertices p)) := by
  induction m generalizing x X Y with
  | zero => simp [walk,route,chosen,vertices]
  | succ m ih => simp only [walk,route,ih,chosen,vertices,List.map_cons,List.toFinset_cons,
      insert_union,union_insert]

theorem cycles_tours (m : ℕ) (f : Finset (ZMod N) → Finset (ZMod N) → ℝ) :
    cycles f m = tours m (fun p => f (chosen p) (vertices p)) := by
  simp [cycles,tours,route_walk]

theorem route_mono (m : ℕ) (x y : ZMod N) {f g : History N → ℝ}
    (h : ∀ p, p.length = m → f p ≤ g p) : route m x y f ≤ route m x y g := by
  induction m generalizing x f g with
  | zero =>
    simp only [route]
    split
    · exact h _ rfl
    exact le_rfl
  | succ m ih =>
    simp only [route]
    exact sum_le_sum (fun z _ => sum_le_sum (fun w _ =>
      ih z (fun p hp => h ((x,w)::p) (by simp [hp]))))

theorem route_zero (m : ℕ) (x y : ZMod N) : route m x y (fun _ => 0) = 0 := by
  induction m generalizing x <;> simp [route, *]

theorem route_sum {ι : Type} (S : Finset ι) (m : ℕ) (x y : ZMod N) (f : ι → History N → ℝ) :
    route m x y (fun p => ∑ i ∈ S, f i p) = ∑ i ∈ S, route m x y (f i) := by
  induction m generalizing x f with
  | zero => simp only [route];split <;> simp
  | succ m ih =>
    simp only [route,ih]
    rw [sum_comm (s := S)]
    exact sum_congr rfl (fun _ _ => sum_comm)

theorem route_scale (m : ℕ) (x y : ZMod N) (f : History N → ℝ) (a : ℝ) :
    route m x y (fun p => a * f p) = a * route m x y f := by
  induction m generalizing x f with
  | zero => simp only [route];split <;> simp
  | succ m ih => simp only [route,ih,mul_sum]

theorem tours_sum {ι : Type} (S : Finset ι) (m : ℕ) (f : ι → History N → ℝ) :
    tours m (fun p => ∑ i ∈ S, f i p) = ∑ i ∈ S, tours m (f i) := by
  simp only [tours,route_sum]
  exact sum_comm

theorem tours_scale (m : ℕ) (f : History N → ℝ) (a : ℝ) :
    tours m (fun p => a * f p) = a * tours m f := by
  simp only [tours,route_scale,mul_sum]

theorem tours_mono (m : ℕ) {f g : History N → ℝ}
    (h : ∀ p, p.length = m → f p ≤ g p) : tours m f ≤ tours m g :=
  sum_le_sum (fun _ _ => route_mono m _ _ h)

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N] (P : ZMod N × ZMod N → Prop)

def misses (p : History N) := (p.filter (fun e => decide (¬ P e))).length
def allow (k : ℕ) (p : History N) : ℝ := if misses P p ≤ k then 1 else 0
def hits (x z : ZMod N) : ℝ := ((steps x z).filter (fun w => P (x,w))).card

omit [NeZero N] in
theorem hits_nonneg (x z : ZMod N) : 0 ≤ hits P x z := by unfold hits;positivity

theorem route_nonneg (m : ℕ) (x y : ZMod N) (k : ℕ) :
    0 ≤ route m x y (allow P k) := by
  rw [← route_zero m x y]
  apply route_mono
  intro p _
  unfold allow
  split <;> norm_num

theorem route_next (m : ℕ) (x y : ZMod N) :
    route (m+1) x y (allow P 0) ≤ ∑ z, hits P x z * route m z y (allow P 0) := by
  rw [route]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase x))
    (fun z _ _ => mul_nonneg (hits_nonneg P x z) (route_nonneg P m z y 0)))
  apply sum_le_sum
  intro z _
  unfold hits
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  apply sum_le_sum
  intro w _
  split
  next hp =>
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])
  next hp =>
    rw [← route_zero m z y]
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])

theorem route_one (m : ℕ) (x y : ZMod N) :
    route (m+1) x y (allow P 1) ≤
      (∑ z, hits P x z * route m z y (allow P 1)) + 3 * ∑ z, route m z y (allow P 0) := by
  rw [route,mul_sum,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase x)) (fun z _ _ =>
    add_nonneg (mul_nonneg (hits_nonneg P x z) (route_nonneg P m z y 1))
      (mul_nonneg (by norm_num) (route_nonneg P m z y 0))))
  apply sum_le_sum
  intro z _
  unfold hits
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  have h := steps_sum_le x z (route_nonneg P m z y 0) (fun _ => route m z y (allow P 0))
    (fun _ => le_rfl)
  apply le_trans _ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  next hp =>
    apply le_add_of_le_of_nonneg _ (route_nonneg P m z y 0)
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])
  next hp =>
    rw [zero_add]
    exact route_mono _ _ _ (fun p _ => by simp [allow,misses,hp])

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N] {P : ZMod N × ZMod N → Prop} {C : ℝ}

theorem route_columns (hc : 0 ≤ C) (hcol : ∀ z, ∑ x, hits P x z ≤ C)
    (m : ℕ) (y : ZMod N) : ∑ x, route m x y (allow P 0) ≤ C^m := by
  induction m with
  | zero => simp [route,allow,misses]
  | succ m ih =>
    apply (sum_le_sum (fun x _ => route_next P m x y)).trans
    rw [sum_comm,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hc)
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol z) (route_nonneg _ _ _ _ _)

theorem route_gap (hc : 1 ≤ C) (hrow : ∀ x, ∑ z, hits P x z ≤ C)
    (hcol : ∀ z, ∑ x, hits P x z ≤ C) (m : ℕ) (x y : ZMod N) :
    route m x y (allow P 1) ≤ (1+3*(m:ℝ))*C^m := by
  have hn : 0 ≤ C := le_trans zero_le_one hc
  induction m generalizing x with
  | zero => simp [route,allow,misses];split <;> norm_num
  | succ m ih =>
    apply (route_one P m x y).trans
    have h := sum_le_sum (s := univ) (fun z _ =>
      mul_le_mul_of_nonneg_left (ih z) (hits_nonneg P x z))
    rw [← sum_mul] at h
    have hh := h.trans (mul_le_mul_of_nonneg_right (hrow x) (by positivity))
    have hg := (route_columns hn hcol m y).trans
      (show C^m ≤ C^(m+1) from pow_le_pow_right₀ hc (by omega))
    apply (add_le_add hh (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 3))).trans
    exact le_of_eq (by push_cast;ring)

theorem tours_all (hc : 0 ≤ C) (hcol : ∀ z, ∑ x, hits P x z ≤ C)
    (m : ℕ) : tours m (allow P 0) ≤ (N:ℝ) * C^m := by
  have h : ∀ x : ZMod N, route m x x (allow P 0) ≤ C^m := fun x =>
    (single_le_sum (f := fun z => route m z x (allow P 0))
      (fun _ _ => route_nonneg _ _ _ _ _) (mem_univ x)).trans (route_columns hc hcol m x)
  apply (sum_le_sum (s := univ) (fun x _ => h x)).trans
  simp [ZMod.card]

theorem tours_gap (hc : 1 ≤ C) (hrow : ∀ x, ∑ z, hits P x z ≤ C)
    (hcol : ∀ z, ∑ x, hits P x z ≤ C) (m : ℕ) :
    tours m (allow P 1) ≤ (N:ℝ) * ((1+3*(m:ℝ))*C^m) := by
  apply (sum_le_sum (s := univ) (fun x _ => route_gap hc hrow hcol m x x)).trans
  simp [ZMod.card]

def vertexTest (V : Finset (ZMod N)) (e : ZMod N × ZMod N) := e.1 ∈ V

theorem tours_vertices (V : Finset (ZMod N)) {m : ℕ} (hm : 0 < m) :
    tours m (allow (vertexTest V) 0) ≤ (3*(V.card:ℝ))^m := by
  let P := vertexTest V
  have h : ∀ x z, hits P x z ≤ if x ∈ V then 3 else 0 := by
    intro x z
    split
    next hx =>
      have hb := steps_card x z
      simp [hits,P,vertexTest,hx]
      exact_mod_cast hb
    next hx => simp [hits,P,vertexTest,hx]
  have hcol : ∀ z, ∑ x, hits P x z ≤ 3*(V.card:ℝ) := by
    intro z
    apply (sum_le_sum (s := univ) (fun x _ => h x z)).trans
    simp [mul_comm]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hu : ∀ x, route (m+1) x x (allow P 0) ≤
      (if x ∈ V then 3 else 0) * (3*(V.card:ℝ))^m := by
    intro x
    apply (route_next P m x x).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (route_columns (by positivity) hcol m x)
      (by split <;> norm_num))
    rw [mul_sum]
    exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (h x z) (route_nonneg _ _ _ _ _))
  apply (sum_le_sum (s := univ) (fun x _ => hu x)).trans
  rw [← sum_mul,pow_succ']
  simp [mul_comm]

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def witnessTest (W : Finset (ZMod N)) (e : ZMod N × ZMod N) := e.2 ∈ W

omit [NeZero N] in
theorem steps_exchange {x y z : ZMod N} (h : z ∈ steps x y) : y ∈ steps x z := by
  simp only [steps,mem_insert,mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl
  · right;right;abel
  · right;left;abel
  · left;abel

omit [NeZero N] in
theorem steps_symm (x y : ZMod N) : steps x y = steps y x := by
  ext z
  simp only [steps,mem_insert,mem_singleton,add_comm y x]
  tauto

omit [NeZero N] in
theorem witness_hits (W : Finset (ZMod N)) (x z : ZMod N) :
    hits (witnessTest W) x z = ∑ w ∈ W, if z ∈ steps x w then 1 else 0 := by
  have h : (steps x z).filter (fun w => witnessTest W (x,w)) =
      W.filter (fun w => z ∈ steps x w) := by
    ext w
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.2,steps_exchange h.1⟩,fun h => ⟨steps_exchange h.2,h.1⟩⟩
  rw [hits,h,← sum_filter]
  simp

theorem witness_rows (W : Finset (ZMod N)) (x : ZMod N) :
    ∑ z, hits (witnessTest W) x z ≤ 3*(W.card:ℝ) := by
  simp only [witness_hits]
  rw [sum_comm]
  have h : ∀ w, (∑ z, if z ∈ steps x w then (1:ℝ) else 0) ≤ 3 := by
    intro w
    simp
    exact_mod_cast steps_card x w
  apply (sum_le_sum (s := W) (fun w _ => h w)).trans
  simp [mul_comm]

theorem witness_cols (W : Finset (ZMod N)) (z : ZMod N) :
    ∑ x, hits (witnessTest W) x z ≤ 3*(W.card:ℝ) := by
  apply le_trans _ (witness_rows W z)
  apply sum_le_sum
  intro x _
  rw [hits,hits,steps_symm x z]
  exact le_rfl

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def representative (x : ZMod N) := if x.val ≤ (-x).val then x else -x
def orbits (X : Finset (ZMod N)) := (X.filter (fun x => x ≠ -x)).image representative
def signs (U : Finset (ZMod N)) := U ∪ U.image Neg.neg
def fixed (N : ℕ) [NeZero N] := univ.filter (fun x : ZMod N => x = -x)
def palette (U : Finset (ZMod N)) := signs U ∪ fixed N

theorem rep_neg (x : ZMod N) : representative (-x) = representative x := by
  simp only [representative,neg_neg]
  split <;> split
  · exact ZMod.val_injective _ (by omega)
  · exact rfl
  · exact rfl
  · omega

omit [NeZero N] in
theorem self_signs {x : ZMod N} {U : Finset (ZMod N)} (h : representative x ∈ U) :
    x ∈ signs U := by
  rw [signs,mem_union]
  unfold representative at h
  split at h
  · exact Or.inl h
  exact Or.inr (mem_image.mpr ⟨_,h,neg_neg x⟩)

theorem self_palette {x : ZMod N} {U : Finset (ZMod N)}
    (h : x ≠ -x → representative x ∈ U) : x ∈ palette U := by
  by_cases he : x = -x
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  exact mem_union_left _ (self_signs (h he))

omit [NeZero N] in
theorem orbit_mem {x : ZMod N} {X : Finset (ZMod N)}
    (hx : x ∈ X) (he : x ≠ -x) : representative x ∈ orbits X :=
  mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩

omit [NeZero N] in
theorem orbits_card (X : Finset (ZMod N)) : (orbits X).card ≤ X.card :=
  card_image_le.trans (card_filter_le _ _)

omit [NeZero N] in
theorem signs_card (U : Finset (ZMod N)) : (signs U).card ≤ 2*U.card := by
  unfold signs
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem fixed_card (N : ℕ) [NeZero N] : (fixed N).card ≤ 2 := by
  apply le_trans _ (congruence_count (N := N) 2 (by omega) 0)
  apply card_le_card
  intro x hx
  have h := (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  push_cast
  rw [two_mul,← eq_neg_iff_add_eq_zero]
  exact h

theorem palette_card (U : Finset (ZMod N)) : (palette U).card ≤ 2*U.card+2 :=
  (card_union_le _ _).trans (Nat.add_le_add (signs_card _) (fixed_card _))

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def omitWitness (U : Finset (ZMod N)) (u : ZMod N) :=
  witnessTest (palette (U.erase u))

omit [NeZero N] in
theorem misses_zero {P : ZMod N × ZMod N → Prop} (p : History N)
    (h : ∀ e ∈ p, P e) : misses P p = 0 := by
  unfold misses
  rw [List.filter_eq_nil_iff.mpr]
  · exact rfl
  intro e he
  simp [h e he]

omit [NeZero N] in
theorem mem_chosen {p : History N} {e : ZMod N × ZMod N} (h : e ∈ p) : e.2 ∈ chosen p :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

omit [NeZero N] in
theorem mem_vertices {p : History N} {e : ZMod N × ZMod N} (h : e ∈ p) : e.1 ∈ vertices p :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem misses_total (U : Finset (ZMod N)) (p : History N)
    (h : ∀ e ∈ p, e.2 ≠ -e.2 → representative e.2 ∈ U) :
    (∑ u ∈ U, misses (omitWitness U u) p) ≤ p.length := by
  induction p with
  | nil => simp [misses]
  | cons e p ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have he : ∀ u ∈ U, misses (omitWitness U u) (e::p) ≤
        misses (omitWitness U u) p + if representative e.2 = u then 1 else 0 := by
      intro u _
      by_cases heq : representative e.2 = u
      · simp only [heq,ite_true,misses,List.filter_cons]
        split <;> simp
      have hg : omitWitness U u e := self_palette (fun hn =>
        mem_erase.mpr ⟨heq,h e (List.mem_cons_self) hn⟩)
      simp [misses,hg,heq]
    apply (sum_le_sum he).trans
    rw [sum_add_distrib,List.length_cons]
    apply Nat.add_le_add ht
    simp only [sum_ite_eq]
    split <;> omega

theorem one_gap (p : History N) (hl : p.length < 2*(orbits (chosen p)).card) :
    ∃ U : Finset (ZMod N), U.card+1 = (orbits (chosen p)).card ∧
      misses (witnessTest (palette U)) p ≤ 1 := by
  let V := orbits (chosen p)
  have ht := misses_total V p (fun _ he hn => orbit_mem (mem_chosen he) hn)
  have h : ∃ u ∈ V, misses (omitWitness V u) p ≤ 1 := by
    by_contra! hn
    have he := sum_le_sum (s := V) (fun u hu =>
      (show 2 ≤ misses (omitWitness V u) p from hn u hu))
    rw [sum_const,smul_eq_mul,mul_comm] at he
    exact (not_lt.mpr (he.trans ht)) hl
  obtain ⟨u,hu,he⟩ := h
  exact ⟨V.erase u,card_erase_add_one hu,he⟩

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def shape (k l : ℕ) (p : History N) : Prop :=
  possible (chosen p) (vertices p) ∧
  (orbits (vertices p)).card = k ∧ (orbits (chosen p)).card = l

def mass (k l : ℕ) (p : History N) : ℝ := if shape k l p then 1 else 0

def complexity (m : ℕ) := (1+3*(m:ℝ))*(6*m+6)^m

def dimension (m k l : ℕ) := min k (if 2*l ≤ m then l+1 else l)

theorem shape_cover (m k l a gap : ℕ) (P : Finset (ZMod N) → ZMod N × ZMod N → Prop)
    {C : ℝ} (hc : 0 ≤ C)
    (cover : ∀ p, p.length = m → shape k l p → ∃ U : Finset (ZMod N), U.card = a ∧ misses (P U) p ≤ gap)
    (count : ∀ U : Finset (ZMod N), U.card = a → tours m (allow (P U) gap) ≤ C) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^a*C := by
  let S : Finset (Finset (ZMod N)) := univ.powersetCard a
  have hs : (S.card:ℝ) ≤ (N:ℝ)^a := by
    simp only [S,card_powersetCard,card_univ,ZMod.card]
    exact_mod_cast Nat.choose_le_pow N a
  let f := fun U => allow (P U) gap
  have h : tours (N := N) m (mass k l) ≤ tours m (fun p => ∑ U ∈ S, f U p) := by
    apply tours_mono
    intro p hp
    have hn : ∀ U ∈ S, 0 ≤ f U p := by
      intro U _
      unfold f allow
      split <;> norm_num
    unfold mass
    split
    next ht =>
      obtain ⟨U,hu,he⟩ := cover p hp ht
      have hm : U ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hu⟩
      have hf : f U p = 1 := by simp [f,allow,he]
      exact hf.symm.le.trans (single_le_sum hn hm)
    exact sum_nonneg hn
  rw [tours_sum] at h
  apply (h.trans (sum_le_sum (fun U hu => count U (mem_powersetCard.mp hu).2))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hc

theorem shape_vertices {m k : ℕ} (l : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^k*complexity m := by
  refine shape_cover m k l k 0 (fun U => vertexTest (signs U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p _ hp
    refine ⟨orbits (vertices p),hp.2.1,?_⟩
    apply le_of_eq
    apply misses_zero
    intro e he
    have h := mem_vertices he
    exact self_signs (orbit_mem h (hp.1 _ h).1)
  intro U hu
  apply (tours_vertices (signs U) hm).trans
  have h : 3*((signs U).card:ℝ) ≤ 6*m+6 := by
    have h₁ := signs_card U
    exact_mod_cast (show 3*(signs U).card ≤ 6*m+6 by omega)
  unfold complexity
  exact (pow_le_pow_left₀ (by positivity) h m).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem palette_size {m : ℕ} {U : Finset (ZMod N)} (h : U.card ≤ m) :
    3*((palette U).card:ℝ) ≤ 6*m+6 := by
  have h₁ := palette_card U
  exact_mod_cast (show 3*(palette U).card ≤ 6*m+6 by omega)

theorem shape_witnesses {m l : ℕ} (k : ℕ) (hl : l ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^(l+1)*complexity m := by
  rw [pow_succ,mul_assoc]
  refine shape_cover m k l l 0 (fun U => witnessTest (palette U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p _ hp
    refine ⟨orbits (chosen p),hp.2.2,?_⟩
    apply le_of_eq
    apply misses_zero
    intro e he
    exact self_palette (orbit_mem (mem_chosen he))
  intro U hu
  have hcol := fun z => (witness_cols (palette U) z).trans (palette_size (hu.le.trans hl))
  apply (tours_all (by positivity) hcol m).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])

theorem shape_one_gap {m l : ℕ} (k : ℕ) (hl : l ≤ m) (h : m < 2*l) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^l*complexity m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [pow_succ,mul_assoc]
  refine shape_cover m k (a+1) a 1 (fun U => witnessTest (palette U))
    (by unfold complexity;positivity) ?_ ?_
  · intro p hm hp
    obtain ⟨U,hu,he⟩ := one_gap p (by rw [hm,hp.2.2];exact h)
    rw [hp.2.2] at hu
    exact ⟨U,by omega,he⟩
  intro U hu
  have hsize := palette_size (U := U) (m := m) (by omega)
  have hrow := fun z => (witness_rows (palette U) z).trans hsize
  have hcol := fun z => (witness_cols (palette U) z).trans hsize
  exact tours_gap (by linarith [Nat.cast_nonneg (α := ℝ) m]) hrow hcol m

theorem shape_count {m k l : ℕ} (hm : 0 < m) (hk : k ≤ m) (hl : l ≤ m) :
    tours (N := N) m (mass k l) ≤ (N:ℝ)^(dimension m k l)*complexity m := by
  unfold dimension
  rcases min_choice k (if 2*l ≤ m then l+1 else l) with h|h
  · rw [h]
    exact shape_vertices l hm hk
  rw [h]
  split
  · exact shape_witnesses k hl
  next he => exact shape_one_gap k hl (by omega)

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical
noncomputable section
variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem sign_mem {x : ZMod N} {X : Finset (ZMod N)} :
    x ∈ signs X ↔ x ∈ X ∨ -x ∈ X := by
  simp only [signs,mem_union,mem_image]
  constructor
  · rintro (hx|⟨y,hy,rfl⟩)
    · exact Or.inl hx
    exact Or.inr (by simpa using hy)
  rintro (hx|hx)
  · exact Or.inl hx
  exact Or.inr ⟨_,hx,neg_neg x⟩

theorem orbit_property {x : ZMod N} {X : Finset (ZMod N)} (h : x ∈ orbits X) :
    x ∈ signs X ∧ x ≠ -x ∧ representative x = x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have he : representative y = y ∨ representative y = -y := by
    unfold representative
    split <;> simp
  rcases he with he|he
  · rw [he]
    exact ⟨sign_mem.mpr (Or.inl hy),hn,he⟩
  rw [he]
  refine ⟨sign_mem.mpr (Or.inr (by simpa using hy)),by simpa using Ne.symm hn,?_⟩
  exact (rep_neg y).trans he

theorem orbits_disjoint (X : Finset (ZMod N)) :
    Disjoint (orbits X) ((orbits X).image Neg.neg) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  have h₁ := orbit_property hx
  have h₂ := orbit_property hy
  exact h₂.2.1 (h₂.2.2.symm.trans ((rep_neg y).symm.trans h₁.2.2))

theorem orbits_double (X : Finset (ZMod N)) : 2*(orbits X).card ≤ (signs X).card := by
  have h : signs (orbits X) ⊆ signs X := by
    intro x hx
    rcases sign_mem.mp hx with h|h
    · exact (orbit_property h).1
    have he := sign_mem.mp (orbit_property h).1
    exact sign_mem.mpr (by simpa [or_comm] using he)
  have he := card_le_card h
  rw [signs,card_union_of_disjoint (orbits_disjoint X),card_image_of_injective _ neg_injective,
    ← two_mul] at he
  exact he

omit [NeZero N] in
theorem signs_card_exact (X : Finset (ZMod N)) :
    (signs X).card + (X.filter (fun x => -x ∈ X)).card = 2*X.card := by
  have he : X ∩ X.image Neg.neg = X.filter (fun x => -x ∈ X) := by
    ext x
    simp only [mem_inter,mem_filter,mem_image]
    exact ⟨fun ⟨hx,y,hy,he⟩ => ⟨hx,by rw [← he,neg_neg];exact hy⟩,
      fun h => ⟨h.1,_,h.2,neg_neg x⟩⟩
  unfold signs
  rw [← he,card_union_add_card_inter,card_image_of_injective _ neg_injective,two_mul]

omit [NeZero N] in
theorem coeff_exact (X : Finset (ZMod N)) :
    coeff X ∅ = (X.card:ℝ)+(signs X).card := by
  have he : ∀ y ∈ X, orbitWeight X ∅ y = 3 - if -y ∈ X then 1 else 0 := by
    intro y _
    unfold orbitWeight
    split <;> norm_num
  unfold coeff
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole]
  have hh := signs_card_exact X
  have h : ((signs X).card:ℝ)+(X.filter (fun x => -x ∈ X)).card = 2*X.card := by
    exact_mod_cast hh
  linarith

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {X Y : Finset (ZMod N)}

omit [NeZero N] in
theorem possible.disjoint (h : possible X Y) : Disjoint X Y :=
  disjoint_left.mpr (fun y hx hy => (h y hy).2.1 hx)

omit [NeZero N] in
theorem possible.coefficients (h : possible X Y) :
    orbitCoeff X Y ∅ = (X.card:ℝ)+(signs X).card+(Y.card+(signs Y).card:ℝ) := by
  have he : orbitCoeff X Y ∅ = coeff (X ∪ Y) ∅ := by simp [orbitCoeff,pending,coeff]
  rw [he,coeff_union,coeff_exact,coeff_exact]
  intro x hx y hy
  have hn := h y hy
  exact ⟨fun he => hn.2.1 (he ▸ hx),fun he => hn.2.2.1 (by rw [← he,neg_neg];exact hx)⟩

theorem possible.lower (h : possible X Y) :
    (X.card:ℝ)+2*(orbits X).card+3*(orbits Y).card ≤ orbitCoeff X Y ∅ := by
  rw [h.coefficients]
  have hx : 2*((orbits X).card:ℝ) ≤ (signs X).card := by exact_mod_cast orbits_double X
  have hy : 2*((orbits Y).card:ℝ) ≤ (signs Y).card := by exact_mod_cast orbits_double Y
  have hy' : ((orbits Y).card:ℝ) ≤ Y.card := by exact_mod_cast orbits_card Y
  linarith

theorem maximal_orbits {m : ℕ} (h : X.card ≤ m) (he : (orbits X).card = m) :
    X.card = m ∧ ∀ y ∈ X, -y ∉ X := by
  have h₁ := signs_card_exact X
  have h₂ := orbits_double X
  refine ⟨by omega,?_⟩
  intro y hy ho
  have hpos : 0 < (X.filter (fun x => -x ∈ X)).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ho⟩⟩
  omega

omit [NeZero N] in
theorem history_sizes (p : History N) :
    (chosen p).card ≤ p.length ∧ (vertices p).card ≤ p.length := by
  constructor
  · simpa [chosen] using (p.map Prod.snd).toFinset_card_le
  simpa [vertices] using (p.map Prod.fst).toFinset_card_le

theorem shape_principal {m : ℕ} {p : History N} (hp : p.length = m) (h : shape m m p) :
    principal m (chosen p) (vertices p) := by
  obtain ⟨hx,hx'⟩ := maximal_orbits ((history_sizes p).1.trans hp.le) h.2.2
  obtain ⟨hy,hy'⟩ := maximal_orbits ((history_sizes p).2.trans hp.le) h.2.1
  refine ⟨hx,hy,by rw [card_union_of_disjoint h.1.disjoint,hx,hy,two_mul],?_⟩
  intro x hs hn
  rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp hn with hn|hn
  · exact hx' x hs hn
  · exact (h.1 _ hn).2.2.1 (by simpa using hs)
  · exact (h.1 _ hs).2.2.1 hn
  exact hy' x hs hn

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {X Y : Finset (ZMod N)}

def price (m k l j : ℕ) (t ν ε : ℝ) :=
  (j:ℝ)^l * exp (ε + l*ν - 3*k*t) * (1+(j:ℝ)*exp (ν+2*t))^(2*m)

theorem possible.table_bound (h : possible X Y) (j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) :
    table X Y j t ν ε ≤
      (j:ℝ)^(orbits X).card * exp (ε + (orbits X).card*ν - 3*(orbits Y).card*t) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (orbits_card X)
  have hh : ((j:ℝ)*exp (ν+2*t))^u ≤ 1 := pow_le_one₀ (by positivity) hj
  rw [mul_pow,← exp_natCast_mul] at hh
  apply le_trans _ (mul_le_of_le_one_right (by positivity) hh)
  unfold table
  rw [mul_mul_mul_comm,← pow_add,← exp_add,← hu]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hd := h.lower
  rw [hu,Nat.cast_add] at hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd ht]

theorem possible.price_bound (h : possible X Y) (j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) {m : ℕ} (hx : X.card ≤ m) (hy : Y.card ≤ m) :
    cycleWeight j t ν ε X Y ≤ price m (orbits Y).card (orbits X).card j t ν ε := by
  have hb : (missing (X ∪ Y)).card ≤ 2*m := by
    apply (card_le_card (sdiff_subset : missing (X ∪ Y) ⊆ (X ∪ Y).image Neg.neg)).trans
    exact card_image_le.trans ((card_union_le X Y).trans (by omega))
  unfold cycleWeight price
  simp only [h,ite_true]
  exact mul_le_mul (h.table_bound j ε ht hj)
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hb)
    (by positivity) (by positivity)

def shapes (m : ℕ) := ((range (m+1)) ×ˢ (range (m+1))).erase (m,m)

theorem price_cover (m j : ℕ) {t ν : ℝ} (ε : ℝ)
    (ht : 0 ≤ t) (hj : (j:ℝ)*exp (ν+2*t) ≤ 1) (p : History N) (hp : p.length = m) :
    (if principal m (chosen p) (vertices p) then 0 else cycleWeight j t ν ε (chosen p) (vertices p))
    ≤ ∑ a ∈ shapes m, price m a.1 a.2 j t ν ε * mass a.1 a.2 p := by
  have hn : ∀ a ∈ shapes m, 0 ≤ price m a.1 a.2 j t ν ε * mass a.1 a.2 p := by
    intro a _
    unfold price mass
    split <;> positivity
  split
  · exact sum_nonneg hn
  next hnpr =>
    by_cases hs : possible (chosen p) (vertices p)
    · let a := ((orbits (vertices p)).card,(orbits (chosen p)).card)
      have h : shape a.1 a.2 p := ⟨hs,rfl,rfl⟩
      have hne : a ≠ (m,m) := by
        intro he
        rw [he] at h
        exact hnpr (shape_principal hp h)
      have hx := (history_sizes p).1.trans hp.le
      have hy := (history_sizes p).2.trans hp.le
      have ha : a ∈ shapes m := mem_erase.mpr ⟨hne,mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le ((orbits_card _).trans hy)),
         mem_range.mpr (Nat.lt_succ_of_le ((orbits_card _).trans hx))⟩⟩
      apply le_trans _ (single_le_sum hn ha)
      have he : mass a.1 a.2 p = 1 := by simp [mass,h]
      rw [he,mul_one]
      exact hs.price_bound j ε ht hj hx hy
    simp only [cycleWeight,hs,ite_false]
    exact sum_nonneg hn

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {k l m j : ℕ} {t ν ε δ b : ℝ}

theorem shape_parameters (ha : (k,l) ∈ shapes m) :
    k ≤ m ∧ l ≤ m ∧ (k ≠ m ∨ l ≠ m) := by
  simp only [shapes,mem_erase,mem_product,mem_range,ne_eq,Prod.mk.injEq] at ha
  omega

theorem shape_loss (ha : (k,l) ∈ shapes m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ) :
    (dimension m k l:ℝ) - ((m:ℝ)+l)/2 + b*((m:ℝ)-k) ≤ -δ := by
  obtain ⟨hk,hl,hn⟩ := shape_parameters ha
  have hd : dimension m k l ≤ k := min_le_left _ _
  have he : dimension m k l ≤ l ∨ (dimension m k l ≤ l+1 ∧ 2*l ≤ m) := by
    unfold dimension
    split <;> omega
  simpa [traceExponent] using trace_exponent_loss (v := 0) (w := 0) (e := 0)
    hb hδ hgap hk hl hn hd he hlen

theorem shape_price_loss (ha : (k,l) ∈ shapes m)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν) (ε : ℝ) :
    price m k l j t ν ε * (N:ℝ)^(dimension m k l) ≤
      principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hj' : 0 < (j:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (shape_loss ha hb hδ hgap hlen)
    (log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast NeZero.one_le))
  have hl : (l:ℝ) ≤ m := by exact_mod_cast (shape_parameters ha).2.1
  have h₂ := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hl)
  have he : (j:ℝ)^l * exp (ε+l*ν-3*k*t) * (N:ℝ)^(dimension m k l) ≤
      (j:ℝ)^m * exp (ε+m*ν-3*m*t) * (N:ℝ)^m * exp (-δ*log N) := by
    have hpow : ∀ (x : ℝ), 0 < x → ∀ n : ℕ, x^n = exp (n*log x) := fun x hx n => by rw [exp_natCast_mul,exp_log hx]
    rw [hpow j hj' l,hpow N hN (dimension m k l),hpow j hj' m,hpow N hN m]
    repeat rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [congrArg (fun u => u * ((m:ℝ)-k)) ht]
  unfold price principalCost
  convert mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (1+(j:ℝ)*exp (ν+2*t))^(2*m)) using 1 <;> ring

end
end Response.SumFree.Protected

namespace Response.SumFree.Protected
open Finset Classical Real
noncomputable section
variable {N : ℕ} [NeZero N] {m j : ℕ} {t ν δ b : ℝ}

theorem remainder_bound (hm : 0 < m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν)
    (hupper : (j:ℝ)*exp (ν+2*t) ≤ 1) (ε : ℝ) :
    remainder N m j t ν ε ≤
      ((m:ℝ)+1)^2*(principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) * complexity m) := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have ht' : 0 ≤ t := by linarith [mul_nonneg hb (log_nonneg hN)]
  unfold remainder
  rw [cycles_tours]
  apply (tours_mono m (price_cover m j ε ht' hupper)).trans
  rw [tours_sum]
  have h : ∀ a ∈ shapes m, tours (N := N) m
      (fun p => price m a.1 a.2 j t ν ε * mass a.1 a.2 p) ≤
      principalCost m j t ν ε * (N:ℝ)^m * exp (-δ*log N) * complexity m := by
    rintro ⟨k,l⟩ ha
    obtain ⟨hk,hl,_⟩ := shape_parameters ha
    rw [tours_scale]
    apply (mul_le_mul_of_nonneg_left (shape_count (N := N) hm hk hl)
      (by unfold price;positivity : 0 ≤ price m k l j t ν ε)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shape_price_loss ha hb hδ hgap hlen hj ht hlow ε)
      (by unfold complexity;positivity)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  have hn : ((shapes m).card:ℝ) ≤ ((m:ℝ)+1)^2 := by
    have hh : (shapes m).card ≤ (m+1)^2 := by
      unfold shapes
      apply (card_le_card (erase_subset _ _)).trans
      simp [sq]
    exact_mod_cast hh
  exact mul_le_mul_of_nonneg_right hn (by unfold principalCost complexity;positivity)

def momentCost (N m j : ℕ) (t ν ε δ : ℝ) :=
  principalCost m j t ν ε * (N:ℝ)^m *
    (3^m + ((m:ℝ)+1)^2*complexity m*exp (-δ*log N))

theorem charge_bound (hm : 0 < m) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*t = b*log N) (hlow : -log N/2 ≤ log j+ν)
    (hupper : (j:ℝ)*exp (ν+2*t) ≤ 1) (ε : ℝ) :
    charge N m j t ν ε ≤ momentCost N m j t ν ε δ := by
  unfold charge momentCost
  apply (add_le_add le_rfl (remainder_bound hm hb hδ hgap hlen hj ht hlow hupper ε)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem OrbitGuard.moment {guard : ℕ → Finset (ZMod N) → Prop}
    {τ err : ℕ → ℝ} {Nlog η jump : ℝ} {h : ℕ}
    (hG : OrbitGuard guard τ err Nlog η jump h j) {d : ℝ} (hd : 0 < d)
    (hm : 0 < m) (hcard : 4*m ≤ h) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hgap : b+δ ≤ 1/2) (hlen : 4 + 4*δ ≤ (m:ℝ)*δ)
    (hj : 0 < j) (ht : 3*τ j = b*log N) (hν : ν = -Nlog + η + 3*h*jump)
    (hlow : -log N/2 ≤ log j+ν) (hupper : (j:ℝ)*exp (ν+2*τ j) ≤ 1) :
    d^m * restricted guard (fun t => graphTrace t d m) j 0 ∅ ≤
      momentCost N m j (τ j) ν (∑ i ∈ range j, err i) δ := by
  subst ν
  exact (hG.trace_bound hd m hcard).trans ((cycles_split N _ _ _ _ _ hm).trans
    (charge_bound hm hb hδ hgap hlen hj ht hlow hupper _))

end
end Response.SumFree.Protected

namespace Response.SumFree
open Finset Classical
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

abbrev Stream (H : Type) := ℕ → Finset H

def prepend (s : Finset H) (w : Stream H) : Stream H
  | 0 => s
  | i+1 => w i

def expect : ℕ → Finset H → (Stream H → ℝ) → ℝ
  | 0,s,f => f (fun _ => s)
  | n+1,s,f => step s (fun t => expect n t (fun w => f (prepend s w)))

theorem expect_const (n : ℕ) (s : Finset H) (a : ℝ) :
    expect n s (fun _ => a) = a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [expect,funext (fun t => ih t)]
    exact run_const a 1 s

theorem expect_mono (n : ℕ) (s : Finset H) {f g : Stream H → ℝ}
    (h : ∀ w, f w ≤ g w) : expect n s f ≤ expect n s g := by
  induction n generalizing s f g with
  | zero => exact h _
  | succ n ih =>
    exact run_mono (fun t => ih t (fun w => h (prepend s w))) 1 s

theorem expect_linear (n : ℕ) (s : Finset H) (f g : Stream H → ℝ) (a : ℝ) :
    expect n s (fun w => f w + a*g w) = expect n s f + a*expect n s g := by
  induction n generalizing s f g with
  | zero => rfl
  | succ n ih =>
    simp only [expect,ih]
    exact run_linear _ _ a 1 s

theorem expect_scale (n : ℕ) (s : Finset H) (f : Stream H → ℝ) (a : ℝ) :
    expect n s (fun w => a*f w) = a*expect n s f := by
  simpa [expect_const] using expect_linear n s (fun _ => 0) f a

theorem expect_sum {ι : Type} (S : Finset ι) (n : ℕ) (s : Finset H)
    (f : ι → Stream H → ℝ) :
    expect n s (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, expect n s (f i) := by
  induction n generalizing s f with
  | zero => rfl
  | succ n ih =>
    simp only [expect,ih]
    exact run_sum S (fun i t => expect n t (fun w => f i (prepend s w))) 1 s

def safe (G : ℕ → Finset H → Prop) (i j : ℕ) (w : Stream H) : Prop :=
  ∀ u ≤ j, G (i+u) (w u)

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem safe_succ (G : ℕ → Finset H → Prop) (i j : ℕ) (s : Finset H) (w : Stream H) :
    safe G i (j+1) (prepend s w) ↔ G i s ∧ safe G (i+1) j w := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro u hu
    simpa [prepend,add_assoc,add_comm 1 u] using h (u+1) (by omega)
  rintro ⟨hs,hw⟩ (_|u) hu
  · exact hs
  simpa [prepend,add_assoc,add_comm 1 u] using hw u (by omega)

theorem expect_restricted (G : ℕ → Finset H → Prop) (i j n : ℕ) (h : j ≤ n)
    (s : Finset H) (f : Finset H → ℝ) :
    expect n s (fun w => if safe G i j w then f (w j) else 0) = restricted G f j i s := by
  induction j generalizing i n s with
  | zero =>
    cases n with
    | zero => simp [expect,restricted,safe]
    | succ n =>
      simp only [expect,show ∀ w, safe G i 0 (prepend s w) ↔ G i s by simp [safe,prepend],
        prepend,expect_const]
      exact run_const _ 1 s
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [expect,restricted,safe_succ,prepend]
    by_cases hs : G i s
    · simp only [hs,true_and,ite_true,ih (i+1) n (by omega)]
    simp only [hs,false_and,ite_false,expect_const]
    exact run_const 0 1 s

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def pass (G A : ℕ → Finset H → Prop) (j : ℕ) (w : Stream H) : Prop :=
  safe G 0 j w ∧ A j (w j)

def mark (P : Prop) : ℝ := if P then 1 else 0

def tested (G A : ℕ → Finset H → Prop) (j : ℕ) (u : ℕ) (s : Finset H) : Prop :=
  G u s ∧ (u = j → A j s)

theorem expect_bad (G A : ℕ → Finset H → Prop) (j n : ℕ) (h : j ≤ n)
    (s : Finset H) :
    expect n s (fun w => mark (¬pass G A j w)) =
      1 - restricted (tested G A j) (fun _ => 1) j 0 s := by
  have he : (fun w => mark (¬pass G A j w)) =
      (fun w => 1 + (-1:ℝ)*(if safe (tested G A j) 0 j w then 1 else 0)) := by
    funext w
    have hh : safe (tested G A j) 0 j w ↔ pass G A j w := by
      simp only [safe,tested,pass,zero_add]
      constructor
      · intro hh
        exact ⟨fun i hi => (hh i hi).1,(hh j le_rfl).2 rfl⟩
      rintro ⟨hg,ha⟩ i hi
      exact ⟨hg i hi,fun he => he.symm ▸ ha⟩
    rw [hh]
    by_cases hp : pass G A j w <;> norm_num [mark,hp]
  rw [he,expect_linear,expect_const,expect_restricted _ _ _ _ h s (fun _ => 1)]
  ring

def spent (G A : ℕ → Finset H → Prop) (D : Finset ℕ) (ω : ℕ → ℝ) (w : Stream H) :=
  ∑ j ∈ D, ω j * mark (¬pass G A j w)

theorem weighted_bad (G A : ℕ → Finset H → Prop) (n : ℕ) (s : Finset H)
    (D : Finset ℕ) (ω e : ℕ → ℝ)
    (hD : ∀ j ∈ D, j ≤ n) (hw : ∀ j ∈ D, 0 ≤ ω j)
    (h : ∀ j ∈ D, 1 - restricted (tested G A j) (fun _ => 1) j 0 s ≤ e j) :
    expect n s (fun w => mark (1 < spent G A D ω w)) ≤ ∑ j ∈ D, ω j * e j := by
  have he : ∀ w, mark (1 < spent G A D ω w) ≤ spent G A D ω w := by
    intro w
    unfold mark
    split
    next ht => exact ht.le
    exact sum_nonneg (fun j hj => mul_nonneg (hw j hj) (by unfold mark;split <;> norm_num))
  apply (expect_mono n s he).trans
  unfold spent
  rw [expect_sum]
  apply sum_le_sum
  intro j hj
  rw [expect_scale,expect_bad _ _ _ _ (hD j hj)]
  exact mul_le_mul_of_nonneg_left (h j hj) (hw j hj)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def traceTest (d a δ : ℕ → ℝ) (k : ℕ → ℕ) (j : ℕ) (s : Finset (ZMod N)) : Prop :=
  graphTrace s (d j) (2*k j) - (a j)^(2*k j) ≤ (δ j)^(2*k j)

structure Moment (G : ℕ → Finset (ZMod N) → Prop) (j k : ℕ) (d a δ : ℝ) where
  τ : ℕ → ℝ
  err : ℕ → ℝ
  η : ℝ
  jump : ℝ
  h : ℕ
  b : ℝ
  g : ℝ
  guard : OrbitGuard G τ err (log N) η jump h j
  positive : 0 < d
  lower : 0 ≤ a
  threshold : 0 < δ
  degree : ∀ s, G j s → (ordinarySet s).Nonempty ∧ ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d
  half : 0 < k
  capacity : 4*(2*k) ≤ h
  scale : 0 ≤ b
  gap : 0 < g
  slack : b+g ≤ 1/2
  length : 4+4*g ≤ ((2*k:ℕ):ℝ)*g
  time : 0 < j
  exponent : 3*τ j = b*log N
  low : -log N/2 ≤ log j+(-log N+η+3*h*jump)
  high : (j:ℝ)*exp ((-log N+η+3*h*jump)+2*τ j) ≤ 1

namespace Moment
variable {G : ℕ → Finset (ZMod N) → Prop} {j k : ℕ} {d a δ : ℝ}
  (B : Moment G j k d a δ)

def cost := momentCost N (2*k) j (B.τ j) (-log N+B.η+3*B.h*B.jump)
  (∑ i ∈ range j, B.err i) B.g

def excess :=
  (B.cost / d^(2*k) - a^(2*k) * restricted G (fun _ => 1) j 0 ∅) / δ^(2*k)

theorem price :
    charge N (2*k) j (B.τ j) (-log N+B.η+3*B.h*B.jump)
      (∑ i ∈ range j, B.err i) ≤ B.cost :=
  charge_bound (by have := B.half; omega) B.scale B.gap B.slack B.length
    B.time B.exponent B.low B.high _

theorem loss :
    let ok := fun s => graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k)
    1 - restricted (fun l s => G l s ∧ (l=j → ok s)) (fun _ => 1) j 0 ∅ ≤
      1 - restricted G (fun _ => 1) j 0 ∅ + B.excess := by
  intro ok
  have ht := restricted_trace_guard G d a δ j k B.positive B.lower B.threshold B.degree
  have hm := B.guard.moment B.positive (show 0 < 2*k by have := B.half;omega) B.capacity
    B.scale B.gap B.slack B.length B.time B.exponent rfl B.low B.high
  have hd := B.positive
  have hδ := B.threshold
  have hu : restricted G (fun s => graphTrace s d (2*k)) j 0 ∅ ≤ B.cost / d^(2*k) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact hm)
  have hb := ht.trans (div_le_div_of_nonneg_right (sub_le_sub hu le_rfl)
    (pow_nonneg hδ.le (2*k)))
  unfold excess ok
  linarith

end Moment

theorem weighted_trace (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ)
    (D : Finset ℕ) (ω d a δ : ℕ → ℝ) (k : ℕ → ℕ)
    (hD : ∀ j ∈ D, j ≤ n) (hw : ∀ j ∈ D, 0 ≤ ω j)
    (B : ∀ j ∈ D, Moment G j (k j) (d j) (a j) (δ j)) (e : ℕ → ℝ)
    (he : ∀ j, ∀ hj : j ∈ D,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect n ∅ (fun w => mark (1 < spent G (traceTest d a δ k) D ω w)) ≤
      ∑ j ∈ D, ω j * e j :=
  weighted_bad G _ n ∅ D ω e hD hw (fun j hj => (B j hj).loss.trans (he j hj))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths
noncomputable section

theorem bennett_of_moments
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ) (C : ∀ k, Finset (Residues k) → ℝ)
    (b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (hpar : ∀ᶠ k in Filter.atTop, 0 ≤ b k ∧ 0 < δ k)
    (z : ℕ → ℝ) (hz : Filter.Tendsto z Filter.atTop (nhds 0))
    (hmoment : ∀ᶠ k in Filter.atTop,
      ∃ B : Moment (trackingGuard r g k) (cutoff r k) (w k) (d k) (b k) (δ k),
        B.excess ≤ z k)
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
  refine bennett_of_cycles r p d g depth M C b δ w hpar z hz ?_ hr hsmall hscale hsize
    hbad hc hl
  filter_upwards [hmoment] with k hk
  obtain ⟨B,hB⟩ := hk
  refine ⟨B.τ,B.err,Real.log (2*(k+1):ℕ),B.η,B.jump,B.h,B.guard,B.half,B.capacity,?_⟩
  have hd := B.positive
  have hδ := B.threshold
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub (div_le_div_of_nonneg_right B.price (by positivity)) le_rfl)
      (by positivity)) hB

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def multiplicity (s : Finset (ZMod N)) (x y : ZMod N) :=
  (((crosses (link x) s).filter (fun p => p.2 = y)).card:ℝ)

def rowCentered (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :=
  ∑ a ∈ crosses (link x) s,
    if a.2 ∈ ordinarySet s then lpCenter (ordinarySet s) u a.2 else 0

theorem rowCentered_sum (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :
    rowCentered s u x =
      ∑ y ∈ ordinarySet s, multiplicity s x y * lpCenter (ordinarySet s) u y := by
  let F := fun y : ZMod N => if y ∈ ordinarySet s then lpCenter (ordinarySet s) u y else 0
  have he : ∀ a ∈ crosses (link x) s, a.2 ∈ univ := fun _ _ => mem_univ _
  change (∑ a ∈ crosses (link x) s, F a.2) = _
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) he]
  have h : ∀ y, (∑ a ∈ (crosses (link x) s).filter (fun p => p.2=y), F a.2) =
      if y ∈ ordinarySet s then multiplicity s x y * lpCenter (ordinarySet s) u y else 0 := by
    intro y
    rw [sum_congr rfl (fun a ha => congrArg F (mem_filter.mp ha).2)]
    simp [F,multiplicity]
  simp only [h,← sum_filter]
  simp

theorem multiplicity_row (s : Finset (ZMod N)) (x : ZMod N) :
    ∑ y ∈ ordinarySet s, multiplicity s x y ≤ d2 (link x) s := by
  have he : ∀ a ∈ crosses (link x) s, a.2 ∈ univ := fun _ _ => mem_univ _
  have h := sum_fiberwise_of_maps_to (g := Prod.snd) he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [d2_count,← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem multiplicity_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    multiplicity s x y = multiplicity s y x := by
  let F := fun x y : ZMod N => (crosses (link x) s).filter (fun p => p.2 = y)
  have h : ∀ x ∈ ordinarySet s, ∀ y ∈ ordinarySet s, (F x y).card ≤ (F y x).card := by
    intro a ha b hb
    apply card_le_card_of_injOn (fun p => (p.1,a))
    · rintro ⟨z,t⟩ hp
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      change t = b at heq
      subst t
      obtain ⟨hl,hz,hq⟩ := mem_filter.mp hp'
      obtain ⟨_,hne,h0,hb0,hna,hba,hlink⟩ := mem_filter.mp hl
      have ha' := (mem_filter.mp ha).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hz,ha'⟩,rfl⟩
      refine mem_filter.mpr ⟨mem_univ _,hna,h0,available_ne_zero ha',hne,Ne.symm hba,?_⟩
      simp only [add_comm a b] at hlink ⊢
      tauto
    intro p hp q hq he
    have hfst := congrArg Prod.fst he
    exact Prod.ext hfst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact congrArg Nat.cast (Nat.le_antisymm (h _ hx _ hy) (h _ hy _ hx))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d p D : ℝ} {B : ℕ}

omit [NeZero N] in
theorem schur_center (A : Finset (ZMod N)) (hp : 1 ≤ p) (w : ZMod N → ZMod N → ℝ)
    (hw : ∀ v ∈ A, ∀ y ∈ A, 0 ≤ w v y)
    (hs : ∀ v ∈ A, ∀ y ∈ A, w v y = w y v)
    (hd : 0 < D) (hD : ∀ v ∈ A, ∑ y ∈ A, w v y ≤ D) (x : ZMod N → ℝ) :
    lpSize A p (centeredAction A w x) ≤ D * lpSize A p (lpCenter A x) := by
  apply le_trans _ (lp_schur hp w hw hs hd hD (lpCenter A x))
  apply lpSize_mono hp
  intro v hv
  apply le_trans _ (le_abs_self _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y hy
  rw [abs_mul,abs_of_nonneg (hw v hv y hy)]

def correction (s : Finset (ZMod N)) (d : ℝ) (x y : ZMod N) :=
  multiplicity s x y / d - edgeWeight s d x y

theorem correction_nonneg (hd : 0 < d) {x : ZMod N}
    (hx : x ∈ ordinarySet s) (y : ZMod N) : 0 ≤ correction s d x y := by
  apply sub_nonneg.mpr
  unfold edgeWeight
  split
  next hy =>
    obtain ⟨a,ha,he⟩ := mem_image.mp (trimmed_subset hx hy)
    have hp : 0 < ((crosses (link x) s).filter (fun p => p.2=y)).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
    exact div_le_div_of_nonneg_right (by unfold multiplicity;exact_mod_cast hp) hd.le
  unfold multiplicity
  positivity

theorem correction_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    correction s d x y = correction s d y x := by
  unfold correction
  rw [multiplicity_symm hx hy,edge_symm hx hy]

theorem RepCap.correction_sum (h : RepCap s B) {x : ZMod N}
    (hx : x ∈ ordinarySet s) (hd : 0 < d) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    ∑ y ∈ ordinarySet s, correction s d x y ≤ (V + 7*((B:ℝ)+2)+3)/d := by
  unfold correction
  rw [sum_sub_distrib,← sum_div,edge_sum hx,← sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [multiplicity_row s x,(abs_le.mp (h.graph_error hx hv)).1]

theorem row_decomposition (s : Finset (ZMod N)) (d : ℝ) (u : ZMod N → ℝ) :
    (fun x => rowCentered s u x/d) =
      fun x => centeredAction (ordinarySet s) (edgeWeight s d) u x +
        centeredAction (ordinarySet s) (correction s d) u x := by
  funext x
  rw [rowCentered_sum,sum_div]
  unfold centeredAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold correction
  ring

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)}

def insideWeight (s : Finset (ZMod N)) (x y : ZMod N) :=
  (((innerPairs x (available s)).filter (fun p => p.2 = y)).card:ℝ)

def pairCentered (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :=
  ∑ a ∈ innerPairs x (available s),
    if a.2 ∈ ordinarySet s then lpCenter (ordinarySet s) u a.2 else 0

theorem pairCentered_sum (s : Finset (ZMod N)) (u : ZMod N → ℝ) (x : ZMod N) :
    pairCentered s u x =
      ∑ y ∈ ordinarySet s, insideWeight s x y * lpCenter (ordinarySet s) u y := by
  let F := fun y : ZMod N => if y ∈ ordinarySet s then lpCenter (ordinarySet s) u y else 0
  have he : ∀ a ∈ innerPairs x (available s), a.2 ∈ univ := fun _ _ => mem_univ _
  change (∑ a ∈ innerPairs x (available s), F a.2) = _
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) he]
  have h : ∀ y, (∑ a ∈ (innerPairs x (available s)).filter (fun p => p.2=y), F a.2) =
      if y ∈ ordinarySet s then insideWeight s x y * lpCenter (ordinarySet s) u y else 0 := by
    intro y
    rw [sum_congr rfl (fun a ha => congrArg F (mem_filter.mp ha).2)]
    simp [F,insideWeight]
  simp only [h,← sum_filter]
  simp

theorem insideWeight_row (s : Finset (ZMod N)) (x : ZMod N) :
    ∑ y ∈ ordinarySet s, insideWeight s x y ≤ twiceD3 (link x) s := by
  have he : ∀ a ∈ innerPairs x (available s), a.2 ∈ univ := fun _ _ => mem_univ _
  have h := sum_fiberwise_of_maps_to (g := Prod.snd) he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [d3_count,← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

theorem insideWeight_symm {x y : ZMod N} (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    insideWeight s x y = insideWeight s y x := by
  let F := fun x y : ZMod N => (innerPairs x (available s)).filter (fun p => p.2 = y)
  have h : ∀ x ∈ ordinarySet s, ∀ y ∈ ordinarySet s, (F x y).card ≤ (F y x).card := by
    intro a ha b hb
    apply card_le_card_of_injOn (fun p => (p.1,a))
    · rintro ⟨z,t⟩ hp
      obtain ⟨hp',heq⟩ := mem_filter.mp hp
      change t = b at heq
      subst t
      obtain ⟨hl,hz,hq⟩ := mem_filter.mp hp'
      obtain ⟨_,hne,h0,hb0,hna,hba,hlink⟩ := mem_filter.mp hl
      have ha' := (mem_filter.mp ha).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hz,ha'⟩,rfl⟩
      refine mem_filter.mpr ⟨mem_univ _,hna,h0,available_ne_zero ha',hne,Ne.symm hba,?_⟩
      simp only [add_comm a b] at hlink ⊢
      tauto
    intro p hp q hq he
    have hfst := congrArg Prod.fst he
    exact Prod.ext hfst ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact congrArg Nat.cast (Nat.le_antisymm (h _ hx _ hy) (h _ hy _ hx))

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Mixing
noncomputable section
namespace Protected
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d p D γ : ℝ} {B : ℕ}

theorem pair_norm (hp : 1 ≤ p) (hD : 0 < D)
    (h : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ D) (u : ZMod N → ℝ) :
    lpSize (ordinarySet s) p (pairCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  have he : pairCentered s u = centeredAction (ordinarySet s) (insideWeight s) u :=
    funext (pairCentered_sum s u)
  rw [he]
  exact schur_center _ hp _ (fun _ _ _ _ => by unfold insideWeight;positivity)
    (fun _ hx _ hy => insideWeight_symm hx hy) hD
    (fun x hx => (insideWeight_row s x).trans (h x hx)) u

theorem row_norm (hp : 1 ≤ p) (hD : 0 < D)
    (h : ∀ x ∈ ordinarySet s, d2 (link x) s ≤ D) (u : ZMod N → ℝ) :
    lpSize (ordinarySet s) p (rowCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  have he : rowCentered s u = centeredAction (ordinarySet s) (multiplicity s) u :=
    funext (rowCentered_sum s u)
  rw [he]
  exact schur_center _ hp _ (fun _ _ _ _ => by unfold multiplicity;positivity)
    (fun _ hx _ hy => multiplicity_symm hx hy) hD
    (fun x hx => (multiplicity_row s x).trans (h x hx)) u

theorem RepCap.row_norm_mixed (h : RepCap s B) (hp : 1 ≤ p) (hd : 0 < d)
    {V : ℝ} (hv : 0 ≤ V) (hV : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (u : ZMod N → ℝ)
    (hg : lpSize (ordinarySet s) p (hostSum s (centeredGraph d (lpMean (ordinarySet s) u) u)) ≤
      γ * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u)) :
    lpSize (ordinarySet s) p (rowCentered s u) ≤
      (d*γ + V + 7*((B:ℝ)+2)+3) * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u) := by
  let A := ordinarySet s
  let R := V + 7*((B:ℝ)+2)+3
  have hc : 0 < R/d := by unfold R;positivity
  have he := schur_center A hp (correction s d)
    (fun _ hx y _ => correction_nonneg hd hx y)
    (fun _ hx _ hy => correction_symm hx hy)
    hc (fun x hx => h.correction_sum hx hd (hV x hx)) u
  have hb : lpSize A p (centeredAction A (edgeWeight s d) u) ≤ γ * lpSize A p (lpCenter A u) := by
    apply le_trans _ hg
    apply lpSize_mono hp
    intro x hx
    rw [centered_identity hx]
  have ht := (lpSize_add A hp (centeredAction A (edgeWeight s d) u)
    (centeredAction A (correction s d) u)).trans (add_le_add hb he)
  unfold A at ht
  rw [← row_decomposition] at ht
  have hf := mul_le_mul_of_nonneg_left ht hd.le
  rw [← lpSize_scale _ hp _ _ hd.le] at hf
  simp only [mul_div_cancel₀ _ hd.ne'] at hf
  apply hf.trans
  unfold R
  exact le_of_eq (by field_simp;ring)

end Protected
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [Fintype H] [DecidableEq H] {p : ℝ} {A : Finset H}

def freeze (A : Finset H) (x : H → ℝ) (v : H) := if v ∈ A then x v else 0

theorem freeze_size (ha : A.Nonempty) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize univ p (freeze A x) =
      ((A.card:ℝ)/(Fintype.card H:ℝ))^p⁻¹ * lpSize A p x := by
  have hpos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hp' : p ≠ 0 := by linarith
  have he : ∀ v, |freeze A x v|^p = if v ∈ A then |x v|^p else 0 := by
    intro v
    unfold freeze
    split <;> simp [hp']
  unfold lpSize
  simp only [card_univ,he,← sum_filter]
  rw [← mul_rpow (by positivity) (by positivity)]
  have h : univ.filter (fun v => v ∈ A) = A := by ext v;simp
  rw [h]
  congr 1
  rw [div_mul_div_comm,mul_comm (A.card:ℝ),← div_div]
  field_simp

theorem freeze_mono (A : Finset H) (hp : 1 ≤ p) (x : H → ℝ) :
    lpSize univ p (freeze A x) ≤ lpSize univ p x := by
  apply lpSize_mono hp
  intro v _
  unfold freeze
  split
  · exact le_rfl
  simp

theorem freeze_control (ha : A.Nonempty) (hp : 1 ≤ p) (x y : H → ℝ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : lpSize A p y ≤ D * lpSize A p (lpCenter A x)) :
    lpSize univ p (freeze A y) ≤ (2*D) * lpSize univ p x := by
  have he := lpSize_add A hp x (fun _ => -lpMean A x)
  rw [lpSize_constant ha hp,abs_neg] at he
  have ht : lpSize A p (lpCenter A x) ≤ 2 * lpSize A p x := by
    change lpSize A p (fun v => x v + -lpMean A x) ≤ _
    linarith [lpMean_le ha hp x]
  apply le_trans _ (mul_le_mul_of_nonneg_left (freeze_mono A hp x) (by positivity : 0 ≤ 2*D))
  rw [freeze_size ha hp,freeze_size ha hp]
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left ht hd))
    (by positivity : 0 ≤ ((A.card:ℝ)/(Fintype.card H:ℝ))^p⁻¹)).trans
  exact le_of_eq (by ring)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {D E p : ℝ}

def firstLead (s : Finset (ZMod N)) (u z : ZMod N → ℝ) (v : ZMod N) :=
  (2 / √(N:ℝ)) * freeze (ordinarySet s) z v -
    (1/(available s).card) * freeze (ordinarySet s) (rowCentered s u) v

def secondLead (s : Finset (ZMod N)) (u : ZMod N → ℝ) (v : ZMod N) :=
  -(√(N:ℝ)/((available s).card:ℝ)^2 * freeze (ordinarySet s) (pairCentered s u) v)

def growth (s : Finset (ZMod N)) (D E : ℝ) :=
  2 / √(N:ℝ) + (1/(available s).card)*(2*D) + (√(N:ℝ)/((available s).card:ℝ)^2)*(2*E)

theorem norm_neg (hp : 1 ≤ p) (u : ZMod N → ℝ) :
    lpSize univ p (fun v => -u v) ≤ lpSize univ p u := by
  apply lpSize_mono hp
  intro v _
  rw [abs_neg]

theorem lead_norm (ha : (ordinarySet s).Nonempty) (hp : 1 ≤ p)
    (hD : 0 ≤ D) (hE : 0 < E)
    (u z : ZMod N → ℝ)
    (hrow : lpSize (ordinarySet s) p (rowCentered s u) ≤
      D * lpSize (ordinarySet s) p (lpCenter (ordinarySet s) u))
    (hpair : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ E) :
    lpSize univ p (firstLead s u z) + lpSize univ p (secondLead s u) ≤
      growth s D E * (lpSize univ p u + lpSize univ p z) := by
  let A := ordinarySet s
  let r := 2 / √(N:ℝ)
  let α := 1/((available s).card:ℝ)
  let β := √(N:ℝ)/((available s).card:ℝ)^2
  have hr : 0 ≤ r := by unfold r;positivity
  have hα : 0 ≤ α := by unfold α;positivity
  have hβ : 0 ≤ β := by unfold β;positivity
  have hf : lpSize univ p (firstLead s u z) ≤
      r*lpSize univ p z + α*(2*D*lpSize univ p u) := by
    apply (lpSize_add univ hp (fun v => r*freeze A z v)
      (fun v => -(α*freeze A (rowCentered s u) v))).trans
    apply add_le_add
    · rw [lpSize_scale _ hp _ _ hr]
      exact mul_le_mul_of_nonneg_left (freeze_mono _ hp z) hr
    apply (norm_neg hp (fun v => α*freeze A (rowCentered s u) v)).trans
    rw [lpSize_scale _ hp _ _ hα]
    exact mul_le_mul_of_nonneg_left (freeze_control ha hp _ _ hD hrow) hα
  have hg : lpSize univ p (secondLead s u) ≤ β*(2*E*lpSize univ p u) := by
    apply (norm_neg hp (fun v => β*freeze A (pairCentered s u) v)).trans
    rw [lpSize_scale _ hp _ _ hβ]
    exact mul_le_mul_of_nonneg_left
      (freeze_control ha hp _ _ hE.le (pair_norm hp hE hpair u)) hβ
  apply (add_le_add hf hg).trans
  change _ ≤ (r + α*(2*D) + β*(2*E)) * _
  have hu := lpSize_nonneg univ p u
  have hz := lpSize_nonneg univ p z
  linarith [mul_nonneg hr hu,mul_nonneg (mul_nonneg hα hD) hz,mul_nonneg (mul_nonneg hβ hE.le) hz]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [Fintype H] {p : ℝ}

theorem gronwall (f g : ℕ → ℝ) (n : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ i < n, 0 ≤ g i)
    (h : ∀ j ≤ n, f j ≤ B + ∑ i ∈ range j, g i*f i) :
    f n ≤ B * exp (∑ i ∈ range n, g i) := by
  have he : ∀ j ≤ n, B + ∑ i ∈ range j, g i*f i ≤ B * exp (∑ i ∈ range j, g i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have hf := (h j (by omega)).trans hh
      rw [sum_range_succ,sum_range_succ,← add_assoc,exp_add,← mul_assoc]
      apply (add_le_add hh (mul_le_mul_of_nonneg_left hf (hg j hj))).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (g j)) (by positivity))
      exact le_of_eq (by ring)
  exact (h n le_rfl).trans (he n le_rfl)

theorem norm_sum_time (hp : 1 ≤ p) (f : ℕ → H → ℝ) (j : ℕ) :
    lpSize univ p (fun v => ∑ i ∈ range j, f i v) ≤ ∑ i ∈ range j, lpSize univ p (f i) := by
  induction j with
  | zero =>
    have h : 0 < p := by linarith
    simp [lpSize,h.ne']
  | succ j ih =>
    simp only [sum_range_succ]
    exact (lpSize_add univ hp _ _).trans (add_le_add ih le_rfl)

def source (x f : ℕ → H → ℝ) (j : ℕ) (v : H) := x j v - ∑ i ∈ range j, f i v

theorem norm_source (hp : 1 ≤ p) (x f : ℕ → H → ℝ) (j : ℕ) :
    lpSize univ p (x j) ≤ lpSize univ p (source x f j) + ∑ i ∈ range j, lpSize univ p (f i) := by
  have h := lpSize_add univ hp (source x f j) (fun v => ∑ i ∈ range j, f i v)
  simp only [source,sub_add_cancel] at h
  exact h.trans (add_le_add le_rfl (norm_sum_time hp f j))

theorem norm_gronwall (hp : 1 ≤ p) (x y f g : ℕ → H → ℝ) (n : ℕ) (r : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ i < n, 0 ≤ r i)
    (hs : ∀ j ≤ n, lpSize univ p (source x f j) + lpSize univ p (source y g j) ≤ B)
    (hl : ∀ i < n, lpSize univ p (f i) + lpSize univ p (g i) ≤
      r i * (lpSize univ p (x i) + lpSize univ p (y i))) :
    lpSize univ p (x n) + lpSize univ p (y n) ≤ B * exp (∑ i ∈ range n, r i) := by
  apply gronwall (fun i => lpSize univ p (x i) + lpSize univ p (y i)) r n hb hr
  intro j hj
  have hc := sum_le_sum (s := range j) (fun i hi =>
    hl i (lt_of_lt_of_le (mem_range.mp hi) hj))
  rw [sum_add_distrib] at hc
  linarith [norm_source hp x f j,norm_source hp y g j,hs j hj]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {d a δ : ℝ} {k q : ℕ}

structure DriftRows (s : Finset (ZMod N)) (k q : ℕ) (d a δ : ℝ) where
  nonempty : (ordinarySet s).Nonempty
  B : ℕ
  rep : RepCap s B
  V : ℝ
  positive : 0 ≤ V
  overlap : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V
  E : ℝ
  ep : 0 < E
  pair : ∀ x ∈ ordinarySet s, twiceD3 (link x) s ≤ E
  D : ℝ
  dp : 0 < D
  row : ∀ x ∈ ordinarySet s, d2 (link x) s ≤ D
  degree : 0 < d
  lower : 0 ≤ a
  L : ℝ
  upper : 0 ≤ L
  rows : ∀ i ∈ ordinarySet s, a ≤ graphDegree s i/d ∧ graphDegree s i/d ≤ L
  half : 0 < k
  levels : ℕ
  ξ : ℝ
  scale : 0 ≤ ξ
  small : (4*L)^q * δ^2 ≤ ξ^(q+2)
  max_input : 3*((ordinarySet s).card:ℝ)^(((q+2:ℕ):ℝ)⁻¹) ≤ 2^levels * ξ

namespace DriftRows
variable (R : DriftRows s k q d a δ)

def corrected := d*((2*R.L+R.levels)*R.ξ) + R.V + 7*((R.B:ℝ)+2)+3

theorem corrected_nonneg : 0 ≤ R.corrected := by
  have := R.degree
  have := R.positive
  have := R.upper
  have := R.scale
  unfold corrected
  positivity

theorem drift (u z : ZMod N → ℝ) (ok : Prop)
    (hg : ok → graphTrace s d (2*k) - a^(2*k) ≤ δ^(2*k))
    (r w : ℝ) (hr : growth s R.corrected R.E ≤ r) (hw : growth s R.D R.E ≤ r+w) :
    let p := ((q+2:ℕ):ℝ)
    lpSize univ p (firstLead s u z) + lpSize univ p (secondLead s u) ≤
      (r+w*mark (¬ok))*(lpSize univ p u + lpSize univ p z) := by
  intro p
  have hp : 1 ≤ p := by unfold p;exact_mod_cast (show 1 ≤ q+2 by omega)
  have hn := add_nonneg (lpSize_nonneg univ p u) (lpSize_nonneg univ p z)
  by_cases h : ok
  · have hs := centered_from_trace R.nonempty R.degree R.lower R.upper R.rows R.half
      (hg h) R.scale R.small R.levels R.max_input u
    have he := R.rep.row_norm_mixed hp R.degree R.positive R.overlap u hs
    simp only [mark,h,not_true_eq_false,ite_false,mul_zero,add_zero]
    exact (lead_norm R.nonempty hp R.corrected_nonneg R.ep u z he R.pair).trans
      (mul_le_mul_of_nonneg_right hr hn)
  simp only [mark,h,not_false_eq_true,ite_true,mul_one]
  exact (lead_norm R.nonempty hp R.dp.le R.ep u z (row_norm hp R.dp R.row u) R.pair).trans
    (mul_le_mul_of_nonneg_right hw hn)

end DriftRows
end Paths
end
end Response.SumFree
