module

public import Response.SumFree.Core.Drift
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def firstSeries (w : Stream (ZMod N)) (offset : ℕ) (u z : ℕ → ZMod N → ℝ) (i : ℕ) :=
  firstLead (w (offset+i)) (u i) (z i)

def secondSeries (w : Stream (ZMod N)) (offset : ℕ) (u : ℕ → ZMod N → ℝ) (i : ℕ) :=
  secondLead (w (offset+i)) (u i)

def interval (offset n : ℕ) := (range n).image (fun i => offset+i)

theorem trajectory_gronwall (w : Stream (ZMod N)) (offset n q : ℕ)
    (G : ℕ → Finset (ZMod N) → Prop) (d a δ : ℕ → ℝ) (k : ℕ → ℕ)
    (r ω : ℕ → ℝ) {B K : ℝ}
    (u z : ℕ → ZMod N → ℝ) (hb : 0 ≤ B) (hc : 0 ≤ K)
    (hrows : ∀ i < n, ∃ R : DriftRows (w (offset+i)) (k (offset+i)) q
        (d (offset+i)) (a (offset+i)) (δ (offset+i)),
      0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
      growth (w (offset+i)) R.corrected R.E ≤ r i ∧
      growth (w (offset+i)) R.D R.E ≤ r i + K*ω (offset+i))
    (hbad : spent G (traceTest d a δ k) (interval offset n) ω w ≤ 1)
    (hs : ∀ j ≤ n,
      lpSize univ ((q+2:ℕ):ℝ) (source u (firstSeries w offset u z) j) +
        lpSize univ ((q+2:ℕ):ℝ) (source z (secondSeries w offset u) j) ≤ B) :
    lpSize univ ((q+2:ℕ):ℝ) (u n) + lpSize univ ((q+2:ℕ):ℝ) (z n) ≤
      B * exp ((∑ i ∈ range n, r i) + K) := by
  let ok := fun i => pass G (traceTest d a δ k) (offset+i) w
  let f := fun i => r i + K*ω (offset+i)*mark (¬ok i)
  have hp : 1 ≤ ((q+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ q+2 by omega)
  have hn : ∀ i < n, 0 ≤ f i := by
    intro i hi
    obtain ⟨R,hr,hω,_⟩ := hrows i hi
    unfold f mark
    split <;> positivity
  have ht : (∑ i ∈ range n, f i) ≤ (∑ i ∈ range n, r i) + K := by
    unfold f
    rw [sum_add_distrib]
    unfold spent interval at hbad
    rw [sum_image (by intro i _ j _ h;exact Nat.add_left_cancel h)] at hbad
    have h := mul_le_mul_of_nonneg_left hbad hc
    rw [mul_one,mul_sum] at h
    apply add_le_add le_rfl
    simpa only [ok,mul_assoc] using h
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hb)
  apply norm_gronwall hp u z _ _ n f hb hn hs
  intro i hi
  obtain ⟨R,_,_,hr,hw⟩ := hrows i hi
  exact R.drift (u i) (z i) (ok i) (fun h => h.2) (r i) (K*ω (offset+i)) hr hw

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

abbrev Increment (H : Type) := ℕ → Finset H → Finset H → ℝ

def partialSum (z : Increment H) (i j : ℕ) (w : Stream H) :=
  ∑ l ∈ range j, z (i+l) (w l) (w (l+1))

def activeUntil (G : ℕ → Finset H → Prop) (i j : ℕ) (w : Stream H) :=
  ∀ l < j, G (i+l) (w l)

def reaches (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∃ j ≤ k, activeUntil G i j w ∧ b ≤ partialSum z i j w

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem reaches_succ (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (s : Finset H) (w : Stream H) :
    reaches G z (k+1) i b (prepend s w) ↔ b ≤ 0 ∨
      (G i s ∧ reaches G z k (i+1) (b-z i s (w 0)) w) := by
  have he : ∀ j, partialSum z i (j+1) (prepend s w) = z i s (w 0) + partialSum z (i+1) j w := by
    intro j
    rw [partialSum,sum_range_succ']
    simp [prepend,partialSum,add_assoc,add_comm 1]
    exact add_comm _ _
  constructor
  · rintro ⟨(_|j),hj,hg,hb⟩
    · left
      simpa [partialSum] using hb
    right
    refine ⟨hg 0 (by omega),j,by omega,?_,?_⟩
    · intro l hl
      simpa [prepend,add_assoc,add_comm 1 l] using hg (l+1) (by omega)
    rw [he] at hb
    linarith
  rintro (h|⟨hg,j,hj,ha,hb⟩)
  · exact ⟨0,by omega,by simp [activeUntil],by simpa [partialSum]⟩
  refine ⟨j+1,by omega,?_,?_⟩
  · rintro (_|l) hl
    · exact hg
    simpa [prepend,add_assoc,add_comm 1 l] using ha l (by omega)
  rw [he]
  linarith

theorem expect_reaches (G : ℕ → Finset H → Prop) (z : Increment H) (k i n : ℕ)
    (h : k ≤ n) (s : Finset H) (b : ℝ) :
    expect n s (fun w => mark (reaches G z k i b w)) = crossProb G z k i s b := by
  induction k generalizing i n s b with
  | zero =>
    simp only [reaches,Nat.le_zero,exists_eq_left,activeUntil,not_lt_zero,false_implies,
      implies_true,true_and,partialSum,range_zero,sum_empty,expect_const,crossProb]
    rfl
  | succ k ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [expect,crossProb]
    simp only [reaches_succ]
    by_cases hb : b ≤ 0
    · simp only [hb,true_or,ite_true,mark,expect_const,step_const]
    by_cases hg : G i s
    · simp only [hb,hg,false_or,true_and,ite_false,ite_true]
      congr 1
      funext t
      rw [← ih (i+1) n (by omega) t (b-z i s t)]
      cases n <;> simp [expect,prepend]
    simp only [hb,hg,false_or,false_and,ite_false,mark,expect_const,step_const]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def noise (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∃ j ≤ k, activeUntil G i j w ∧ b ≤ |partialSum (centered z) i j w|

def negate (z : Increment H) : Increment H := fun j s t => -z j s t

theorem negate_centered (z : Increment H) (j : ℕ) (s t : Finset H) :
    centered (negate z) j s t = -centered z j s t := by
  have h : step s (fun t => -z j s t) = -step s (z j s) := by
    simpa using step_scale (z j s) s (-1)
  unfold centered negate
  rw [h]
  ring

theorem noise_split (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) :
    mark (noise G z k i b w) ≤ mark (reaches G (centered z) k i b w) +
      mark (reaches G (centered (negate z)) k i b w) := by
  have h : noise G z k i b w →
      reaches G (centered z) k i b w ∨ reaches G (centered (negate z)) k i b w := by
    rintro ⟨j,hj,hg,hb⟩
    by_cases he : 0 ≤ partialSum (centered z) i j w
    · exact .inl ⟨j,hj,hg,by rwa [abs_of_nonneg he] at hb⟩
    rw [abs_of_neg (not_le.mp he)] at hb
    exact .inr ⟨j,hj,hg,by simpa only [partialSum,negate_centered,sum_neg_distrib] using hb⟩
  unfold mark
  split_ifs <;> norm_num
  tauto

structure NoiseBudget (G : ℕ → Finset H → Prop) (z : Increment H) (k i : ℕ)
    (V J : ℝ) : Prop where
  positive : 0 < J
  localBound : ∃ jump v : ℕ → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ l ∈ range k, v (i+l)) ≤ V ∧
    ∀ j, i ≤ j → j < i+k → ∀ s, G j s →
      available s ≠ ∅ ∧ jump j ≤ J ∧
      (∀ x ∈ available s, |z j s (insert x s)| ≤ jump j) ∧
      jump j * step s (fun t => |z j s t|) ≤ v j

theorem NoiseBudget.tail {G : ℕ → Finset H → Prop} {z : Increment H} {k i : ℕ}
    {V J : ℝ} (B : NoiseBudget G z k i V J) (n : ℕ) (h : k ≤ n) (s : Finset H) {b : ℝ}
    (hb : 0 < b) :
    expect n s (fun w => mark (noise G z k i b w)) ≤ 2*exp (-(b^2) / (4*V+2*b*(2*J))) := by
  obtain ⟨jump,v,hv,hV,hz⟩ := B.localBound
  apply (expect_mono n s (noise_split G z k i b)).trans
  have he := expect_linear n s (fun w => mark (reaches G (centered z) k i b w))
    (fun w => mark (reaches G (centered (negate z)) k i b w)) 1
  simp only [one_mul] at he
  rw [he,expect_reaches _ _ _ _ _ h,expect_reaches _ _ _ _ _ h,two_mul]
  apply add_le_add (centered_maximal G z jump v hv k i s b V J hb B.positive hV hz)
  apply centered_maximal G (negate z) jump v hv k i s b V J hb B.positive hV
  simpa only [negate,abs_neg] using hz

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real
noncomputable section
namespace Paths
variable {H I : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def quiet (G : ℕ → Finset H → Prop) (S : Finset I) (f : I → Increment H) (k i : ℕ) (b : ℝ)
    (w : Stream H) := ∀ x ∈ S, ¬noise G (f x) k i b w

theorem noise_union {G : ℕ → Finset H → Prop} (S : Finset I) {f : I → Increment H}
    {k i : ℕ} {V J : ℝ} (B : ∀ x ∈ S, NoiseBudget G (f x) k i V J)
    (n : ℕ) (h : k ≤ n) (s : Finset H) {b : ℝ} (hb : 0 < b) :
    expect n s (fun w => mark (¬quiet G S f k i b w)) ≤
      (S.card:ℝ) * (2*exp (-(b^2) / (4*V+2*b*(2*J)))) := by
  have he : ∀ w, mark (¬quiet G S f k i b w) ≤ ∑ x ∈ S, mark (noise G (f x) k i b w) := by
    intro w
    have hn : ∀ x ∈ S, 0 ≤ mark (noise G (f x) k i b w) := by
      intro x _
      unfold mark
      split <;> norm_num
    by_cases hq : quiet G S f k i b w
    · simp [mark,hq]
    have hh := hq
    unfold quiet at hh
    push Not at hh
    obtain ⟨x,hx,ha⟩ := hh
    apply le_trans _ (single_le_sum hn hx)
    simp [mark,hq,ha]
  apply (expect_mono n s he).trans
  rw [expect_sum]
  apply (sum_le_sum (s := S) (fun x hx => (B x hx).tail n h s hb)).trans
  rw [sum_const,nsmul_eq_mul]

def accumulated (f : I → Increment H) (w : Stream H) (offset : ℕ) (init : I → ℝ)
    (j : ℕ) (x : I) :=
  init x + ∑ l ∈ range j, f x (offset+l) (w (offset+l)) (w (offset+l+1))

omit [AddCommGroup H] [Fintype H] [DecidableEq H] in
theorem partial_difference (f : Increment H) (w : Stream H) (offset j : ℕ) :
    (∑ l ∈ range j, f (offset+l) (w (offset+l)) (w (offset+l+1))) =
      partialSum f 0 (offset+j) w - partialSum f 0 offset w := by
  simp only [partialSum,zero_add,sum_range_add,add_sub_cancel_left]

theorem accumulated_error {G : ℕ → Finset H → Prop} {w : Stream H}
    {f : I → Increment H} {S : Finset I} {b : ℝ} {k : ℕ}
    (hq : quiet G S f k 0 b w) {offset j : ℕ} (hj : offset+j ≤ k)
    (ha : activeUntil G 0 (offset+j) w) (init : I → ℝ)
    (lead : ℕ → I → ℝ) (err : ℕ → ℝ) (x : I) (hx : x ∈ S)
    (hl : ∀ l < j, |step (w (offset+l)) (f x (offset+l) (w (offset+l))) - lead l x| ≤ err l) :
    |accumulated f w offset init j x - ∑ l ∈ range j, lead l x| ≤
      |init x| + 2*b + ∑ l ∈ range j, err l := by
  have hn : ∀ u ≤ offset+j, |partialSum (centered (f x)) 0 u w| < b := by
    intro u hu
    exact lt_of_not_ge (fun hh => hq x hx ⟨u,hu.trans hj,fun l h => ha l (h.trans_le hu),hh⟩)
  let F := fun l => step (w (offset+l)) (f x (offset+l) (w (offset+l))) - lead l x
  have he : accumulated f w offset init j x - ∑ l ∈ range j, lead l x =
      init x + (partialSum (centered (f x)) 0 (offset+j) w -
        partialSum (centered (f x)) 0 offset w) + ∑ l ∈ range j, F l := by
    rw [← partial_difference]
    simp only [F,centered,accumulated,sum_sub_distrib]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun l h => hl l (mem_range.mp h))))
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hn _ le_rfl).le (hn offset (by omega)).le)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s t : Finset (ZMod N)}

abbrev Field (N : ℕ) := ℕ → Finset (ZMod N) → ZMod N → ℝ

def uRow : Field N := fun j s x =>
  √(N:ℝ) * d2 (link x) s / (available s).card - 3*(j:ℝ)/√(N:ℝ)

def zRow : Field N := fun _ s x =>
  (N:ℝ)*(twiceD3 (link x) s / 2) / ((available s).card:ℝ)^2 - 3/2

def ordinaryJump (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => if x ∈ ordinarySet s ∧ x ∉ t ∧ -x ∉ t then X (j+1) t x - X j s x else 0

def copies (X : Field N) (w : Stream (ZMod N)) (offset : ℕ) :=
  accumulated (ordinaryJump X) w offset (freeze (ordinarySet (w offset)) (X offset (w offset)))

theorem ordinary_anti (h : s ⊆ t) : ordinarySet t ⊆ ordinarySet s := by
  intro x hx
  obtain ⟨ha,hn,ho⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨available_anti h ha,hn,fun hv => ho (h hv)⟩

theorem copies_agree (X : Field N) (w : Stream (ZMod N)) (offset j : ℕ)
    (hw : ∀ i < j, w (offset+i) ⊆ w (offset+i+1)) (x : ZMod N)
    (hx : x ∈ ordinarySet (w (offset+j))) :
    copies X w offset j x = X (offset+j) (w (offset+j)) x := by
  induction j with
  | zero => simp [copies,accumulated,freeze,show x ∈ ordinarySet (w offset) by simpa using hx]
  | succ j ih =>
    rw [← Nat.add_assoc] at hx ⊢
    have he : x ∈ ordinarySet (w (offset+j)) := ordinary_anti (hw j (by omega)) hx
    have hh := ih (fun i hi => hw i (by omega)) he
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hx
    have ha' := (mem_available.mp ha).1
    have hj : ordinaryJump X x (offset+j) (w (offset+j)) (w (offset+j+1)) =
        X (offset+j+1) (w (offset+j+1)) x - X (offset+j) (w (offset+j)) x := by
      simp [ordinaryJump,he,ha',hn]
    unfold copies accumulated at hh ⊢
    rw [sum_range_succ,← add_assoc,hh,hj]
    ring

theorem row_eq {x y : ZMod N → ℝ} (h : ∀ v ∈ ordinarySet s, x v = y v) :
    rowCentered s x = rowCentered s y ∧ pairCentered s x = pairCentered s y := by
  have he : lpMean (ordinarySet s) x = lpMean (ordinarySet s) y := by
    rw [lpMean,lpMean,sum_congr rfl h]
  have hc : ∀ v ∈ ordinarySet s, lpCenter (ordinarySet s) x v = lpCenter (ordinarySet s) y v :=
    fun v hv => by rw [lpCenter,lpCenter,he,h v hv]
  constructor
  · funext v
    rw [rowCentered_sum,rowCentered_sum]
    exact sum_congr rfl (fun i hi => by rw [hc i hi])
  funext v
  rw [pairCentered_sum,pairCentered_sum]
  exact sum_congr rfl (fun i hi => by rw [hc i hi])

theorem series_eq (w : Stream (ZMod N)) (offset j : ℕ)
    (hw : ∀ i < j, w (offset+i) ⊆ w (offset+i+1)) :
    let a := offset+j
    let s := w a
    firstSeries w offset (copies uRow w offset) (copies zRow w offset) j =
      firstLead s (uRow a s) (zRow a s) ∧
    secondSeries w offset (copies uRow w offset) j = secondLead s (uRow a s) := by
  intro a s
  have he := row_eq (copies_agree uRow w offset j hw)
  have hz : freeze (ordinarySet s) (copies zRow w offset j) =
      freeze (ordinarySet s) (zRow a s) := by
    funext v
    unfold freeze
    split
    next h => exact copies_agree zRow w offset j hw v h
    exact rfl
  constructor
  · funext v
    unfold firstSeries firstLead
    rw [he.1,hz]
  funext v
  unfold secondSeries secondLead
  rw [he.2]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {w : Stream (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {p b I : ℝ} {offset n k : ℕ}

theorem restart_source (X : Field N) (lead : ℕ → ZMod N → ℝ)
    (hp : 1 ≤ p) (hb : 0 ≤ b) (hi : 0 ≤ I) (hk : offset+n ≤ k)
    (hq : quiet G univ (ordinaryJump X) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hI : ∀ x ∈ ordinarySet (w offset), |X offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ x, |step (w (offset+l)) (ordinaryJump X x (offset+l) (w (offset+l))) -
      lead l x| ≤ err l) (j : ℕ) (hj : j ≤ n) :
    lpSize univ p (source (copies X w offset) lead j) ≤ I+2*b+∑ l ∈ range n, err l := by
  let init := freeze (ordinarySet (w offset)) (X offset (w offset))
  have hf : ∀ x, |init x| ≤ I := by
    intro x
    unfold init freeze
    split
    next h => exact hI x h
    simpa
  have ht : ∑ l ∈ range j, err l ≤ ∑ l ∈ range n, err l :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun l h _ => he l (mem_range.mp h))
  let B := I+2*b+∑ l ∈ range n, err l
  have hB : 0 ≤ B := add_nonneg (by positivity)
    (sum_nonneg (fun l h => he l (mem_range.mp h)))
  apply le_trans (b := lpSize (univ : Finset (ZMod N)) p (fun _ => B))
  · apply lpSize_mono hp
    intro x _
    rw [abs_of_nonneg hB]
    have h := accumulated_error hq (offset := offset) (j := j) (by omega)
      (fun l h => ha l (by omega)) init lead err x (mem_univ x)
      (fun l h => hl l (by omega) x)
    exact h.trans (add_le_add (add_le_add (hf x) le_rfl) ht)
  rw [lpSize_constant univ_nonempty hp,abs_of_nonneg hB]

def LocalErrors (s : Finset (ZMod N)) (i : ℕ) (e : ℝ) :=
  ∀ x, |step s (ordinaryJump uRow x i s) - firstLead s (uRow i s) (zRow i s) x| ≤ e ∧
       |step s (ordinaryJump zRow x i s) - secondLead s (uRow i s) x| ≤ e

theorem sources (hp : 1 ≤ p) (hb : 0 ≤ b) (hi : 0 ≤ I) (hk : offset+n ≤ k)
    (hu : quiet G univ (ordinaryJump uRow) k 0 b w)
    (hz : quiet G univ (ordinaryJump zRow) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hw : ∀ l < n, w (offset+l) ⊆ w (offset+l+1))
    (hI : ∀ x ∈ ordinarySet (w offset), |uRow offset (w offset) x| ≤ I ∧
      |zRow offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (j : ℕ) (hj : j ≤ n) :
    let u := copies uRow w offset
    let z := copies zRow w offset
    lpSize univ p (source u (firstSeries w offset u z) j) +
      lpSize univ p (source z (secondSeries w offset u) j) ≤ 2*(I+2*b+∑ l ∈ range n, err l) := by
  intro u z
  have hg : ∀ l < n, G (offset+l) (w (offset+l)) := by
    intro l h
    simpa using ha (offset+l) (by omega)
  rw [two_mul]
  apply add_le_add
  · apply restart_source uRow _ hp hb hi hk hu ha (fun _ h => (hI _ h).1) err he _ j hj
    intro l h x
    unfold u z
    rw [(series_eq w offset l (fun a ha => hw a (by omega))).1]
    exact (hl l h _ (hg l h) x).1
  apply restart_source zRow _ hp hb hi hk hz ha (fun _ h => (hI _ h).2) err he _ j hj
  intro l h x
  unfold u
  rw [(series_eq w offset l (fun a ha => hw a (by omega))).2]
  exact (hl l h _ (hg l h) x).2

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {w : Stream (ZMod N)} {G : ℕ → Finset (ZMod N) → Prop}
  {p b I : ℝ} {offset n k : ℕ}

def limitError (N q n : ℕ) (I b K : ℝ) (r err : ℕ → ℝ) :=
  (N:ℝ)^(((q+2:ℕ):ℝ)⁻¹) * (2*(I+2*b+∑ i ∈ range n, err i)) * exp ((∑ i ∈ range n, r i) + K)

def ordinaryTight (i : ℕ) (s : Finset (ZMod N)) (B : ℝ) :=
  ∀ x ∈ ordinarySet s, |uRow i s x| + |zRow i s x| ≤ B

theorem coordinate_bound (hp : 1 ≤ p) (f : ZMod N → ℝ) (x : ZMod N) :
    |f x| ≤ (N:ℝ)^p⁻¹ * lpSize univ p f := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold lpSize
  rw [card_univ,ZMod.card,← mul_rpow hN.le (by positivity),mul_div_cancel₀ _ hN.ne']
  have hh := rpow_le_rpow (by positivity : 0 ≤ |f x|^p)
    (single_le_sum (f := fun w => |f w|^p) (fun _ _ => by positivity) (mem_univ x))
    (by positivity : 0 ≤ p⁻¹)
  rwa [rpow_rpow_inv (abs_nonneg _) (by linarith : p ≠ 0)] at hh

theorem ordinary_estimate (q : ℕ) (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω : ℕ → ℝ) {K : ℝ}
    (hb : 0 ≤ b) (hi : 0 ≤ I) (hc : 0 ≤ K) (hk : offset+n ≤ k)
    (hu : quiet G univ (ordinaryJump uRow) k 0 b w)
    (hz : quiet G univ (ordinaryJump zRow) k 0 b w)
    (ha : activeUntil G 0 (offset+n) w)
    (hw : ∀ l < n, w (offset+l) ⊆ w (offset+l+1))
    (hI : ∀ x ∈ ordinarySet (w offset), |uRow offset (w offset) x| ≤ I ∧
      |zRow offset (w offset) x| ≤ I)
    (err : ℕ → ℝ) (he : ∀ l < n, 0 ≤ err l)
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (hbad : spent G (traceTest d a δ h) (interval offset n) ω w ≤ 1) :
    ordinaryTight (offset+n) (w (offset+n)) (limitError N q n I b K r err) := by
  let p := ((q+2:ℕ):ℝ)
  have hp : 1 ≤ p := by unfold p;exact_mod_cast (show 1 ≤ q+2 by omega)
  have hB : 0 ≤ 2*(I+2*b+∑ l ∈ range n, err l) := mul_nonneg (by norm_num)
    (add_nonneg (by positivity) (sum_nonneg (fun l h => he l (mem_range.mp h))))
  have hs := sources hp hb hi hk hu hz ha hw hI err he hl
  have ht := trajectory_gronwall w offset n q G d a δ h r ω (copies uRow w offset)
    (copies zRow w offset) hB hc (fun i h => hrows i h _ (by simpa using ha (offset+i) (by omega)))
      hbad hs
  intro x hx
  rw [← copies_agree uRow w offset n hw x hx,← copies_agree zRow w offset n hw x hx]
  apply (add_le_add (coordinate_bound hp _ _) (coordinate_bound hp _ _)).trans
  rw [← mul_add]
  unfold limitError
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H]

theorem expect_supported (n : ℕ) (s : Finset H) {f g : Stream H → ℝ}
    (h : ∀ w, w 0 = s → (∀ i, w i ⊆ w (i+1)) → f w ≤ g w) :
    expect n s f ≤ expect n s g := by
  induction n generalizing s f g with
  | zero => exact h _ rfl (fun _ => Subset.rfl)
  | succ n ih =>
    have he : ∀ t, s ⊆ t → expect n t (fun w => f (prepend s w)) ≤
        expect n t (fun w => g (prepend s w)) := by
      intro t ht
      apply ih
      intro w hw hm
      apply h _ rfl
      rintro (_|i)
      · change s ⊆ w 0
        rwa [hw]
      exact hm i
    simp only [expect]
    by_cases hq : available s = ∅
    · simpa [step,hq] using he s Subset.rfl
    exact step_mono hq (fun x _ => he _ (subset_insert _ _))

omit [AddCommGroup H] [DecidableEq H] [Fintype H] in
theorem spent_mono {G A : ℕ → Finset H → Prop} {w : Stream H} {offset j n : ℕ}
    {ω : ℕ → ℝ} (hw : ∀ i < n, 0 ≤ ω (offset+i)) (hj : j ≤ n) :
    spent G A (interval offset j) ω w ≤ spent G A (interval offset n) ω w := by
  apply sum_le_sum_of_subset_of_nonneg (image_mono (fun i => offset+i) (range_mono hj))
  intro i hi _
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact mul_nonneg (hw u (mem_range.mp hu)) (by unfold mark;split <;> norm_num)

theorem expect_mark_union (n : ℕ) (s : Finset H) {F A B C : Stream H → Prop}
    (h : ∀ w, w 0 = s → (∀ i, w i ⊆ w (i+1)) → F w → A w ∨ B w ∨ C w) :
    expect n s (fun w => mark (F w)) ≤ expect n s (fun w => mark (A w)) +
      expect n s (fun w => mark (B w)) + expect n s (fun w => mark (C w)) := by
  have he : ∀ a b, expect n s (fun w => a w + b w) = expect n s a + expect n s b :=
    fun a b => by simpa using expect_linear n s a b 1
  rw [← he,← he]
  apply expect_supported
  intro w hs hm
  have ht := h w hs hm
  unfold mark
  split_ifs <;> norm_num
  tauto

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

def escapes (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (I b K : ℝ) (r err : ℕ → ℝ) (w : Stream (ZMod N)) : Prop :=
  ordinaryTight offset (w offset) I ∧
    ∃ j ≤ n, activeUntil G 0 (offset+j) w ∧
      ¬ ordinaryTight (offset+j) (w (offset+j)) (limitError N q j I b K r err)

theorem ordinary_maximal (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω err e : ℕ → ℝ) {K I b V J : ℝ}
    (hb : 0 < b) (hi : 0 ≤ I) (hc : 0 ≤ K)
    (hu : ∀ x, NoiseBudget G (ordinaryJump uRow x) (offset+n) 0 V J)
    (hz : ∀ x, NoiseBudget G (ordinaryJump zRow x) (offset+n) 0 V J)
    (he : ∀ l < n, 0 ≤ err l) (hw : ∀ l < n, 0 ≤ ω (offset+l))
    (hl : ∀ l < n, ∀ s, G (offset+l) s → LocalErrors s (offset+l) (err l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (B : ∀ j ∈ interval offset n, Moment G j (h j) (d j) (a j) (δ j))
    (ht : ∀ j, ∀ hj : j ∈ interval offset n,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect (offset+n) ∅ (fun w => mark (escapes G offset n q I b K r err w)) ≤
      4*N*exp (-(b^2)/(4*V+2*b*(2*J))) + ∑ j ∈ interval offset n, ω j * e j := by
  have hm : ∀ j ∈ interval offset n, j ≤ offset+n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact Nat.add_le_add_left (mem_range.mp hi).le _
  have hω : ∀ j ∈ interval offset n, 0 ≤ ω j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hw i (mem_range.mp hi)
  have h₁ := noise_union univ (fun x _ => hu x) (offset+n) le_rfl ∅ hb
  have h₂ := noise_union univ (fun x _ => hz x) (offset+n) le_rfl ∅ hb
  have h₃ := weighted_trace G (offset+n) (interval offset n) ω d a δ h hm hω B e ht
  apply le_trans _ ((add_le_add (add_le_add h₁ h₂) h₃).trans (by
    rw [card_univ,ZMod.card]
    exact le_of_eq (by ring)))
  apply expect_mark_union
  intro w _ hmono hf
  by_contra! hn
  obtain ⟨hu',hz',hbad⟩ := hn
  obtain ⟨hI,j,hj,ha,hfail⟩ := hf
  apply hfail
  refine ordinary_estimate q d a δ h r ω hb.le hi hc (Nat.add_le_add_left hj _) hu' hz' ha
    (fun l _ => hmono (offset+l)) ?_ err
    (fun l hl => he l (hl.trans_le hj)) (fun l hh => hl l (hh.trans_le hj))
    (fun i hh => hrows i (hh.trans_le hj)) ((spent_mono hw hj).trans hbad)
  intro x hx
  have hsum := hI x hx
  constructor <;> linarith [abs_nonneg (uRow offset (w offset) x),abs_nonneg (zRow offset (w offset) x)]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

def rawJump (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => X (j+1) t x - X j s x

def pause (X : Field N) (x : ZMod N) : Increment (ZMod N) :=
  fun j s t => ordinaryJump X x j s t - rawJump X x j s t

def missed (s : Finset (ZMod N)) (x : ZMod N) :=
  (innerPairs x (available s)).filter (fun p => Conflict s p.1 p.2)

def common (s : Finset (ZMod N)) (x : ZMod N) :=
  ∑ p ∈ innerPairs x (available s),
    ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card

def defect (s : Finset (ZMod N)) (j : ℕ) (y : ZMod N) :=
  √(N:ℝ) * (meanHazard s - hazard s {y}) +
    freeze (ordinarySet s) (lpCenter (ordinarySet s) (uRow j s)) y

theorem pause_step (X : Field N) (j : ℕ) :
    step s (ordinaryJump X x j s) = step s (rawJump X x j s) + step s (pause X x j s) := by
  unfold pause
  rw [step_sub]
  ring

theorem birth_sum (x : ZMod N) (s : Finset (ZMod N)) :
    ∑ p ∈ link x, birth p.1 p.2 s = twiceD3 (link x) s - (missed s x).card := by
  let U := innerPairs x (available s)
  let P := fun p : ZMod N × ZMod N => Conflict s p.1 p.2
  have he : ∀ p ∈ link x, birth p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p then 1 else 0 := by
    intro p hp
    have hne := (mem_filter.mp hp).2.1.symm
    simp [birth,indicator,hne,P]
  rw [sum_congr rfl he,sum_boole,d3_count]
  have hf : (link x).filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s ∧ ¬P p) =
      U.filter (fun p => ¬P p) := by
    ext p
    simp [U,innerPairs,and_assoc]
  rw [hf,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s := U) P)

theorem crossing_sum (x : ZMod N) (s : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ link x, crossing p.1 p.2 s * f p.2 =
      ∑ p ∈ crosses (link x) s, f p.2 := by
  simp only [crossing,indicator,ite_mul,one_mul,zero_mul,← sum_filter,crosses]

theorem inside_sum (x : ZMod N) (s : Finset (ZMod N)) (f : ZMod N → ZMod N → ℝ) :
    ∑ p ∈ link x, inside p.1 p.2 s * f p.1 p.2 =
      ∑ p ∈ innerPairs x (available s), f p.1 p.2 := by
  simp only [inside,indicator,ite_mul,one_mul,zero_mul,← sum_filter,innerPairs]

theorem pair_swap (x : ZMod N) (Q : Finset (ZMod N)) (f : ZMod N → ℝ) :
    ∑ p ∈ innerPairs x Q, f p.1 = ∑ p ∈ innerPairs x Q, f p.2 := by
  have hs : ∀ p ∈ innerPairs x Q, p.swap ∈ innerPairs x Q := by
    rintro ⟨a,b⟩ h
    simp only [innerPairs,link,mem_filter,mem_univ,true_and,Prod.swap_prod_mk,add_comm b a,
      ne_comm (a := b) (b := a)] at h ⊢
    tauto
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) hs hs
    (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun _ _ => rfl)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

theorem raw_u (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :
    step s (rawJump uRow x j s) =
      √(N:ℝ)*(step s (ratio (d2 (link x)) 1) - ratio (d2 (link x)) 1 s) - 3/√(N:ℝ) := by
  let f := ratio (d2 (link x)) 1
  have he : rawJump uRow x j s = fun t => √(N:ℝ)*f t - (√(N:ℝ)*f s + 3/√(N:ℝ)) := by
    funext t
    unfold f rawJump uRow ratio
    push_cast
    ring
  rw [he,step_sub,step_const,step_scale]
  unfold f
  ring

theorem raw_z (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :
    step s (rawJump zRow x j s) =
      (N:ℝ)/2*(step s (ratio (twiceD3 (link x)) 2) - ratio (twiceD3 (link x)) 2 s) := by
  let f := ratio (twiceD3 (link x)) 2
  have he : rawJump zRow x j s = fun t => (N:ℝ)/2*f t - (N:ℝ)/2*f s := by
    funext t
    unfold f rawJump zRow ratio
    ring
  rw [he,step_sub,step_const,step_scale]
  unfold f
  ring

theorem hazard_pair_sum (x : ZMod N) (s : Finset (ZMod N)) :
    ∑ p ∈ innerPairs x (available s), (2*meanHazard s - hazard s {p.1,p.2}) =
      2*(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) + common s x := by
  have he : ∀ p : ZMod N × ZMod N, 2*meanHazard s - hazard s {p.1,p.2} =
      (meanHazard s - hazard s {p.1}) + (meanHazard s - hazard s {p.2}) +
      ((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card := by
    intro p
    rw [pair_hazard]
    ring
  simp only [he,sum_add_distrib]
  rw [pair_swap x (available s) (fun v => meanHazard s - hazard s {v}),two_mul,common]

def uRemainder (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :=
  √(N:ℝ)*(step s (quotientError (d2 (link x)) 1 s) -
    (missed s x).card / ((available s).card:ℝ)^2) +
  (∑ p ∈ crosses (link x) s, defect s j p.2) / (available s).card +
  step s (pause uRow x j s)

def zRemainder (j : ℕ) (s : Finset (ZMod N)) (x : ZMod N) :=
  (N:ℝ)/2*(step s (quotientError (twiceD3 (link x)) 2 s) +
    common s x / ((available s).card:ℝ)^2) +
  √(N:ℝ)*(∑ p ∈ innerPairs x (available s), defect s j p.2) / ((available s).card:ℝ)^2 +
  step s (pause zRow x j s)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

theorem u_drift (j : ℕ) (hx : x ∈ ordinarySet s) :
    step s (ordinaryJump uRow x j s) - firstLead s (uRow j s) (zRow j s) x =
      uRemainder j s x := by
  have hq := ne_empty_iff_nonempty.mpr (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  have hd : ∑ p ∈ crosses (link x) s, defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ crosses (link x) s, (meanHazard s - hazard s {p.2})) +
        rowCentered s (uRow j s) x := by
    simp only [defect,sum_add_distrib,← mul_sum,rowCentered,freeze]
  rw [pause_step,raw_u,ratio_d2 _ hq,birth_sum,
    crossing_sum x s (fun y => meanHazard s - hazard s {y}),uRemainder,hd]
  simp only [firstLead,freeze,hx,ite_true,zRow]
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he : (2:ℝ)/√(N:ℝ) * ((N:ℝ)*(twiceD3 (link x) s / 2) / ((available s).card:ℝ)^2 - 3/2) =
      √(N:ℝ)*twiceD3 (link x) s / ((available s).card:ℝ)^2 - 3/√(N:ℝ) := by
    have hz : (N:ℝ)/√(N:ℝ) = √(N:ℝ) := by
      rw [div_eq_iff (by positivity),← sq,sq_sqrt hn.le]
    linear_combination (twiceD3 (link x) s / ((available s).card:ℝ)^2) * hz
  rw [he]
  ring

theorem z_drift (j : ℕ) (hx : x ∈ ordinarySet s) :
    step s (ordinaryJump zRow x j s) - secondLead s (uRow j s) x =
      zRemainder j s x := by
  have hq := ne_empty_iff_nonempty.mpr (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  have hd : ∑ p ∈ innerPairs x (available s), defect s j p.2 =
      √(N:ℝ)*(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) +
        pairCentered s (uRow j s) x := by
    simp only [defect,sum_add_distrib,← mul_sum,pairCentered,freeze]
  rw [pause_step,raw_z,ratio_d3 _ hq,
    inside_sum x s (fun y z => 2*meanHazard s - hazard s {y,z}),hazard_pair_sum,zRemainder,hd]
  simp only [secondLead,freeze,hx,ite_true]
  have he := sq_sqrt (by positivity : 0 ≤ (N:ℝ))
  linear_combination
    (-(∑ p ∈ innerPairs x (available s), (meanHazard s - hazard s {p.2})) /
      ((available s).card:ℝ)^2) * he

theorem local_of_remainders (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ ordinarySet s, |uRemainder j s x| ≤ e ∧ |zRemainder j s x| ≤ e) :
    LocalErrors s j e := by
  intro x
  by_cases hx : x ∈ ordinarySet s
  · rw [u_drift j hx,z_drift j hx]
    exact h x hx
  have hz : ∀ X : Field N, ordinaryJump X x j s = fun _ => 0 := by
    intro X
    funext t
    simp [ordinaryJump,hx]
  rw [hz,hz,step_const]
  simp [firstLead,secondLead,freeze,hx,he]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ}

theorem danger_degree (hx : x ∈ available s) :
    (danger s {x}).card = 1 + (neighbors s x).card := by
  have he : danger s {x} = insert x (neighbors s x) := by
    ext y
    rw [danger,mem_filter,mem_insert,neighbors,mem_filter]
    simp only [mem_singleton,exists_eq_left,
      Conflict,add_comm y x]
    by_cases h : y=x
    · subst y
      simp [hx]
    simp only [h,Ne.symm h,false_or]
    tauto
  rw [he,card_insert_of_notMem,add_comm]
  simp [neighbors]

theorem danger_arith (s : Finset (ZMod N)) (x : ZMod N) :
    danger s {x} ⊆ arith s x ∪ extras s x := by
  intro y hy
  obtain ⟨h,z,hz,hc⟩ := mem_filter.mp hy
  have he := mem_singleton.mp hz
  subst z
  simp only [mem_union,mem_arith,extras,mem_insert,mem_filter,h,true_and]
  unfold Conflict at hc
  rw [add_comm y x,eq_comm (a := x) (b := y)] at hc
  tauto

theorem danger_count (h : RepCap s B) (hx : x ∈ ordinarySet s) {V : ℝ}
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    |((danger s {x}).card:ℝ) - d2 (link x) s| ≤ V + 7*((B:ℝ)+2)+7 := by
  have h₁ : ((arith s x).card:ℝ) ≤ (danger s {x}).card :=
    by exact_mod_cast card_le_card (band_lower s x)
  have h₂ : ((danger s {x}).card:ℝ) ≤ ((arith s x).card:ℝ) + 4 := by
    exact_mod_cast (card_le_card (danger_arith s x)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (extras_card s x) _))
  have hv' := (show 0 ≤ V from le_trans (by positivity) hv)
  rw [abs_le]
  constructor
  · linarith [h.arith_count (mem_filter.mp hx).2.1 hv,Nat.cast_nonneg (α := ℝ) B]
  linarith [h.trim_loss hx,graph_upper hx,Nat.cast_nonneg (α := ℝ) B]

theorem hazard_sum (s : Finset (ZMod N)) :
    ∑ y ∈ available s, hazard s {y} = (available s).card * meanHazard s := by
  by_cases h : available s = ∅
  · simp [h]
  have hq : ((available s).card:ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp h)
  have he : ∀ y ∈ available s, hazard s {y} =
      (1+((neighbors s y).card:ℝ)) / (available s).card := by
    intro y hy
    simp [hazard,danger_degree hy]
  rw [sum_congr rfl he,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,meanHazard]
  field_simp

theorem defect_sum (ha : (ordinarySet s).Nonempty) (j : ℕ) :
    ∑ y ∈ available s, defect s j y = 0 := by
  have he : (available s).filter (fun y => y ∈ ordinarySet s) = ordinarySet s := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  simp only [defect,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    hazard_sum,sub_self,mul_zero,zero_add,freeze,← sum_filter,he,Mixing.center_zero ha]

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

theorem hazard_cap (h : DegreeCap δ s) (hx : x ∈ available s) :
    0 ≤ hazard s {x} ∧ hazard s {x} ≤ δ := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h.1)
  refine ⟨by unfold hazard;positivity,?_⟩
  unfold hazard
  apply (div_le_iff₀ hq).mpr
  rw [danger_degree hx]
  push_cast
  exact h.2 x hx

theorem mean_cap (h : DegreeCap δ s) : 0 ≤ meanHazard s ∧ meanHazard s ≤ δ := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h.1)
  refine ⟨by unfold meanHazard;positivity,?_⟩
  have he := sum_le_sum (s := available s) (fun x hx => (hazard_cap h hx).2)
  rw [hazard_sum,sum_const,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he hq

theorem exceptional_defect (h : DegreeCap δ s) (j : ℕ)
    (hx : x ∈ available s) (hn : x ∉ ordinarySet s) : |defect s j x| ≤ √(N:ℝ)*δ := by
  have ha := hazard_cap h hx
  have hb := mean_cap h
  simp only [defect,freeze,hn,ite_false,add_zero,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def anchor (s : Finset (ZMod N)) (j : ℕ) :=
  √(N:ℝ)*meanHazard s - 3*(j:ℝ)/√(N:ℝ) - lpMean (ordinarySet s) (uRow j s)

def tolerance (s : Finset (ZMod N)) (B : ℕ) (V : ℝ) :=
  √(N:ℝ) * (V + 7*((B:ℝ)+2)+7) / (available s).card

theorem defect_anchor (h : RepCap s B) (hx : x ∈ ordinarySet s)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) (j : ℕ) :
    |anchor s j - defect s j x| ≤ tolerance s B V := by
  have he : anchor s j - defect s j x =
      √(N:ℝ) * (((danger s {x}).card:ℝ) - d2 (link x) s) / (available s).card := by
    simp only [anchor,defect,freeze,hx,ite_true,lpCenter,uRow,hazard]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (available s).card)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (danger_count h hx hv) (sqrt_nonneg _)) (by positivity)

def exceptionPrice (s : Finset (ZMod N)) (δ : ℝ) :=
  (((available s \ ordinarySet s).card:ℝ) * (√(N:ℝ)*δ)) / (ordinarySet s).card

theorem anchor_bound (h : RepCap s B) (hd : DegreeCap δ s) (ha : (ordinarySet s).Nonempty)
    (hv : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) (j : ℕ) :
    |anchor s j| ≤ tolerance s B V + exceptionPrice s δ := by
  let A := ordinarySet s
  let R := available s \ A
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hh : (∑ x ∈ R, defect s j x) + (∑ x ∈ A, defect s j x) = 0 :=
    (sum_sdiff (filter_subset _ _)).trans (defect_sum ha j)
  have hr : |∑ x ∈ R, defect s j x| ≤ (R.card:ℝ)*(√(N:ℝ)*δ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := R) (fun x hx =>
      exceptional_defect hd j (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)).trans
    rw [sum_const,nsmul_eq_mul]
  have ht : |∑ x ∈ A, (anchor s j - defect s j x)| ≤ (A.card:ℝ)*tolerance s B V := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s := A) (fun x hx => defect_anchor h hx (hv x hx) j)).trans
    rw [sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (A.card:ℝ) * (_ + (R.card:ℝ)*(√(N:ℝ)*δ) / (A.card:ℝ))
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← abs_of_pos hp,← abs_mul]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  rw [abs_of_pos hp]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).2,(abs_le.mp ht).1],
    by linarith [(abs_le.mp hr).1,(abs_le.mp ht).2]⟩

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

def ordinaryPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  2*tolerance s B V + exceptionPrice s δ

theorem defect_bound (h : RepCap s B) (hd : DegreeCap δ s)
    (hv : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V)
    (j : ℕ) (hx : x ∈ ordinarySet s) :
    |defect s j x| ≤ ordinaryPrice s B V δ := by
  have ha := anchor_bound h hd ⟨x,hx⟩ hv j
  have hb := defect_anchor h hx (hv _ hx) j
  unfold ordinaryPrice
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem defect_total {ι : Type} (T : Finset ι) (f : ι → ZMod N)
    (hf : ∀ i ∈ T, f i ∈ available s) {e : ℝ} (he : 0 ≤ e)
    (hd : DegreeCap δ s) (j : ℕ)
    (h : ∀ x ∈ ordinarySet s, |defect s j x| ≤ e) {C : ℝ}
    (hc : ((T.filter (fun i => f i ∉ ordinarySet s)).card:ℝ) ≤ C) :
    |∑ i ∈ T, defect s j (f i)| ≤ (T.card:ℝ)*e + C*(√(N:ℝ)*δ) := by
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have ht : ∀ i ∈ T, |defect s j (f i)| ≤
      e + if f i ∉ ordinarySet s then √(N:ℝ)*δ else 0 := by
    intro i hi
    split
    next hn => exact le_add_of_nonneg_of_le he (exceptional_defect hd j (hf i hi) hn)
    next hn => rw [add_zero];exact h _ (not_not.mp hn)
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))

theorem crossing_exceptions (h : RepCap s B) (hx : x ∈ ordinarySet s)
    (hv : ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V) :
    (((crosses (link x) s).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      V + 7*((B:ℝ)+2)+3 := by
  let T := crosses (link x) s
  let P := fun p : ZMod N × ZMod N => p.2 ∈ ordinarySet s
  have hs : trimmed s x ⊆ (T.filter P).image Prod.snd := by
    intro y hy
    obtain ⟨p,hp,he⟩ := mem_image.mp (trimmed_subset hx hy)
    have hm : y ∈ ordinarySet s := (mem_inter.mp (mem_erase.mp hy).2).2
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by unfold P;rw [he];exact hm⟩,he⟩
  have he : graphDegree s x ≤ ((T.filter P).card:ℝ) := by
    rw [graph_degree hx]
    exact_mod_cast (card_le_card hs).trans card_image_le
  have hc : ((T.filter P).card:ℝ) + (T.filter (fun p => ¬P p)).card = d2 (link x) s := by
    rw [d2_count,← Nat.cast_add,card_filter_add_card_filter_not]
  change ((T.filter (fun p => ¬P p)).card:ℝ) ≤ _
  linarith [(abs_le.mp (h.graph_error hx hv)).1]

theorem inner_exceptions (x : ZMod N) (s : Finset (ZMod N)) :
    (((innerPairs x (available s)).filter (fun p => p.2 ∉ ordinarySet s)).card:ℝ) ≤
      (oppositePairs x s).card + (6:ℝ) := by
  have h : (innerPairs x (available s)).filter (fun p => p.2 ∉ ordinarySet s) ⊆
      (badFirst x s).image Prod.swap := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨reverse_inside ha,hb⟩,Prod.swap_swap p⟩
  exact_mod_cast (card_le_card h).trans (card_image_le.trans (bad_first_count x s))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ} {δ V : ℝ}

def roots2 (x : ZMod N) := univ.filter (fun y => (2:ZMod N)*y = x)

theorem roots2_card (x : ZMod N) : (roots2 x).card ≤ 2 := by
  simpa [roots2] using congruence_count 2 (by decide) x

theorem reverse_count (hx : x ≠ 0) (Q : Finset (ZMod N)) :
    ((innerPairs x Q).filter (fun p => -p.1=p.2)).card ≤ 4 := by
  have hs : (innerPairs x Q).filter (fun p => -p.1=p.2) ⊆
      (roots2 x ∪ roots2 (-x)).image (fun y => (y,-y)) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    change -a=b at he
    subst b
    obtain ⟨hl,_⟩ := mem_filter.mp hp'
    obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
    change a + -a = x ∨ a + x = -a ∨ -a + x = a at hh
    refine mem_image.mpr ⟨a,?_,rfl⟩
    simp only [mem_union,roots2,mem_filter,mem_univ,true_and,two_mul]
    rcases hh with hh|hh|hh
    · exact False.elim (hx (by simpa using hh.symm))
    · right
      calc
        _ = a + (-(a+x)) := by rw [hh,neg_neg]
        _ = _ := by abel
    left
    calc
      _ = a + (-a+x) := by rw [hh]
      _ = _ := by abel
  exact (card_le_card hs).trans (card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (roots2_card x) (roots2_card (-x)))))

theorem common_bound (h : RepCap s B) (hd : DegreeCap δ s) (hx : x ≠ 0) :
    |common s x| ≤ twiceD3 (link x) s * ((16*((B:ℝ)+2)+8)/(available s).card) + 4*δ := by
  let T := innerPairs x (available s)
  let A := (16*((B:ℝ)+2)+8)/((available s).card:ℝ)
  have hδ := (mean_cap hd).1.trans (mean_cap hd).2
  have hh : ∀ p ∈ T,
      |((danger s {p.1} ∩ danger s {p.2}).card:ℝ) / (available s).card| ≤
        A + if -p.1 = p.2 then δ else 0 := by
    intro p hp
    rw [abs_of_nonneg (by positivity)]
    split
    · apply le_add_of_nonneg_of_le (by unfold A;positivity)
      have he := (hazard_cap hd (mem_filter.mp hp).2.1).2
      apply le_trans _ he
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)
    next hn =>
      rw [add_zero]
      obtain ⟨hl,_⟩ := mem_filter.mp hp
      have hne := (mem_filter.mp hl).2.1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h.danger_inter hne hn
  unfold common
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,d3_count]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast reverse_count hx (available s)) hδ)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {δ : ℝ}

theorem abs_average (f : Finset (ZMod N) → ℝ) (s : Finset (ZMod N)) :
    |step s f| ≤ step s (fun t => |f t|) := by
  unfold step
  split
  · exact le_rfl
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (available s).card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem pause_bound (X : Field N) (j : ℕ) (hx : x ∈ ordinarySet s) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y ∈ available s, |rawJump X x j s (insert y s)| ≤ C) :
    |step s (pause X x j s)| ≤ 2*C/(available s).card := by
  have hq := ne_empty_iff_nonempty.mpr (show (available s).Nonempty from
    ⟨x,(mem_filter.mp hx).1⟩)
  let F := fun y : ZMod N => if y ∈ ({x,-x} : Finset (ZMod N)) then C else 0
  have he : ∀ y ∈ available s, |pause X x j s (insert y s)| ≤ F y := by
    intro y hy
    unfold F
    split
    next hm =>
      have hh : ¬(x ∈ ordinarySet s ∧ x ∉ insert y s ∧ -x ∉ insert y s) := by
        intro hh
        rcases mem_insert.mp hm with hm|hm
        · exact hh.2.1 (by simp [hm])
        exact hh.2.2 (by simp [mem_singleton.mp hm])
      unfold pause
      have hz : ordinaryJump X x j s (insert y s) = 0 := by simp only [ordinaryJump,hh,ite_false]
      rw [hz,zero_sub,abs_neg]
      exact h _ hy
    next hm =>
      have hn : x ∉ insert y s ∧ -x ∉ insert y s := by
        obtain ⟨ha,_,ho⟩ := mem_filter.mp hx
        have hh := (mem_available.mp ha).1
        simp only [mem_insert,mem_singleton,not_or] at hm
        simp [hh,ho,Ne.symm hm.1,Ne.symm hm.2]
      simp [pause,ordinaryJump,hx,hn.1,hn.2,rawJump]
  apply (abs_average _ _).trans
  simp only [step,hq,ite_false]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum he).trans
  unfold F
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ht : ((available s).filter (fun y => y ∈ ({x,-x} : Finset (ZMod N)))).card ≤ 2 := by
    apply (card_le_card (show _ ⊆ ({x,-x} : Finset (ZMod N)) from
      fun _ hy => (mem_filter.mp hy).2)).trans
    simpa using card_insert_le x ({-x} : Finset (ZMod N))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc

def taylorPrice (X : Finset (ZMod N) → ℝ) (m : ℕ) (s : Finset (ZMod N)) (δ A : ℝ) :=
  12*δ*(A / ((available s).card:ℝ)^m + |X s / ((available s).card:ℝ)^m| * δ)

theorem taylor_bound (X : Finset (ZMod N) → ℝ) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) {A : ℝ}
    (ha : step s (fun t => |X t - X s|) ≤ A) :
    |step s (quotientError X m s)| ≤ taylorPrice X m s δ A := by
  have hn := (mean_cap hd).1.trans (mean_cap hd).2
  let q := ((available s).card:ℝ)^m
  let f := fun t => |X t-X s|/q + |X s/q| * δ
  have h : ∀ x ∈ available s, |quotientError X m s (insert x s)| ≤ 12*δ*f (insert x s) := by
    intro x hx
    have he := quotient_error_bound X m hm s hd hδ hx
    have hq : 0 ≤ q := by unfold q;positivity
    dsimp only at he
    rw [abs_div,abs_of_nonneg hq] at he
    exact he
  apply (abs_average _ _).trans
  apply (step_mono (g := fun t => 12*δ*f t) hd.1 h).trans
  rw [step_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold f
  rw [step_add,step_const,step_div]
  exact add_le_add (div_le_div_of_nonneg_right ha (by unfold q;positivity)) le_rfl

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {δ : ℝ}

theorem crossing_variation (hd : DegreeCap δ s) (a b : ZMod N) :
    step s (fun t => |crossing a b t - crossing a b s|) ≤
      inside a b s / (available s).card + δ * crossing a b s := by
  by_cases h : a ∈ s ∧ b ∈ available s
  · have hc : crossing a b s = 1 := by simp [crossing,indicator,h]
    have hb : birth a b s = 0 := by
      have he : a ∉ available s := fun hh => (mem_available.mp hh).1 h.1
      simp [birth,indicator,he]
    have he : (fun t => |crossing a b t - crossing a b s|) =
        fun t => 1 - crossing a b t := by
      funext t
      rw [hc]
      unfold crossing indicator
      split <;> norm_num
    rw [he,step_sub,step_const,crossing_step _ _ hd.1,hb,hc]
    have hn : 0 ≤ inside a b s / ((available s).card:ℝ) := by
      unfold inside indicator
      split <;> positivity
    rw [zero_div]
    linarith [(hazard_cap hd h.2).2]
  have hc : crossing a b s = 0 := by simp only [crossing,indicator,h,ite_false]
  have he : (fun t => |crossing a b t - crossing a b s|) = crossing a b := by
    funext t
    rw [hc]
    unfold crossing indicator
    split <;> norm_num
  rw [he,crossing_step _ _ hd.1,hc,mul_zero,zero_mul,zero_add,add_zero]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold birth inside indicator
  split_ifs <;> norm_num
  tauto

theorem inside_variation (hd : DegreeCap δ s) (a b : ZMod N) :
    step s (fun t => |inside a b t - inside a b s|) ≤ (2*δ) * inside a b s := by
  have he : ∀ x ∈ available s, |inside a b (insert x s) - inside a b s| ≤
      inside a b s - inside a b (insert x s) := by
    intro x _
    have ht : a ∈ available (insert x s) ∧ b ∈ available (insert x s) →
        a ∈ available s ∧ b ∈ available s :=
      fun hh => ⟨available_anti (subset_insert _ _) hh.1,available_anti (subset_insert _ _) hh.2⟩
    unfold inside indicator
    split_ifs <;> norm_num
    tauto
  apply (step_mono (g := fun t => inside a b s - inside a b t) hd.1 he).trans
  rw [step_sub,step_const,inside_step _ _ hd.1]
  by_cases h : a ∈ available s ∧ b ∈ available s
  · have hc : inside a b s = 1 := by simp [inside,indicator,h]
    rw [hc,pair_hazard]
    have hn : 0 ≤ ((danger s {a} ∩ danger s {b}).card:ℝ) / (available s).card := by positivity
    linarith [(hazard_cap hd h.1).2,(hazard_cap hd h.2).2]
  simp only [inside,indicator,h,ite_false,zero_mul,mul_zero,sub_zero,le_refl]

theorem row_variation (hd : DegreeCap δ s) (x : ZMod N) :
    step s (fun t => |d2 (link x) t - d2 (link x) s|) ≤
      twiceD3 (link x) s / (available s).card + δ*d2 (link x) s := by
  unfold d2 twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ link x, |crossing p.1 p.2 t - crossing p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum (link x) (fun p t => |crossing p.1 p.2 t - crossing p.1 p.2 s|),
      sum_div,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun p _ => crossing_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem pair_variation (hd : DegreeCap δ s) (x : ZMod N) :
    step s (fun t => |twiceD3 (link x) t - twiceD3 (link x) s|) ≤
      (2*δ)*twiceD3 (link x) s := by
  unfold twiceD3
  apply (step_mono (g := fun t =>
    ∑ p ∈ link x, |inside p.1 p.2 t - inside p.1 p.2 s|) hd.1 ?_).trans
  · rw [step_sum (link x) (fun p t => |inside p.1 p.2 t - inside p.1 p.2 s|),mul_sum]
    exact sum_le_sum (fun p _ => inside_variation hd _ _)
  intro y _
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {δ : ℝ}

theorem row_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ d2 (link x) s := by
  rw [d2_count];positivity

theorem pair_pos (s : Finset (ZMod N)) (x : ZMod N) : 0 ≤ twiceD3 (link x) s := by
  rw [d3_count];positivity

theorem row_jump_up (s : Finset (ZMod N)) (x y : ZMod N) :
    d2 (link x) (insert y s) ≤ d2 (link x) s + 3 := by
  have h : crosses (link x) (insert y s) ⊆ crosses (link x) s ∪
      ((link x).filter (fun p => p.1 = y)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    rcases mem_insert.mp ha with ha|ha
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,ha,available_anti (subset_insert _ _) hb⟩)
  rw [d2_count,d2_count]
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (link_fiber (x := x) (y := y)) _))

theorem pair_jump_up (s : Finset (ZMod N)) (x y : ZMod N) :
    twiceD3 (link x) (insert y s) ≤ twiceD3 (link x) s := by
  rw [d3_count,d3_count]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hl,available_anti (subset_insert _ _) ha,available_anti (subset_insert _ _) hb⟩

theorem surviving_half (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    {y : ZMod N} (hy : y ∈ available s) :
    0 < ((available s).card:ℝ) ∧
    ((available s).card:ℝ)/2 ≤ (available (insert y s)).card := by
  have hq : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hd.1)
  have he := (deletion_bound s hd hy).2.trans hδ
  unfold deletion at he
  rw [div_le_iff₀ hq] at he
  exact ⟨hq,by linarith⟩

def rawUCap (s : Finset (ZMod N)) (x : ZMod N) :=
  √(N:ℝ)*(3*d2 (link x) s + 6)/(available s).card + 3/√(N:ℝ)

def rawZCap (s : Finset (ZMod N)) (x : ZMod N) :=
  (5*(N:ℝ)/2)*twiceD3 (link x) s/((available s).card:ℝ)^2

theorem raw_u_cap (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    (j : ℕ) (x : ZMod N) {y : ZMod N} (hy : y ∈ available s) :
    |rawJump uRow x j s (insert y s)| ≤ rawUCap s x := by
  obtain ⟨hq,ht⟩ := surviving_half hd hδ hy
  have hn := row_pos s x
  have hn' := row_pos (insert y s) x
  have he : rawJump uRow x j s (insert y s) =
      √(N:ℝ)*d2 (link x) (insert y s)/(available (insert y s)).card -
      √(N:ℝ)*d2 (link x) s/(available s).card - 3/√(N:ℝ) := by
    unfold rawJump uRow
    push_cast
    ring
  rw [he]
  apply (abs_sub _ _).trans
  unfold rawUCap
  apply add_le_add _ (abs_of_nonneg (by positivity)).le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  apply (add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (row_jump_up s x y)
    (sqrt_nonneg (N:ℝ))) (by positivity) ht) le_rfl).trans
  exact le_of_eq (by ring)

theorem raw_z_cap (hd : DegreeCap δ s) (hδ : δ ≤ 1/2)
    (j : ℕ) (x : ZMod N) {y : ZMod N} (hy : y ∈ available s) :
    |rawJump zRow x j s (insert y s)| ≤ rawZCap s x := by
  obtain ⟨hq,ht⟩ := surviving_half hd hδ hy
  have hn := pair_pos s x
  have hn' := pair_pos (insert y s) x
  unfold rawJump zRow rawZCap
  rw [sub_sub_sub_cancel_right]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  apply (add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pair_jump_up s x y) (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg (α := ℝ) N)) (by positivity) hh) le_rfl).trans
  exact le_of_eq (by ring)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ}

def uTaylor (s : Finset (ZMod N)) (δ : ℝ) (x : ZMod N) :=
  taylorPrice (d2 (link x)) 1 s δ
    (twiceD3 (link x) s / (available s).card + δ*d2 (link x) s)

def zTaylor (s : Finset (ZMod N)) (δ : ℝ) (x : ZMod N) :=
  taylorPrice (twiceD3 (link x)) 2 s δ ((2*δ)*twiceD3 (link x) s)

def uPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) (x : ZMod N) :=
  √(N:ℝ)*(uTaylor s δ x + (missed s x).card/((available s).card:ℝ)^2) +
    (d2 (link x) s * ordinaryPrice s B V δ + (V+7*((B:ℝ)+2)+3)*(√(N:ℝ)*δ)) /
      (available s).card + 2*rawUCap s x / (available s).card

def zPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) (x : ZMod N) :=
  (N:ℝ)/2*(zTaylor s δ x + (twiceD3 (link x) s * ((16*((B:ℝ)+2)+8)/(available s).card) +
    4*δ)/((available s).card:ℝ)^2) +
    √(N:ℝ)*(twiceD3 (link x) s * ordinaryPrice s B V δ + ((oppositePairs x s).card+6)*(√(N:ℝ)*δ)) /
      ((available s).card:ℝ)^2 + 2*rawZCap s x / (available s).card

structure LocalRows (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) : Prop where
  rep : RepCap s B
  degree : DegreeCap δ s
  half : δ ≤ 1/2
  overlap : ∀ x ∈ ordinarySet s, ((plusRow s x ∩ minusRow s x).card:ℝ) ≤ V

namespace LocalRows
variable (R : LocalRows s B V δ)

include R in
theorem price_pos (ha : (ordinarySet s).Nonempty) : 0 ≤ ordinaryPrice s B V δ := by
  obtain ⟨x,hx⟩ := ha
  exact (abs_nonneg _).trans (defect_bound R.rep R.degree R.overlap 0 hx)

include R in
theorem u_bound (j : ℕ) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |uRemainder j s x| ≤ uPrice s B V δ x := by
  have hn := row_pos s x
  have he := defect_total (crosses (link x) s) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (R.price_pos ⟨x,hx⟩) R.degree j
    (fun _ h => defect_bound R.rep R.degree R.overlap j h)
    (crossing_exceptions R.rep hx (R.overlap x hx))
  rw [← d2_count] at he
  have hp := pause_bound uRow j hx (by unfold rawUCap;positivity : 0 ≤ rawUCap s x)
    (fun _ h => raw_u_cap R.degree R.half j x h)
  have ht := taylor_bound _ 1 (.inl rfl) R.degree R.half (row_variation R.degree x)
  unfold uRemainder uPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ)
    (available s).card)]
  apply add_le_add _ (div_le_div_of_nonneg_right he (by positivity))
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (abs_sub _ _).trans (add_le_add ht (abs_of_nonneg (by positivity)).le)

include R in
theorem z_bound (j : ℕ) {x : ZMod N} (hx : x ∈ ordinarySet s) :
    |zRemainder j s x| ≤ zPrice s B V δ x := by
  have hn := pair_pos s x
  have he := defect_total (innerPairs x (available s)) Prod.snd
    (fun _ h => (mem_filter.mp h).2.2) (R.price_pos ⟨x,hx⟩) R.degree j
    (fun _ h => defect_bound R.rep R.degree R.overlap j h)
    (inner_exceptions x s)
  rw [← d3_count] at he
  have hp := pause_bound zRow j hx (by unfold rawZCap;positivity : 0 ≤ rawZCap s x)
    (fun _ h => raw_z_cap R.degree R.half j x h)
  have ht := taylor_bound _ 2 (.inr rfl) R.degree R.half (pair_variation R.degree x)
  have hc := common_bound R.rep R.degree (available_ne_zero (mem_filter.mp hx).1)
  unfold zRemainder zPrice
  apply (abs_add_le _ _).trans
  apply add_le_add _ hp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/2),abs_div,
    abs_of_nonneg (sq_nonneg ((available s).card:ℝ)),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply add_le_add _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sqrt_nonneg _)) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg ((available s).card:ℝ))]
  exact add_le_add ht (div_le_div_of_nonneg_right hc (by positivity))

include R in
theorem errors (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ x ∈ ordinarySet s, uPrice s B V δ x ≤ e ∧ zPrice s B V δ x ≤ e) :
    LocalErrors s j e := by
  apply local_of_remainders j he
  exact fun x hx => ⟨(R.u_bound j hx).trans (h x hx).1,(R.z_bound j hx).trans (h x hx).2⟩

end LocalRows
end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {B : ℕ} {δ V : ℝ}

def logRow (j : ℕ) (s : Finset (ZMod N)) :=
  log ((available s).card:ℝ) - log N + 3*(j:ℝ)^2/(2*N)

def logJump (j : ℕ) (s t : Finset (ZMod N)) := logRow (j+1) t - logRow j s

def logPrice (s : Finset (ZMod N)) (B : ℕ) (V δ : ℝ) :=
  2*δ^2 + (tolerance s B V + exceptionPrice s δ)/√(N:ℝ) + 3/(2*N)

theorem logJump_eq (j : ℕ) (s : Finset (ZMod N)) :
    logJump j s = fun t => logChange s t + (3*(j:ℝ)/N + 3/(2*N)) := by
  funext t
  unfold logJump logRow logChange
  push_cast
  ring

theorem LocalRows.log_bound (R : LocalRows s B V δ) (ha : (ordinarySet s).Nonempty) (j : ℕ) :
    |step s (logJump j s) + lpMean (ordinarySet s) (uRow j s) / √(N:ℝ)| ≤ logPrice s B V δ := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have ht : (3*(j:ℝ)/√(N:ℝ))/√(N:ℝ) = 3*(j:ℝ)/N := by
    rw [div_div,← sq,sq_sqrt hN.le]
  have he : step s (logJump j s) + lpMean (ordinarySet s) (uRow j s) / √(N:ℝ) =
      (step s (logChange s) + meanHazard s) - anchor s j / √(N:ℝ) + 3/(2*N) := by
    rw [logJump_eq,step_add,step_const,anchor,sub_div,sub_div,mul_div_cancel_left₀ _ (by positivity),ht]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_of_nonneg (by positivity)).le
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact add_le_add (log_drift s R.degree R.half)
    (div_le_div_of_nonneg_right (anchor_bound R.rep R.degree ha R.overlap j) (sqrt_nonneg _))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

theorem link_swap {p : ZMod N × ZMod N} (h : p ∈ link x) : p.swap ∈ link x := by
  have hi : p ∈ innerPairs x univ := mem_filter.mpr ⟨h,mem_univ _,mem_univ _⟩
  exact (mem_filter.mp (reverse_inside hi)).1

theorem link_snd (x y : ZMod N) :
    ((link x).filter (fun p => p.2=y)).card ≤ 3 := by
  have h : (link x).filter (fun p => p.2=y) ⊆
      ((link x).filter (fun p => p.1=y)).image Prod.swap := by
    intro p hp
    obtain ⟨hl,he⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨link_swap hl,he⟩,Prod.swap_swap p⟩
  exact (card_le_card h).trans (card_image_le.trans (link_fiber x y))

theorem fiber_loss (x : ZMod N) (T : Finset (ZMod N)) (f : ZMod N × ZMod N → ZMod N)
    (h : ∀ y, ((link x).filter (fun p => f p=y)).card ≤ 3) :
    ((link x).filter (fun p => f p ∈ T)).card ≤ 3*T.card := by
  let F := fun y => (link x).filter (fun p => f p=y)
  have he : (link x).filter (fun p => f p ∈ T) ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨hl,ht⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨f p,ht,mem_filter.mpr ⟨hl,rfl⟩⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := T) (fun y _ => h y)).trans
  rw [sum_const,smul_eq_mul,mul_comm]

theorem lost {a : ZMod N} (ha : a ∈ available s) (hy : y ∈ available s)
    (h : a ∉ available (insert y s)) : a ∈ danger s {y} := by
  have he := (survive_iff (F := {a}) (singleton_subset_iff.mpr ha) hy).not.mp
    (show ¬({a} : Finset _) ⊆ available (insert y s) by simpa only [singleton_subset_iff])
  obtain ⟨_,z,hz,hc⟩ := mem_filter.mp (not_not.mp he)
  have he' := mem_singleton.mp hz
  subst z
  refine mem_filter.mpr ⟨ha,y,mem_singleton_self _,?_⟩
  unfold Conflict at hc ⊢
  rw [add_comm y a,eq_comm (a := a) (b := y)] at hc
  tauto

theorem cross_danger {p : ZMod N × ZMod N} (h : p ∈ crosses (link x) s) :
    p.2 ∈ danger s {x} := by
  obtain ⟨hl,ha,hb⟩ := mem_filter.mp h
  obtain ⟨_,_,_,_,_,_,hc⟩ := mem_filter.mp hl
  apply band_lower s x
  apply mem_arith.mpr
  refine ⟨hb,?_⟩
  rcases hc with hc|hc|hc
  · right;left;rw [← hc,add_sub_cancel_right];exact ha
  · right;right;rw [← hc,add_sub_cancel_right];exact ha
  left;rw [add_comm,hc];exact ha

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

def fall (B : ℕ) := 3*(16*((B:ℝ)+2)+8)

theorem row_fall (h : RepCap s B) (hy : y ∈ available s) (hne : x ≠ y) (ho : -x ≠ y) :
    |d2 (link x) (insert y s) - d2 (link x) s| ≤ fall B := by
  let T := danger s {x} ∩ danger s {y}
  have hs : crosses (link x) s ⊆ crosses (link x) (insert y s) ∪
      ((link x).filter (fun p => p.2 ∈ T)) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases hh : p.2 ∈ available (insert y s)
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,mem_insert_of_mem ha,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hl,mem_inter.mpr ⟨cross_danger hp,lost hb hy hh⟩⟩)
  have he : d2 (link x) s ≤ d2 (link x) (insert y s) + fall B := by
    rw [d2_count,d2_count,fall]
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((fiber_loss x T Prod.snd (link_snd x)).trans
        (Nat.mul_le_mul_left _ (h.danger_inter hne ho))) _))
  rw [abs_le]
  refine ⟨by linarith,?_⟩
  unfold fall
  linarith [row_jump_up s x y,Nat.cast_nonneg (α := ℝ) B]

theorem pair_fall (hd : DegreeCap δ s) (hy : y ∈ available s) (x : ZMod N) :
    |twiceD3 (link x) (insert y s) - twiceD3 (link x) s| ≤ 6*δ*(available s).card := by
  let T := danger s {y}
  let f := fun g : ZMod N × ZMod N → ZMod N => (link x).filter (fun p => g p ∈ T)
  have hs : innerPairs x (available s) ⊆
      innerPairs x (available (insert y s)) ∪ (f Prod.fst ∪ f Prod.snd) := by
    intro p hp
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp hp
    by_cases ha' : p.1 ∈ available (insert y s)
    · by_cases hb' : p.2 ∈ available (insert y s)
      · exact mem_union_left _ (mem_filter.mpr ⟨hl,ha',hb'⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl,lost hb hy hb'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl,lost ha hy ha'⟩))
  have he : twiceD3 (link x) s ≤ twiceD3 (link x) (insert y s) + 6*(T.card:ℝ) := by
    rw [d3_count,d3_count]
    have hc : (f Prod.fst ∪ f Prod.snd).card ≤ 6*T.card := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add (fiber_loss x T Prod.fst (link_fiber x))
        (fiber_loss x T Prod.snd (link_snd x))).trans (by omega)
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))
  have hh : (T.card:ℝ) ≤ δ*(available s).card := by
    unfold T
    rw [danger_degree hy]
    push_cast
    exact hd.2 y hy
  rw [abs_of_nonpos (sub_nonpos.mpr (pair_jump_up s x y))]
  linarith

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ : ℝ}

theorem quotient_jump (X : Finset (ZMod N) → ℝ) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s) :
    |ratio X m (insert y s) - ratio X m s| ≤
      8*(|X (insert y s) - X s| + |X s| * δ) / ((available s).card:ℝ)^m := by
  let t := insert y s
  let q := ((available s).card:ℝ)^m
  let A := (X t-X s)/q
  let C := X s/q
  let E := quotientError X m s t
  obtain ⟨hz,hz'⟩ := deletion_bound s hd hy
  have hn := hz.trans hz'
  have hq : 0 ≤ q := by unfold q;positivity
  have hu : |E| ≤ 12*δ*(|A| + |C| * δ) := quotient_error_bound X m hm s hd hδ hy
  have hh : |(m:ℝ)*C*deletion s t| ≤ 2*|C| * δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg hz]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ 2 by omega))
      (abs_nonneg _)) hz' hz (by positivity)
  have he : ratio X m (insert y s) - ratio X m s = E + (A+(m:ℝ)*C*deletion s t) := by
    unfold E A C q t quotientError ratio
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add hu ((abs_add_le _ _).trans (add_le_add le_rfl hh))).trans
  have ht : 12*δ*(|A| + |C| * δ) ≤ 6*(|A| + |C| * δ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_trans (b := 8*(|A| + |C| * δ))
  · linarith [abs_nonneg A]
  unfold A C t
  rw [abs_div,abs_div,abs_of_nonneg hq]
  unfold q
  exact le_of_eq (by ring)

def firstPrice (s : Finset (ZMod N)) (x : ZMod N) (δ A : ℝ) :=
  √(N:ℝ)*(8*(A+d2 (link x) s*δ)/((available s).card:ℝ)^1) + 3/√(N:ℝ)

def secondPrice (s : Finset (ZMod N)) (x : ZMod N) (δ A : ℝ) :=
  (N:ℝ)/2*(8*(A+twiceD3 (link x) s*δ)/((available s).card:ℝ)^2)

theorem first_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) (x : ZMod N) :
    |rawJump uRow x j s (insert y s)| ≤ firstPrice s x δ
      |d2 (link x) (insert y s)-d2 (link x) s| := by
  let X := d2 (link x)
  have he : rawJump uRow x j s (insert y s) =
      √(N:ℝ)*(ratio X 1 (insert y s)-ratio X 1 s)-3/√(N:ℝ) := by
    unfold rawJump uRow X ratio
    push_cast
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (by positivity : 0 ≤ 3/√(N:ℝ))]
  have hh := quotient_jump (d2 (link x)) 1 (.inl rfl) hd hδ hy
  rw [abs_of_nonneg (row_pos s x)] at hh
  exact add_le_add (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)) le_rfl

theorem second_raw (hd : DegreeCap δ s) (hδ : δ ≤ 1/2) (hy : y ∈ available s)
    (j : ℕ) (x : ZMod N) :
    |rawJump zRow x j s (insert y s)| ≤ secondPrice s x δ
      |twiceD3 (link x) (insert y s)-twiceD3 (link x) s| := by
  let X := twiceD3 (link x)
  have he : rawJump zRow x j s (insert y s) =
      (N:ℝ)/2*(ratio X 2 (insert y s)-ratio X 2 s) := by
    unfold rawJump zRow X ratio
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/2)]
  have hh := quotient_jump (twiceD3 (link x)) 2 (.inr rfl) hd hδ hy
  rw [abs_of_nonneg (pair_pos s x)] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x y : ZMod N} {B : ℕ} {δ V : ℝ}

theorem jump_le (X : Field N) (x : ZMod N) (j : ℕ) (s t : Finset (ZMod N)) :
    |ordinaryJump X x j s t| ≤ |rawJump X x j s t| := by
  unfold ordinaryJump
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem first_mono (s : Finset (ZMod N)) (x : ZMod N) (δ : ℝ) :
    Monotone (firstPrice s x δ) := by
  intro a b hab
  unfold firstPrice
  gcongr

theorem second_mono (s : Finset (ZMod N)) (x : ZMod N) (δ : ℝ) :
    Monotone (secondPrice s x δ) := by
  intro a b hab
  unfold secondPrice
  gcongr

namespace LocalRows
variable (R : LocalRows s B V δ)

include R in
theorem first_jump (hy : y ∈ available s) (j : ℕ) (x : ZMod N) :
    |ordinaryJump uRow x j s (insert y s)| ≤ firstPrice s x δ (fall B) := by
  by_cases h : x ∈ ordinarySet s ∧ x ∉ insert y s ∧ -x ∉ insert y s
  · have hn : x ≠ y := fun e => h.2.1 (mem_insert.mpr (.inl e))
    have ho : -x ≠ y := fun e => h.2.2 (mem_insert.mpr (.inl e))
    exact (jump_le _ _ _ _ _).trans ((first_raw R.degree R.half hy j x).trans
      (first_mono s x δ (row_fall R.rep hy hn ho)))
  have hd := (mean_cap R.degree).1.trans (mean_cap R.degree).2
  have hx := row_pos s x
  simp only [ordinaryJump,h,ite_false,abs_zero]
  unfold firstPrice fall
  positivity

include R in
theorem second_jump (hy : y ∈ available s) (j : ℕ) (x : ZMod N) :
    |ordinaryJump zRow x j s (insert y s)| ≤ secondPrice s x δ (6*δ*(available s).card) :=
  (jump_le _ _ _ _ _).trans ((second_raw R.degree R.half hy j x).trans
    (second_mono s x δ (pair_fall R.degree hy x)))

include R in
theorem first_variation (j : ℕ) (x : ZMod N) :
    step s (fun t => |ordinaryJump uRow x j s t|) ≤ firstPrice s x δ
      (twiceD3 (link x) s / (available s).card + δ*d2 (link x) s) := by
  let f := fun t => |d2 (link x) t - d2 (link x) s|
  have he : step s (fun t => firstPrice s x δ (f t)) = firstPrice s x δ (step s f) := by
    unfold firstPrice
    rw [step_add,step_const,step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (first_mono s x δ (row_variation R.degree x))
  rw [← he]
  exact step_mono R.degree.1 (fun y hy => (jump_le _ _ _ _ _).trans (first_raw R.degree R.half hy j x))

include R in
theorem second_variation (j : ℕ) (x : ZMod N) :
    step s (fun t => |ordinaryJump zRow x j s t|) ≤ secondPrice s x δ
      ((2*δ)*twiceD3 (link x) s) := by
  let f := fun t => |twiceD3 (link x) t - twiceD3 (link x) s|
  have he : step s (fun t => secondPrice s x δ (f t)) = secondPrice s x δ (step s f) := by
    unfold secondPrice
    rw [step_scale,step_div,step_scale,step_add,step_const]
  apply le_trans _ (second_mono s x δ (pair_variation R.degree x))
  rw [← he]
  exact step_mono R.degree.1 (fun y hy => (jump_le _ _ _ _ _).trans (second_raw R.degree R.half hy j x))

end LocalRows
end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {J v e : ℝ}

structure LocalBudget (s : Finset (ZMod N)) (J v e : ℝ) where
  B : ℕ
  V : ℝ
  δ : ℝ
  rows : LocalRows s B V δ
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  first : ∀ x ∈ ordinarySet s, firstPrice s x δ (fall B) ≤ J ∧
    J * firstPrice s x δ (twiceD3 (link x) s/(available s).card + δ*d2 (link x) s) ≤ v
  second : ∀ x ∈ ordinarySet s, secondPrice s x δ (6*δ*(available s).card) ≤ J ∧
    J * secondPrice s x δ ((2*δ)*twiceD3 (link x) s) ≤ v
  prices : ∀ x ∈ ordinarySet s, uPrice s B V δ x ≤ e ∧ zPrice s B V δ x ≤ e

def IncrementBounds (s : Finset (ZMod N)) (j : ℕ) (J v : ℝ) (f : Increment (ZMod N)) :=
  (∀ y ∈ available s, |f j s (insert y s)| ≤ J) ∧
    J * step s (fun t => |f j s t|) ≤ v

namespace LocalBudget
variable (R : LocalBudget s J v e)

include R in
theorem inactive {x : ZMod N} (hx : x ∉ ordinarySet s) (j : ℕ) (X : Field N) :
    IncrementBounds s j J v (ordinaryJump X x) := by
  have he : ordinaryJump X x j s = fun _ => 0 := by
    funext t
    simp [ordinaryJump,hx]
  simp only [IncrementBounds,he,abs_zero,step_const,mul_zero]
  exact ⟨fun _ _ => R.jump,R.variance⟩

include R in
theorem first_bound (x : ZMod N) (j : ℕ) :
    IncrementBounds s j J v (ordinaryJump uRow x) := by
  by_cases hx : x ∈ ordinarySet s
  · obtain ⟨ha,hb⟩ := R.first x hx
    exact ⟨fun _ hy => (R.rows.first_jump hy j x).trans ha,
      (mul_le_mul_of_nonneg_left (R.rows.first_variation j x) R.jump).trans hb⟩
  exact R.inactive hx _ _

include R in
theorem second_bound (x : ZMod N) (j : ℕ) :
    IncrementBounds s j J v (ordinaryJump zRow x) := by
  by_cases hx : x ∈ ordinarySet s
  · obtain ⟨ha,hb⟩ := R.second x hx
    exact ⟨fun _ hy => (R.rows.second_jump hy j x).trans ha,
      (mul_le_mul_of_nonneg_left (R.rows.second_variation j x) R.jump).trans hb⟩
  exact R.inactive hx _ _

include R in
theorem local_errors (j : ℕ) : LocalErrors s j e := R.rows.errors j R.bias R.prices

end LocalBudget

structure TimeBudget (G : ℕ → Finset (ZMod N) → Prop) (n : ℕ) (V J : ℝ) where
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  budget : ∀ i < n, ∀ s, G i s → LocalBudget s (jump i) (variance i) (bias i)

theorem TimeBudget.noise {G : ℕ → Finset (ZMod N) → Prop} {n : ℕ} {V J : ℝ}
    (T : TimeBudget G n V J) (x : ZMod N) :
    NoiseBudget G (ordinaryJump uRow x) n 0 V J ∧ NoiseBudget G (ordinaryJump zRow x) n 0 V J := by
  have hV : (∑ i ∈ range n, T.variance (0+i)) ≤ V := by simpa using T.total
  constructor
  · refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
    intro j _ hj s hs
    rw [zero_add] at hj
    let R := T.budget j hj s hs
    exact ⟨R.rows.degree.1,T.cap _ hj,R.first_bound x j⟩
  refine ⟨T.positive,T.jump,T.variance,T.nonneg,hV,?_⟩
  intro j _ hj s hs
  rw [zero_add] at hj
  let R := T.budget j hj s hs
  exact ⟨R.rows.degree.1,T.cap _ hj,R.second_bound x j⟩

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N]

theorem ordinary_of_local_counts (G : ℕ → Finset (ZMod N) → Prop) (offset n q : ℕ)
    (d a δ : ℕ → ℝ) (h : ℕ → ℕ)
    (r ω e : ℕ → ℝ) {K I b V J : ℝ}
    (hb : 0 < b) (hi : 0 ≤ I) (hc : 0 ≤ K)
    (T : TimeBudget G (offset+n) V J) (hw : ∀ l < n, 0 ≤ ω (offset+l))
    (hrows : ∀ i < n, ∀ s, G (offset+i) s →
      ∃ R : DriftRows s (h (offset+i)) q (d (offset+i)) (a (offset+i)) (δ (offset+i)),
        0 ≤ r i ∧ 0 ≤ ω (offset+i) ∧
        growth s R.corrected R.E ≤ r i ∧ growth s R.D R.E ≤ r i + K*ω (offset+i))
    (B : ∀ j ∈ interval offset n, Moment G j (h j) (d j) (a j) (δ j))
    (ht : ∀ j, ∀ hj : j ∈ interval offset n,
      1 - restricted G (fun _ => 1) j 0 ∅ + (B j hj).excess ≤ e j) :
    expect (offset+n) ∅ (fun w => mark (escapes G offset n q I b K r (fun i => T.bias (offset+i)) w)) ≤
      4*N*exp (-(b^2)/(4*V+2*b*(2*J))) + ∑ j ∈ interval offset n, ω j * e j := by
  exact ordinary_maximal G offset n q d a δ h r ω (fun i => T.bias (offset+i)) e
    hb hi hc (fun x => (T.noise x).1) (fun x => (T.noise x).2)
    (fun _ _ => T.error _) hw
    (fun l hl s hs => (T.budget (offset+l) (by omega) s hs).local_errors _)
    hrows B ht

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected
noncomputable section
namespace Paths
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N}

def doubles (x : ZMod N) (s : Finset (ZMod N)) :=
  (innerPairs x (available s)).filter (fun p => p.1+p.1=p.2)

theorem doubles_count (x : ZMod N) (s : Finset (ZMod N)) : (doubles x s).card ≤ 4 := by
  let T := univ.filter (fun y : ZMod N => (3:ZMod N)*y=x)
  have ht : T.card ≤ 3 := by simpa [T] using congruence_count 3 (by omega) x
  have hi : (doubles x s).card ≤ (insert (-x) T).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ hp
      obtain ⟨hi,he⟩ := mem_filter.mp hp
      change a+a=b at he
      subst b
      obtain ⟨hl,_⟩ := mem_filter.mp hi
      obtain ⟨_,_,_,_,hn,_,hh⟩ := mem_filter.mp hl
      change a+(a+a)=x ∨ a+x=a+a ∨ a+a+x=a at hh
      change a ≠ x at hn
      change a ∈ insert (-x) T
      simp only [T,mem_insert,mem_filter,mem_univ,true_and]
      rcases hh with hh|hh|hh
      · right
        rw [← hh]
        ring
      · exact False.elim (hn (add_left_cancel hh).symm)
      left
      rw [eq_neg_iff_add_eq_zero]
      exact add_left_cancel (show a+(a+x)=a+0 by rw [← add_assoc,hh,add_zero])
    intro p hp q hq he
    exact Prod.ext he (by rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2,he])
  exact hi.trans ((card_insert_le _ _).trans (by omega))

def witnessMask (x : ZMod N) (s : Finset (ZMod N)) :=
  (available s).filter (fun y => y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s)

theorem missed_cover (hx : x ∈ ordinarySet s) :
    missed s x ⊆ ((link x).filter (fun p => p.1 ∈ witnessMask x s)) ∪
      (doubles x s ∪ (doubles x s).image Prod.swap) := by
  obtain ⟨ha,_,ho⟩ := mem_filter.mp hx
  have hn := (mem_available.mp ha).1
  rintro ⟨y,z⟩ hp
  obtain ⟨hi,hc⟩ := mem_filter.mp hp
  obtain ⟨hl,hy,hz⟩ := mem_filter.mp hi
  obtain ⟨_,_,_,_,_,_,hh⟩ := mem_filter.mp hl
  change y+z=x ∨ y+x=z ∨ z+x=y at hh
  change Conflict s y z at hc
  by_cases hd : y+y=z
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hd⟩))
  by_cases hr : z+z=y
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(z,y),mem_filter.mpr ⟨reverse_inside hi,hr⟩,rfl⟩))
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hl,mem_filter.mpr ⟨hy,?_⟩⟩
  change y+y+x ∈ s ∨ y+y-x ∈ s ∨ x-(y+y) ∈ s
  rcases hh with hh|hh|hh
  · rcases hc with h|h|h|h|h
    · exact False.elim (hn (hh ▸ h))
    · right;left;rw [← hh,show y+y-(y+z)=y-z by abel];exact h
    · right;right;rw [← hh,show y+z-(y+y)=z-y by abel];exact h
    · exact False.elim (hd h)
    exact False.elim (hr h)
  · subst z
    rcases hc with h|h|h|h|h
    · left;rw [add_assoc];exact h
    · exact False.elim (ho (by rw [show -x=y-(y+x) by abel];exact h))
    · exact False.elim (hn (by simpa using h))
    · exact False.elim (hd h)
    exact False.elim (hr h)
  subst y
  rcases hc with h|h|h|h|h
  · right;left;rw [show z+x+(z+x)-x=z+x+z by abel];exact h
  · exact False.elim (hn (by simpa using h))
  · exact False.elim (ho (by rw [show -x=z-(z+x) by abel];exact h))
  · exact False.elim (hd h)
  exact False.elim (hr h)

theorem missed_count (hx : x ∈ ordinarySet s) :
    (missed s x).card ≤ 3*(witnessMask x s).card + 8 := by
  apply (card_le_card (missed_cover hx)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (fiber_loss x _ Prod.fst (link_fiber x))
  exact (card_union_le _ _).trans (Nat.add_le_add (doubles_count _ _)
    (card_image_le.trans (doubles_count _ _)))

end Paths
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary
variable {N : ℕ} [NeZero N] {s : Finset (ZMod N)} {x : ZMod N} {B : ℕ}

inductive Kind where
  | ordinary | difference | reflection | involution
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{.ordinary,.difference,.reflection,.involution},by intro i;cases i <;> simp⟩

structure Row (N : ℕ) where
  kind : Kind
  root : ZMod N
  nonzero : root ≠ 0
  typeAt : kind = .involution ↔ root = -root

namespace Row
variable (R : Row N)

def weight : ℝ := match R.kind with
  | .ordinary => 1
  | .difference => 3/2
  | .reflection => 3
  | .involution => 3/2

def edges := match R.kind with
  | .ordinary => link R.root
  | .difference => Protected.difference R.root
  | .reflection => Protected.reflection R.root
  | .involution => link R.root

def active (s : Finset (ZMod N)) : Prop := R.root ∉ s ∧ (R.kind = .reflection ∨ -R.root ∉ s)

omit [NeZero N] in
theorem positive : 0 < R.weight := by
  unfold weight
  cases R.kind <;> norm_num

omit [NeZero N] in
theorem cap : R.weight ≤ 3 := by
  unfold weight
  cases R.kind <;> norm_num

theorem subset : R.edges ⊆ link R.root := by
  unfold edges
  cases R.kind
  · exact Subset.rfl
  · exact filter_subset _ _
  · exact filter_subset _ _
  exact Subset.rfl

theorem symmetric {p : ZMod N × ZMod N} (h : p ∈ R.edges) : p.swap ∈ R.edges := by
  have ht := Paths.link_swap (R.subset h)
  unfold edges at h ⊢
  cases he : R.kind <;> rw [he] at h
  · exact ht
  · exact mem_filter.mpr ⟨ht,(mem_filter.mp h).2.symm⟩
  · exact mem_filter.mpr ⟨ht,(add_comm p.2 p.1).trans (mem_filter.mp h).2⟩
  exact ht

omit [NeZero N] in
theorem active_anti {s t : Finset (ZMod N)} (h : s ⊆ t) (ht : R.active t) : R.active s :=
  ⟨fun hx => ht.1 (h hx),ht.2.imp_right (fun hn hx => hn (h hx))⟩

def pairs (s : Finset (ZMod N)) := R.edges.filter (fun p => p.1 ∈ available s ∧ p.2 ∈ available s)
def D (s : Finset (ZMod N)) := d2 R.edges s
def H (s : Finset (ZMod N)) := twiceD3 R.edges s

theorem cross_sub (s : Finset (ZMod N)) :
    crosses R.edges s ⊆ crosses (link R.root) s := filter_subset_filter _ R.subset

theorem pairs_sub (s : Finset (ZMod N)) :
    R.pairs s ⊆ innerPairs R.root (available s) := filter_subset_filter _ R.subset

theorem D_count (s : Finset (ZMod N)) : R.D s = (crosses R.edges s).card := d2_count _ _

theorem H_count (s : Finset (ZMod N)) : R.H s = (R.pairs s).card := by
  have he : ∀ p : ZMod N × ZMod N, inside p.1 p.2 s =
      if p.1 ∈ available s ∧ p.2 ∈ available s then (1:ℝ) else 0 := by
    intro p
    by_cases h : p.1 ∈ available s ∧ p.2 ∈ available s <;>
      simp only [inside,indicator,h,ite_false]
  simp only [H,twiceD3,pairs,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem D_pos (s : Finset (ZMod N)) : 0 ≤ R.D s := by rw [R.D_count];positivity
theorem H_pos (s : Finset (ZMod N)) : 0 ≤ R.H s := by rw [R.H_count];positivity

end Row
end Auxiliary
end
end Response.SumFree
