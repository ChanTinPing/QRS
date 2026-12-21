module

public import Response.ER.Iid
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B : Type} [Fintype Ω] (μ : Probe.Law Ω)
variable [DecidableEq A] [DecidableEq B]

def prob (X : Ω → A) (a : A) := ∑ w, if X w = a then μ.w w else 0
def H (X : Ω → A) := avg μ fun w => -log (prob μ X (X w))
def both (X : Ω → A) (Y : Ω → B) := fun w => (X w,Y w)
def cond (X : Ω → A) (Y : Ω → B) := H μ (both X Y) - H μ Y

theorem prob_nonneg (X : Ω → A) (a : A) : 0 ≤ prob μ X a := by
  apply sum_nonneg
  intro w _
  split
  · exact μ.nonneg _
  exact le_rfl

theorem prob_pos (X : Ω → A) {w : Ω} (hw : 0 < μ.w w) : 0 < prob μ X (X w) := by
  unfold prob
  apply sum_pos' _ ⟨w,mem_univ _,by simpa using hw⟩
  intro v _
  split
  · exact μ.nonneg _
  exact le_rfl

theorem distribute [Fintype A] (X : Ω → A) (f : A → ℝ) :
    avg μ (fun w => f (X w)) = ∑ a, prob μ X a * f a := by
  simp only [prob,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [avg]

theorem probabilities [Fintype A] (X : Ω → A) : ∑ a, prob μ X a = 1 := by
  simpa using (distribute μ X (fun _ => 1)).symm

theorem marginal [Fintype A] (X : Ω → A) (Y : Ω → B) (b : B) :
    ∑ a, prob μ (both X Y) (a,b) = prob μ Y b := by
  simp only [prob,both,Prod.mk.injEq,ite_and]
  rw [sum_comm]
  simp

theorem invariant (X : Ω → A) (Y : Ω → B)
    (h : ∀ i j, X i = X j ↔ Y i = Y j) : H μ X = H μ Y := by
  simp only [H,prob,h]

theorem symm (X : Ω → A) (Y : Ω → B) :
    H μ (both X Y) = H μ (both Y X) :=
  invariant μ _ _ (by intros; simp [both,and_comm])

theorem cond_as_log (X : Ω → A) (Y : Ω → B) :
    cond μ X Y = avg μ fun w => -log (prob μ (both X Y) (X w,Y w) / prob μ Y (Y w)) := by
  simp only [cond,H,avg,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rcases (μ.nonneg w).eq_or_lt with h|h
  · rw [← h]; ring
  rw [show (X w,Y w) = both X Y w from rfl,Real.log_div (prob_pos μ (both X Y) h).ne' (prob_pos μ Y h).ne']
  unfold both
  ring
end Response.ER.Info
end

open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B C : Type} [Fintype Ω] (μ : Probe.Law Ω)
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Predict X given Y, with any subprobability row. The row needs only
to be positive on the realized support. -/
theorem prediction (X : Ω → A) (Y : Ω → B) (q : B → A → ℝ)
    (hn : ∀ b a, 0 ≤ q b a) (hr : ∀ b, ∑ a, q b a ≤ 1)
    (hp : ∀ w, 0 < μ.w w → 0 < q (Y w) (X w)) :
    cond μ X Y ≤ avg μ fun w => -log (q (Y w) (X w)) := by
  let p (x : A × B) := prob μ (both X Y) x
  let r (x : A × B) := prob μ Y x.2 * q x.2 x.1
  have h₁ : ∑ x, r x ≤ 1 := by
    rw [Fintype.sum_prod_type,sum_comm,← probabilities μ Y]
    apply sum_le_sum
    intro b _
    simp only [r,← mul_sum]
    exact mul_le_of_le_one_right (prob_nonneg μ _ _) (hr b)
  have h₂ : ∑ x, p x = 1 := probabilities μ _
  rw [cond_as_log]
  change avg μ ((fun x : A × B => -log (p x / prob μ Y x.2)) ∘ both X Y) ≤
    avg μ ((fun x : A × B => -log (q x.2 x.1)) ∘ both X Y)
  unfold Function.comp
  rw [distribute μ (both X Y) (fun x => -log (p x / prob μ Y x.2)),
    distribute μ (both X Y) (fun x => -log (q x.2 x.1))]
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr (h₁.trans_eq h₂.symm))
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  change p x * _ - p x * _ ≤ _
  rcases (prob_nonneg μ (both X Y) x).eq_or_lt with he|he
  · have h : p x = 0 := he.symm
    rw [h]
    have ht : 0 ≤ r x := mul_nonneg (prob_nonneg μ _ _) (hn _ _)
    linarith
  have hex : ∃ w, 0 < (if both X Y w = x then μ.w w else 0) := by
    by_contra! h
    exact he.not_ge (sum_nonpos fun w _ => h w)
  obtain ⟨w,hw⟩ := hex
  split at hw
  · rename_i hxy
    subst x
    have ha : 0 < p (both X Y w) := he
    have hb := prob_pos μ Y hw
    have hc := hp w hw
    have ht := log_le_sub_one_of_pos (div_pos (mul_pos hb hc) ha)
    rw [log_div (mul_pos hb hc).ne' ha.ne',log_mul hb.ne' hc.ne'] at ht
    have hu := mul_le_mul_of_nonneg_right ht ha.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ ha.ne'] at hu
    dsimp only [r,both] at ha hu ⊢
    rw [log_div ha.ne' hb.ne']
    linarith
  exact (lt_irrefl _ hw).elim
omit [Fintype B] in
theorem refine_cond [Fintype C] [DecidableEq C] (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (f : C → B) (h : ∀ w, f (Z w) = Y w) : cond μ X Z ≤ cond μ X Y := by
  let q (z : C) (a : A) := prob μ (both X Y) (a,f z) / prob μ Y (f z)
  have hq (z : C) : ∑ a, q z a ≤ 1 := by
    unfold q
    rw [← Finset.sum_div,marginal]
    exact div_self_le_one _
  have hp (w : Ω) (hw : 0 < μ.w w) : 0 < q (Z w) (X w) := by
    unfold q
    rw [h]
    exact div_pos (prob_pos μ (both X Y) hw) (prob_pos μ Y hw)
  apply le_trans (prediction μ X Z q (fun _ _ => div_nonneg (prob_nonneg μ _ _)
    (prob_nonneg μ _ _)) hq hp)
  rw [cond_as_log]
  simp only [q,h,le_refl]
end Response.ER.Info

end
open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B I : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

def row (X : Ω → A) (Y : Ω → B) (b : B) (a : A) :=
  prob μ (both X Y) (a,b) / prob μ Y b

omit [Fintype A] [Fintype B] in
theorem row_pos (X : Ω → A) (Y : Ω → B) {w : Ω} (hw : 0 < μ.w w) :
    0 < row μ X Y (Y w) (X w) :=
  div_pos (prob_pos μ (both X Y) hw) (prob_pos μ Y hw)

omit [Fintype B] in
theorem row_total (X : Ω → A) (Y : Ω → B) (b : B) :
    ∑ a, row μ X Y b a ≤ 1 := by
  unfold row
  rw [← Finset.sum_div,marginal]
  exact div_self_le_one _

def joint (X : I → Ω → A) (w : Ω) := fun i => X i w

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem product_loss (X : I → Ω → A) (Y : Ω → B) :
    avg μ (fun w => -log (∏ i, row μ (X i) Y (Y w) (X i w))) =
      ∑ i, cond μ (X i) Y := by
  simp only [cond_as_log,avg]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rcases (μ.nonneg w).eq_or_lt with h|h
  · simp [← h]
  rw [Real.log_prod (fun i _ => (row_pos μ (X i) Y h).ne'),← sum_neg_distrib,mul_sum]
  rfl

theorem subadd (X : I → Ω → A) (Y : Ω → B) :
    cond μ (joint X) Y ≤ ∑ i, cond μ (X i) Y := by
  rw [← product_loss]
  let q (b : B) (a : I → A) := ∏ i, row μ (X i) Y b (a i)
  apply prediction μ (joint X) Y q
  · exact fun _ _ => prod_nonneg fun _ _ =>
      div_nonneg (prob_nonneg μ _ _) (prob_nonneg μ _ _)
  · intro b
    unfold q
    rw [← Fintype.prod_sum (fun i => row μ (X i) Y b)]
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ =>
      div_nonneg (prob_nonneg μ _ _) (prob_nonneg μ _ _)) (fun i _ => row_total μ (X i) Y b)
  exact fun w hw => prod_pos fun i _ => row_pos μ (X i) Y hw

def Independent (X : I → Ω → A) (Y : Ω → B) :=
  ∀ w, 0 < μ.w w → row μ (joint X) Y (Y w) (joint X w) =
    ∏ i, row μ (X i) Y (Y w) (X i w)

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem additive {X : I → Ω → A} {Y : Ω → B} (h : Independent μ X Y) :
    cond μ (joint X) Y = ∑ i, cond μ (X i) Y := by
  rw [← product_loss,cond_as_log,avg,avg]
  apply sum_congr rfl
  intro w _
  rcases (μ.nonneg w).eq_or_lt with hw|hw
  · simp [← hw]
  rw [← h w hw]
  rfl
end Response.ER.Info

end
open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B C D I : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- Entropy drop of an observable W when Y is enlarged by X. -/
def drop (W : Ω → C) (Y : Ω → B) (X : Ω → A) :=
  cond μ W Y - cond μ W (both Y X)

theorem exchange (W : Ω → C) (Y : Ω → B) (X : Ω → A) :
    drop μ W Y X = drop μ X Y W := by
  have hh := invariant μ (both W (both Y X)) (both X (both Y W))
    (by intros; simp only [both,Prod.mk.injEq]; tauto)
  simp only [drop,cond,hh,symm μ Y X,symm μ Y W]
  ring

variable [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype C]

/-- On a root the new layers of the branches are conditionally independent.
One can project the full word to a different port for each layer. -/
theorem at_root (W : Ω → C) (Y : Ω → B) (X : I → Ω → A)
    (P : I → B → C → D) (h : Independent μ X Y) :
    ∑ i, drop μ (fun w => P i (Y w) (W w)) Y (X i) ≤ drop μ W Y (joint X) := by
  rw [exchange μ W Y]
  have ex (i : I) := exchange μ (fun w => P i (Y w) (W w)) Y (X i)
  simp_rw [ex]
  unfold drop
  rw [additive μ h,sum_sub_distrib]
  apply sub_le_sub_left
  apply (subadd μ X (both Y W)).trans
  exact sum_le_sum fun i _ => refine_cond μ _ _ _ (fun a => (a.1,P i a.1 a.2)) (fun _ => rfl)

end Response.ER.Info

end
open Finset Real
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B C D : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem chain (W : Ω → C) (Y : Ω → B) (X : Ω → A) (Z : Ω → D) :
    drop μ W Y (both X Z) = drop μ W Y X + drop μ W (both Y X) Z := by
  have h₁ := invariant μ (both Y (both X Z)) (both (both Y X) Z)
    (by intros; simp [both,and_assoc])
  have h₂ := invariant μ (both W (both Y (both X Z))) (both W (both (both Y X) Z))
    (by intros; simp [both,and_assoc])
  simp only [drop,cond,h₁,h₂]
  ring

/-- The order of the inequality at an edge is reversed. Each one-sided
increment is taken after revealing the other new side. -/
theorem at_edge [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Ω → C) (Y : Ω → B) (X : Ω → A) (Z : Ω → D)
    (h : cond μ X (both Y Z) = cond μ X Y) :
    drop μ W Y (both X Z) ≤ drop μ W (both Y Z) X + drop μ W (both Y X) Z := by
  rw [chain]
  apply add_le_add_left
  rw [exchange μ W Y X,exchange μ W (both Y Z) X,drop,drop,h]
  exact sub_le_sub_left (refine_cond μ X (both Y W) (both (both Y Z) W)
    (fun a => (a.1.1,a.2)) (fun _ => rfl)) _
end Response.ER.Info
