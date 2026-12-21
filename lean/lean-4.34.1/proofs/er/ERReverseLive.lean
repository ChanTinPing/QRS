module

public import ERReverseBare
public import ERReverseProbe
public import ERReversePayment
@[expose] public section

/-! Outside the supported alphabet, use the lower endpoint on the
left test and the upper endpoint on the right test. This makes the
one-step comparison valid even for impossible modified inputs. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

abbrev baseStars := stars hk H.ν H.U H.build
abbrev priorTag := marginal hd (actual hd hk H)

def charge (a b : Tag H.J k) :=
  if ha : 0 < supply hd (baseStars hk H) a then
    if hb : 0 < supply hd (baseStars hk H) b then
      variation Γ (priorTag hd hk H) ⟨a,ha⟩ ⟨b,hb⟩
    else 0
  else 0

theorem charge_nn (a b : Tag H.J k) : 0 ≤ charge hd hk H Γ a b := by
  unfold charge
  split
  · split
    · exact variation_nn _ _ _ _
    exact le_rfl
  exact le_rfl

theorem charge_self (a : Tag H.J k) : charge hd hk H Γ a a = 0 := by
  unfold charge
  split <;> simp [*,variation_self]

def probeLive {I : Type} (f : (I → Letters hd hk H) → ℝ) (r : ℝ) (u : I → Tag H.J k) :=
  if h : ∀ i, 0 < supply hd (baseStars hk H) (u i) then
    f (fun i => ⟨u i,h i⟩)
  else r

theorem probeLive_bound {I : Type} (f : (I → Letters hd hk H) → ℝ) (bd : ∀ w, |f w| ≤ 1)
    (r : ℝ) (hr : |r| ≤ 1) (u : I → Tag H.J k) : |probeLive hd hk H f r u| ≤ 1 := by
  unfold probeLive
  split
  · exact bd _
  exact hr

theorem probeLive_step {I : Type} [Fintype I] (f : (I → Letters hd hk H) → ℝ)
    (bd : ∀ w, |f w| ≤ 1) (st : ∀ u v, f u - f v ≤
      ∑ j, variation Γ (priorTag hd hk H) (u j) (v j))
    (u v : I → Tag H.J k) :
    probeLive hd hk H f (-1) u - probeLive hd hk H f 1 v ≤
      ∑ j, charge hd hk H Γ (u j) (v j) := by
  have nn := sum_nonneg (s:=univ) (fun i _ => charge_nn hd hk H Γ (u i) (v i))
  unfold probeLive
  split
  next hu =>
    split
    next hv =>
      refine (st (fun i => ⟨u i,hu i⟩) (fun i => ⟨v i,hv i⟩)).trans_eq ?_
      exact sum_congr rfl fun i _ => by rw [charge,dite_eq_left (hu i),dite_eq_left (hv i)]
    exact (sub_nonpos.mpr (abs_le.mp (bd _)).2).trans nn
  split
  · exact (sub_nonpos.mpr (abs_le.mp (bd _)).1).trans nn
  exact le_trans (by norm_num) nn

variable (hs : Stationary hk H.ν H.U hd H.build)

def look (t : FactoryPort l) (f : (OtherPorts t.2 → Letters hd hk H) → ℝ)
    (r : ℝ) (w : PhysicalWord H.J k t.1.val) :=
  probeLive hd hk H f r (fun j => (w j.val).swap)

include hs in
theorem live_read (t : FactoryPort l) (f : (OtherPorts t.2 → Letters hd hk H) → ℝ)
    (r : ℝ) (a : Letters hd hk H) :
    avg (tagWord (actual hd hk H) t.1) (fun u =>
      if u t.2 = a then f (children (reflectTag hd hk H) t.2 u) else 0) =
    starRead hk H.ν H.U (H.build t.1) t.2 a.val (look hd hk H t f r) := by
  let S := baseStars hk H
  have sy := symmetric hk H.ν H.U hd H.build hs
  rw [tagWord,SATGraph.avg_push,actual,Stock.compress,SATGraph.avg_push,starRead,avg,avg]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : (S t.1).w w = 0
  · change (S t.1).w w * _ = (S t.1).w w * _
    rw [hw,zero_mul,zero_mul]
  have ok (j : OtherPorts t.2) : 0 < supply hd S (w j.val).tag.swap :=
    (Stock.used hd S w hw j.val).trans_eq (sy _).symm
  rw [look,probeLive,dite_eq_left ok]
  have he : children (reflectTag hd hk H) t.2 (fun i => (Stock.mapWord hd S w i).tag) =
      fun j : OtherPorts t.2 => (⟨(w j.val).tag.swap,ok j⟩ : Letters hd hk H) := by
    funext j
    apply Subtype.ext
    unfold children reflectTag
    rw [Stock.reverse_val hd _ Prod.swap sy,Stock.map_tag hd S w hw]
  change (S t.1).w w * (if (Stock.mapWord hd S w t.2).tag = a then
    f (children (reflectTag hd hk H) t.2 (fun i => (Stock.mapWord hd S w i).tag)) else 0) = _
  simp only [he,Stock.tag_iff hd S w hw]
  rfl

#print axioms live_read
end Response.ERLower.WordKernel
