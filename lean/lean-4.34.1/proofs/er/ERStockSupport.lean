module

public import ERPathEvents
@[expose] public section

/-! Restrict a finite alphabet to letters of positive supply. The
restriction is invertible on every sampled word of positive mass. -/
noncomputable section
namespace Response.ERLower.Macro.Stock
open Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical

variable {d : ℝ} {k l n : ℕ} {A : Type} [Fintype A]
  (hd : 0 < d) (π : Stars l A k)

theorem used {j : Z l} (w : Star l A k j) (hw : (π j).w w ≠ 0) (b : Fin (j.val+1)) :
    0 < supply hd π (w b).tag := by
  unfold supply palm
  rw [avg]
  apply sum_pos'
  · intro i _
    exact mul_nonneg ((tag hd l).nonneg i) (Probe.nonneg (π i) fun x =>
      div_nonneg (sum_nonneg fun c _ => by split <;> norm_num) (by positivity))
  refine ⟨j,mem_univ _,mul_pos ?_ ?_⟩
  · change 0 < poissonMass d j.val / normalizer d l
    exact div_pos (by unfold poissonMass; positivity) (normalizer_pos hd l)
  rw [avg]
  apply sum_pos'
  · intro x _
    exact mul_nonneg ((π j).nonneg x)
      (div_nonneg (sum_nonneg fun c _ => by split <;> norm_num) (by positivity))
  refine ⟨w,mem_univ _,mul_pos (lt_of_le_of_ne ((π j).nonneg _) (Ne.symm hw))
    (div_pos ?_ (by positivity))⟩
  apply sum_pos' (fun c _ => by split <;> norm_num)
  exact ⟨b,mem_univ _,by simp⟩

abbrev Live := {a : A // 0 < supply hd π a}

theorem inhabited : Nonempty (Live hd π) := by
  have total : (∑ w, (π 0).w w) ≠ 0 := by rw [Probe.Law.total]; norm_num
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero total
  exact ⟨⟨(w 0).tag,used hd π w hw 0⟩⟩

def narrow (a : A) : Live hd π :=
  if h : 0 < supply hd π a then ⟨a,h⟩ else Classical.choice (inhabited hd π)

def mapWord (w : Fin n → PortPool.Letter A k) (b : Fin n) : PortPool.Letter (Live hd π) k :=
  ⟨(w b).incoming,(w b).outgoing,narrow hd π (w b).tag⟩

def forgetWord (w : Fin n → PortPool.Letter (Live hd π) k) (b : Fin n) :
    PortPool.Letter A k := ⟨(w b).incoming,(w b).outgoing,(w b).tag.val⟩

theorem map_tag {j : Z l} (w : Star l A k j) (hw : (π j).w w ≠ 0) (b) :
    (mapWord hd π w b).tag.val = (w b).tag := by
  simp [mapWord,narrow,used hd π w hw b]

theorem left_inv {j : Z l} (w : Star l A k j) (hw : (π j).w w ≠ 0) :
    forgetWord hd π (mapWord hd π w) = w := by
  funext b
  rw [forgetWord,map_tag hd π w hw b]
  rfl

theorem right_inv (w : Fin n → PortPool.Letter (Live hd π) k) :
    mapWord hd π (forgetWord hd π w) = w := by
  funext b
  simp [mapWord,forgetWord,narrow,(w b).tag.property]

def compress : Stars l (Live hd π) k := fun j => SATGraph.push (π j) (mapWord hd π)

theorem point {j : Z l} (w : Star l (Live hd π) k j) :
    (compress hd π j).w w = (π j).w (forgetWord hd π w) := by
  change (∑ x, (π j).w x * (SATGraph.atom (mapWord hd π x)).w w) = _
  rw [sum_eq_single (forgetWord hd π w)]
  · simp [SATGraph.atom,right_inv]
  · intro x _ ne
    by_cases hw : (π j).w x = 0
    · simp [hw]
    have hn : mapWord hd π x ≠ w := fun e => ne ((left_inv hd π x hw).symm.trans
      (congrArg (forgetWord hd π) e))
    simp [SATGraph.atom,hn]
  simp

variable (rev : A → A)

def reverse (a : Live hd π) : Live hd π :=
  if h : 0 < supply hd π (rev a.val) then ⟨rev a.val,h⟩ else a

theorem involutive (hr : Function.Involutive rev) : Function.Involutive (reverse hd π rev) := by
  intro a
  by_cases h : 0 < supply hd π (rev a.val)
  · apply Subtype.ext
    simp [reverse,h,hr _,a.property]
  simp [reverse,h]

theorem reverse_val (sym : ∀ a, supply hd π (rev a) = supply hd π a) (a : Live hd π) :
    (reverse hd π rev a).val = rev a.val := by simp [reverse,sym,a.property]

theorem rules (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (send : A → Option (Fin k)) (valid : starRules rev send π) :
    starRules (reverse hd π rev) (fun a => send a.val) (compress hd π) := by
  intro j w hw
  rw [point] at hw
  have ok := valid j _ hw
  refine ⟨fun b => ?_,ok.2⟩
  rw [decoded,reverse_val hd π rev sym]
  exact ok.1 b

#print axioms point
#print axioms rules
end Response.ERLower.Macro.Stock
