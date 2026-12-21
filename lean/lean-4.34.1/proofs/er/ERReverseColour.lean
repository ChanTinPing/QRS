module

public import ERReverseMissing
@[expose] public section

/-! The maximum over reverse histories is taken for each fixed
forward half and each hard colour separately. Every transmission
is priced on an ordinary cavity word. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def colourCharge (b : Fin k) (x : Half H.J k) :=
  (Gauge.root H.J).read x.1 (fun z => charge hd hk H Γ (x,z,none) (x,z,some b))

theorem colour_nn (b : Fin k) (x : Half H.J k) : 0 ≤ colourCharge hd hk H Γ b x :=
  Gauge.nonneg _ _ fun _ => charge_nn _ _ _ _ _ _

def childFee (b : Fin k) (h : Fin n → H.J) (w : Word k n) (j : Fin n) :=
  ∑ c ∈ univ.erase b, missed {b,c} (without w j) * colourCharge hd hk H Γ c (h j,w j)

def colourFee (b : Fin k) : Forward H.J k l := fun _ h w =>
  ∑ j, childFee hd hk H Γ b h w j

theorem childFee_nn (b : Fin k) (h : Fin n → H.J) (w : Word k n) (j : Fin n) :
    0 ≤ childFee hd hk H Γ b h w j :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold missed; split <;> norm_num) (colour_nn _ _ _ _ _ _)

theorem colourFee_nn (b : Fin k) (v : Z l) (h : Fin v.val → H.J) (w : Word k v.val) :
    0 ≤ colourFee hd hk H Γ b v h w :=
  sum_nonneg fun j _ => childFee_nn _ _ _ _ _ _ _ j

def childDistance (b : Fin k) (z : H.J) (t : FactoryPort l)
    (h : Fin t.1.val → H.J) (w : Word k t.1.val) (j : Fin (t.1.val+1)) :=
  charge hd hk H Γ
    (replaceParent (H.build t.1) t.2 (z,none) h w j).swap
    (replaceParent (H.build t.1) t.2 (z,some b) h w j).swap

def switchFee (b : Fin k) (z : H.J) : Price H.J k l := fun t v =>
  ∑ j : OtherPorts t.2, childDistance hd hk H Γ b z t
    (tail t.2 (fun u => (v u).2.1)) (tail t.2 (fun u => (v u).2.2)) j.val

theorem switchFee_eq (b : Fin k) (z : H.J) (t : FactoryPort l)
    (h : Fin t.1.val → H.J) (w : Word k t.1.val) :
    switchFee hd hk H Γ b z t (replaceParent (H.build t.1) t.2 (z,none) h w) =
      ∑ j : OtherPorts t.2, childDistance hd hk H Γ b z t h w j.val := by
  let e := replaceParent (H.build t.1) t.2 (z,none) h w
  have eh : tail t.2 (fun u => (e u).2.1) = h := by
    funext a
    simp [e,tail,replaceParent,localTags,record]
  have ew : tail t.2 (fun u => (e u).2.2) = w := by
    funext a
    simp [e,tail,replaceParent,localTags,record,put]
  rw [switchFee,eh,ew]

theorem switchFee_le (b : Fin k) (z : H.J) (x : Option (Fin k))
    (ok : compatible x (some b) = 1) (t : FactoryPort l)
    (h : Fin t.1.val → H.J) (w : Word k t.1.val) (hit : readLetter x (physicalMissing w) ≠ 0) :
    switchFee hd hk H Γ b z t (replaceParent (H.build t.1) t.2 (z,none) h w) ≤
      colourFee hd hk H Γ b t.1 h w := by
  rw [switchFee_eq,other_sum]
  refine sum_le_sum fun j _ => ?_
  let y := H.build t.1 (tail (t.2.succAbove j) (t.2.insertNth (α:=fun _ => H.J) z h))
  let p (x : Option (Fin k)) := outgoing (put t.2 x w) (t.2.succAbove j)
  change childDistance hd hk H Γ b z t h w (t.2.succAbove j) ≤ _
  have e : childDistance hd hk H Γ b z t h w (t.2.succAbove j) =
      charge hd hk H Γ ((h j,w j),y,p none) ((h j,w j),y,p (some b)) := by
    simp [childDistance,replaceParent,localTags,record,buildOut,Prod.swap,y,p,put]
  rw [e]
  by_cases same : p none = p (some b)
  · rw [same,charge_self]
    exact childFee_nn _ _ _ _ _ _ _ _
  obtain ⟨c,ne,mb,mc,old,new⟩ :=
    transmission t.2 j b w (hard_legal t.2 x b ok w hit) same
  unfold p
  rw [old,new]
  refine le_trans (b:=colourCharge hd hk H Γ c (h j,w j))
    (Gauge.le_root y (h j) (fun u => charge hd hk H Γ ((h j,w j),u,none)
      ((h j,w j),u,some c))) ?_
  have val : missed {b,c} (without w j) = 1 := by simp [missed,insert_subset_iff,mb,mc]
  refine le_trans (b:=missed {b,c} (without w j)*colourCharge hd hk H Γ c (h j,w j))
    (by rw [val,one_mul]) ?_
  exact single_le_sum (f:=fun a => missed {b,a} (without w j) * colourCharge hd hk H Γ a (h j,w j))
    (fun _ _ => mul_nonneg (by unfold missed; split <;> norm_num) (colour_nn _ _ _ _ _ _))
    (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)

#print axioms switchFee_le
end Response.ERLower.WordKernel
