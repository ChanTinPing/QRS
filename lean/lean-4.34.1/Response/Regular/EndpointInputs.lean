module

public import Response.Regular.ScaleData
public import Response.Regular.HardEndpointLog
public import Response.Regular.HardInputRows
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p t : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem endpoint_inputs (ht : 0 < t) (hb : t ≤ 1/2)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν)
    (shift : ShiftBounds H p t) (data : PreparedTest H p d)
    (sc : ScaleData C d p) (pc : PortCaps C d p) (a : Labels C) :
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let M := slotDiscount k d t
    (0 ≤ pinScale p d a ∧ pinScale p d a ≤ 512*(k:ℝ)^(pairDegree a)) ∧
    (∀ I ∈ starSets a.1, ∀ L ∈ starSets a.2,
      ((d+1:ℕ):ℝ)*pinActive p T a 1 I L ≤ ((I.card+L.card:ℕ):ℝ)*M) := by
  intro k J T M
  obtain ⟨hk,hp,hh,small,hq,_,nt,_,_⟩ := shift
  obtain ⟨bl,er,ec,np,s,ready⟩ := data
  obtain ⟨l,kcap,zm,dec⟩ := sc
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hl : p < 1 := by linarith
  have pb := port_bounds h bl
  have rows (i) := (er i).trans_le (pb i)
  have cols (i) := (ec i).trans_le (pb i)
  have cap (i j : Labels C) := (tensor_range hp.le hl
    (show 0 ≤ q p (Fintype.card C) by linarith) i j).2.1.trans kcap
  have test := test_caps hp.le hl hq ht hb np hk (soft_cut_large (by linarith) l)
    s ready cap rows cols (pc.1 ν H law pos c)
  refine ⟨pin_scale_bound a hl bl h zm dec,?_⟩
  intro I i L j
  have x := pin_activity nt hp hh small (show (0:ℝ) ≤ 1 by norm_num)
    le_rfl a (base_line_cap hp hh small pb cap a) test i j
  unfold M slotDiscount k
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (d+1)),
    Nat.cast_nonneg (α:=ℝ) (I.card+L.card)]

end Response.Regular
