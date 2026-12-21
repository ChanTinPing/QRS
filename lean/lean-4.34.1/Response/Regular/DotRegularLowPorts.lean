module

public import Response.Regular.DotRegularLowCompat
public import Mathlib.Logic.Equiv.Sum
@[expose] public section

noncomputable section
open Equiv Finset
open scoped Classical
namespace Response.Regular.LowDegree

def rowBlueEquiv {D : ℕ} (a : Choice D) : {j : Fin D // j ∈ a.val} ≃ Bool :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_bool]; exact (Finset.mem_powersetCard.mp a.property).2)

def rowRedEquiv {D : ℕ} (a : Choice D) : {j : Fin D // j ∉ a.val} ≃ Fin (D-2) :=
  Fintype.equivOfCardEq (by
    classical
    rw [Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    rw [(Finset.mem_powersetCard.mp a.property).2])

def layoutRowPorts {D n : ℕ} (a : Layout D n) (v : Fin n) :
    Fin D ≃ Fin (D-2) ⊕ Bool :=
  (Equiv.sumCompl (fun j : Fin D => j ∈ (a v).val)).symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (rowRedEquiv (a v)) (rowBlueEquiv (a v))))

theorem row_blue_color {D n : ℕ} (a : Layout D n) (v : Fin n) (b : Bool) :
    layoutColor a (v,(layoutRowPorts a v).symm (Sum.inr b)) = true := by
  change decide (↑((rowBlueEquiv (a v)).symm b) ∈ (a v).val) = true
  exact decide_eq_true ((rowBlueEquiv (a v)).symm b).property

theorem row_red_color {D n : ℕ} (a : Layout D n) (v : Fin n) (r : Fin (D-2)) :
    layoutColor a (v,(layoutRowPorts a v).symm (Sum.inl r)) = false := by
  change decide (↑((rowRedEquiv (a v)).symm r) ∈ (a v).val) = false
  exact decide_eq_false ((rowRedEquiv (a v)).symm r).property

def blueSockets {D n : ℕ} (a : Layout D n) :
    (Fin n × Bool) ≃ {u : Fin n × Fin D // layoutColor a u = true} where
  toFun u := ⟨(u.1,(layoutRowPorts a u.1).symm (Sum.inr u.2)),row_blue_color a u.1 u.2⟩
  invFun s := (s.val.1,(layoutRowPorts a s.val.1 s.val.2).elim (fun _ => false) id)
  left_inv u := by simp
  right_inv s := by
    apply Subtype.ext
    rcases s with ⟨⟨v,j⟩,h⟩
    rcases hh : layoutRowPorts a v j with r | b
    · have eq := (layoutRowPorts a v).symm_apply_apply j
      rw [hh] at eq
      have h' := row_red_color a v r
      rw [eq,h] at h'
      cases h'
    · change (v,(layoutRowPorts a v).symm (Sum.inr ((layoutRowPorts a v j).elim (fun _ => false) id))) = (v,j)
      rw [hh]
      simp only [Sum.elim_inr,id_eq]
      rw [← hh,Equiv.symm_apply_apply]

def redSockets {D n : ℕ} (a : Layout D n) (hd : 2 < D) :
    (Fin n × Fin (D-2)) ≃ {u : Fin n × Fin D // layoutColor a u = false} where
  toFun u := ⟨(u.1,(layoutRowPorts a u.1).symm (Sum.inl u.2)),row_red_color a u.1 u.2⟩
  invFun s := (s.val.1,(layoutRowPorts a s.val.1 s.val.2).elim id (fun _ => ⟨0,by omega⟩))
  left_inv u := by simp
  right_inv s := by
    apply Subtype.ext
    rcases s with ⟨⟨v,j⟩,h⟩
    rcases hh : layoutRowPorts a v j with r | b
    · change (v,(layoutRowPorts a v).symm (Sum.inl ((layoutRowPorts a v j).elim id (fun _ => _)))) = (v,j)
      rw [hh]
      simp only [Sum.elim_inl,id_eq]
      rw [← hh,Equiv.symm_apply_apply]
    · have eq := (layoutRowPorts a v).symm_apply_apply j
      rw [hh] at eq
      have h' := row_blue_color a v b
      rw [eq,h] at h'
      cases h'

#print axioms blueSockets
#print axioms redSockets
end Response.Regular.LowDegree