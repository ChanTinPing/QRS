module

public import CriticalQueryActualLateNativeCyclicPGWAtomPlacement
public import CriticalQueryActualLateNativeCyclicPGWIndexChildren
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {G : SimpleGraph (Fin r)}

def NativePgwGraphChart.children (F : NativePgwGraphChart G) (x : Fin r) : Finset (Fin r) :=
  univ.filter (fun y=>0<F.height y∧F.parent y=x)

theorem NativePgwGraphChart.children_intrinsic (F H : NativePgwGraphChart G) (x : Fin r) :
    F.children x=H.children x := by
  obtain ⟨hHeight,hPar⟩ := F.intrinsic_parent H
  ext y
  simp only [NativePgwGraphChart.children,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨hHeight ▸ hy,(hPar y hy).symm.trans h⟩
  · rintro ⟨hy,h⟩
    have hy₁ : 0<F.height y := hHeight.symm ▸ hy
    exact ⟨hy₁,(hPar y hy₁).trans h⟩

def NativePgwGraphChart.labelNat (F : NativePgwGraphChart G) (d : Fin r) (a : ℕ) : Fin r :=
  if ha : a<r then F.σ ⟨a,ha⟩ else d

theorem NativePgwGraphChart.rank_labelNat (F : NativePgwGraphChart G) (d : Fin r) {a : ℕ} (h : a<r) :
    F.rank (F.labelNat d a)=a := by
  unfold NativePgwGraphChart.labelNat NativePgwGraphChart.rank
  rw [dite_eq_left h,Equiv.symm_apply_apply]

theorem NativePgwGraphChart.labelNat_rank (F : NativePgwGraphChart G) (d x : Fin r) :
    F.labelNat d (F.rank x)=x := by
  unfold NativePgwGraphChart.labelNat NativePgwGraphChart.rank
  rw [dite_eq_left ((F.σ.symm x).isLt)]
  exact F.σ.apply_symm_apply x

theorem NativePgwGraphChart.parent_rank_exists (F : NativePgwGraphChart G) (x : Fin r)
    (hx : 0<F.height x) : (F.rank (F.parent x),F.rank x)∈F.D.parentPairs := by
  have hx₀ : F.ls.sum≤F.rank x∧F.rank x<F.D.known := by
    by_contra h
    exact hx.ne' ((native_pgw_ordinal_height_zero _ _ _ _ _).2 h)
  have h := native_pgw_parent_rank_edge F.ls.sum F.D F.hU (F.rank x) hx₀
  have hc := ((F.hD.2.2 _ h).1.trans hx₀.2).trans_le F.hR
  unfold NativePgwGraphChart.parent NativePgwGraphChart.rank
  dsimp only
  have hc' : nativePgwParentRank F.ls.sum F.D F.hU (F.σ.symm x).val<r := hc
  rw [dite_eq_left hc',Equiv.symm_apply_apply]
  exact h

theorem NativePgwGraphChart.parent_rank_matches (F : NativePgwGraphChart G) (d : Fin r)
    (a b : ℕ) (h : (a,b)∈F.D.parentPairs) :
    0<F.height (F.labelNat d b) ∧ F.parent (F.labelNat d b)=F.labelNat d a := by
  have hA := F.hD.2.2 _ h
  have hb : b<r := hA.2.2.trans_le F.hR
  have ha : a<r := hA.1.trans hb
  unfold NativePgwGraphChart.height
  rw [F.rank_labelNat d hb]
  obtain ⟨he,hE⟩ := native_pgw_ordinal_height_parent_step F.ls.sum F.D F.hD F.hU a b h
  refine ⟨by rw [hE];omega,?_⟩
  unfold NativePgwGraphChart.parent
  dsimp only
  rw [F.rank_labelNat d hb,←he]
  unfold NativePgwGraphChart.labelNat
  simp only [dite_eq_left ha]

set_option maxHeartbeats 4200000 in
theorem NativePgwGraphChart.row_children (F : NativePgwGraphChart G) (d : Fin r)
    (L : List (ℕ×List ℕ)) (hL : (L.map Prod.fst).Nodup)
    (hPairs : nativePgwIndexParentPairs L=F.D.parentPairs)
    (a : ℕ) (ys : List ℕ) (hRow : (a,ys)∈L) (ha : a<r) :
    (ys.map (F.labelNat d)).toFinset=F.children (F.labelNat d a) := by
  ext x
  simp only [List.mem_toFinset,NativePgwGraphChart.children,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have hh := (native_pgw_index_row_children L hL (a,ys) hRow b).2 hb
    rw [hPairs] at hh
    exact F.parent_rank_matches d a b hh
  · rintro ⟨hx,hP⟩
    have hh := F.parent_rank_exists x hx
    rw [hP,F.rank_labelNat d ha,←hPairs] at hh
    have hmem := (native_pgw_index_row_children L hL (a,ys) hRow (F.rank x)).mp hh
    exact List.mem_map.mpr ⟨F.rank x,hmem,F.labelNat_rank d x⟩

#print axioms NativePgwGraphChart.row_children
end
end JSP960.CriticalQuery.FixedSample

