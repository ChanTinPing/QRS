module

public import CriticalQueryTrueResidualForestThetaArc
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_last_hit_exists {V : Type*} (P : V→Prop) (l : List V)
    (h : ∃ x∈l,P x) :
    ∃ a b c, l=a++b::c ∧ P b ∧ ∀ x∈c,¬P x := by
  classical
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases ht : ∃ y∈l,P y
    · obtain ⟨a,b,c,he,hb,hc⟩:=ih ht
      exact ⟨x::a,b,c,by simp [he],hb,hc⟩
    · have hx : P x := by
        obtain ⟨y,hy,hY⟩:=h
        rcases List.mem_cons.mp hy with hy|hy
        · exact hy ▸ hY
        · exact False.elim (ht ⟨y,hy,hY⟩)
      exact ⟨[],x,l,rfl,hx,fun y hy hP=>ht ⟨y,hy,hP⟩⟩

theorem forest_first_hit_exists {V : Type*} (P : V→Prop) (l : List V)
    (h : ∃ x∈l,P x) :
    ∃ a b c, l=a++b::c ∧ P b ∧ ∀ x∈a,¬P x := by
  classical
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : P x
    · exact ⟨[],x,l,rfl,hx,by simp⟩
    · have ht : ∃ y∈l,P y := by
        obtain ⟨y,hy,hY⟩:=h
        rcases List.mem_cons.mp hy with hy|hy
        · exact False.elim (hx (hy ▸ hY))
        · exact ⟨y,hy,hY⟩
      obtain ⟨a,b,c,he,hb,hc⟩:=ih ht
      refine ⟨x::a,b,c,by simp [he],hb,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy|hy
      · exact hy.symm ▸ hx
      · exact hc y hy

/-- The nearest marked vertices on either side of a foreign edge cut
out one excursion; the original directed edge remains in that
subwalk. The rest of the second cycle may be discarded. -/
theorem forest_excursion_through_marked_edge {V : Type*}
    (P : V→Prop) (left right : List V)
    (hL : ∃ x∈left,P x) (hR : ∃ x∈right,P x) :
    ∃ base a midsA midsB b tail,
      left=base++a::midsA ∧ right=midsB++b::tail ∧ P a ∧ P b ∧
      (∀ x∈midsA++midsB,¬P x) ∧
      left++right=base++a::(midsA++midsB++b::tail) := by
  obtain ⟨base,a,mA,hl,ha,hA⟩ := forest_last_hit_exists P left hL
  obtain ⟨mB,b,tail,hr,hb,hB⟩ := forest_first_hit_exists P right hR
  refine ⟨base,a,mA,mB,b,tail,hl,hr,ha,hb,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hA x) (hB x)
  · rw [hl,hr]
    simp

theorem forest_excursion_new_sample_vertices {V : Type*} [DecidableEq V]
    (T : Finset V) (mids : List V) (hN : mids.Nodup)
    (hO : ∀ x∈mids,x∉T) :
    (T∪mids.toFinset).card=T.card+mids.length := by
  have hd : Disjoint T mids.toFinset := Finset.disjoint_left.mpr (fun x hx hy=>hO x (List.mem_toFinset.mp hy) hx)
  rw [Finset.card_union_of_disjoint hd,List.toFinset_card_of_nodup hN]
end
end JSP960.CriticalQuery.FixedSample
