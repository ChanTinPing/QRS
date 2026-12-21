module

public import CriticalQueryActualLateNativeCoreAcyclic
@[expose] public section

/-! Every nonforest contains a shortest chordless cycle, in exactly
the cyclic-embedding convention of the finite core catalogue. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem native_walk_edge_index (G : SimpleGraph V) {a b : V} (p : G.Walk a b)
    (E : Sym2 V) (h : E∈p.edges) :
    ∃ i<p.length,E=s(p.getVert i,p.getVert (i+1)) := by
  induction p with
  | nil => simp at h
  | @cons a z b hAdj p ih =>
    rcases List.mem_cons.mp h with h0|h'
    · exact ⟨0,by simp,h0.trans (by simp [Walk.getVert_cons_succ])⟩
    · obtain ⟨i,hi,he⟩ := ih h'
      exact ⟨i+1,by simpa using hi,by simpa only [Walk.getVert_cons_succ] using he⟩

set_option maxHeartbeats 1900000 in
theorem native_shortest_cycle_contains_all_internal_edges (G : SimpleGraph V)
    (z : V) (p : G.Walk z z) (hp : p.IsCycle)
    (hm : ∀ y (q : G.Walk y y),q.IsCycle→p.length≤q.length)
    (x y : V) (hx : x∈p.support) (hy : y∈p.support) (hxy : G.Adj x y) :
    s(x,y)∈p.edges := by
  classical
  by_contra h
  let c := p.rotate hx
  have hC : c.IsCycle := hp.rotate hx
  have hy' : y∈c.support := by
    unfold c Walk.rotate
    rw [Walk.mem_support_append_iff,or_comm,←Walk.mem_support_append_iff,Walk.take_spec]
    exact hy
  let u := c.takeUntil y hy'
  let v := c.dropUntil y hy'
  have hEq : u.append v=c := c.take_spec hy'
  have hLen : c.length=p.length := by
    unfold c Walk.rotate
    rw [Walk.length_append,add_comm,←Walk.length_append,Walk.take_spec]
  have hAdd : u.length+v.length=p.length := (Walk.length_append u v).symm.trans ((congrArg Walk.length hEq).trans hLen)
  have hA : s(x,y)∉c.edges := fun hc=>h ((Walk.rotate_edges p hx).mem_iff.mp hc)
  have hu : u.IsPath := hC.isPath_takeUntil hy'
  have hv : v.IsPath := (hEq.symm ▸ hC).isPath_of_append_right (Walk.not_nil_of_ne hxy.ne)
  have h3 := hp.three_le_length
  by_cases hSmall : u.length≤v.length
  · have hNo : s(y,x)∉u.edges := by
      rw [Sym2.eq_swap]
      exact fun he=>hA (c.edges_takeUntil_subset hy' he)
    have hNew := hm y (.cons hxy.symm u) ((Walk.cons_isCycle_iff u hxy.symm).mpr ⟨hu,hNo⟩)
    rw [Walk.length_cons] at hNew
    omega
  · have hNo : s(x,y)∉v.edges := fun he=>hA (c.edges_dropUntil_subset hy' he)
    have hNew := hm x (.cons hxy v) ((Walk.cons_isCycle_iff v hxy).mpr ⟨hv,hNo⟩)
    rw [Walk.length_cons] at hNew
    omega

set_option maxHeartbeats 2500000 in
theorem native_nonforest_has_chordless_support (G : SimpleGraph V) (hG : ¬G.IsAcyclic) :
    ∃ C : Finset V,forestChordlessCycleSupport G C := by
  classical
  let P := fun n : ℕ=>∃ (x : V) (p : G.Walk x x),p.IsCycle ∧ p.length=n
  have hEx : ∃ n,P n := by
    unfold IsAcyclic at hG
    push_neg at hG
    obtain ⟨x,p,hp⟩ := hG
    exact ⟨p.length,x,p,hp,rfl⟩
  obtain ⟨x,p,hp,hLen⟩ := Nat.find_spec hEx
  have hMin (y : V) (q : G.Walk y y) (hq : q.IsCycle) : p.length≤q.length :=
    hLen ▸ Nat.find_min' hEx (show P q.length from ⟨y,q,hq,rfl⟩)
  have h3 := hp.three_le_length
  let m := p.length-1
  have hm : m+1=p.length := by unfold m; omega
  let e : Fin (m+1)↪V :=
    ⟨fun i=>p.getVert i.val,fun a b h=>Fin.ext (hp.getVert_injOn'
      (show a.val≤p.length-1 by have h:=a.isLt; omega)
      (show b.val≤p.length-1 by have h:=b.isLt; omega) h)⟩
  have hop (i : Fin (m+1)) : e (i+1)=p.getVert (i.val+1) := by
    change p.getVert ((i+1 : Fin (m+1)).val)=p.getVert _
    rw [Fin.val_add]
    change p.getVert ((i.val+1%(m+1))%(m+1))=p.getVert (i.val+1)
    have h1 : 1<m+1 := by omega
    rw [Nat.mod_eq_of_lt h1]
    by_cases h : i.val+1<m+1
    · rw [Nat.mod_eq_of_lt h]
    · have he : i.val+1=m+1 := by have h':=i.isLt; omega
      rw [he,Nat.mod_self,hm,p.getVert_zero,p.getVert_length]
  refine ⟨univ.image e,m,by omega,e,?_,?_,rfl⟩
  · intro i
    rw [hop]
    exact p.adj_getVert_succ (hm ▸ i.isLt)
  · intro i j hA
    have hx : e i∈p.support := p.getVert_mem_support _
    have hy : e j∈p.support := p.getVert_mem_support _
    have hE := native_shortest_cycle_contains_all_internal_edges G x p hp hMin _ _ hx hy hA
    obtain ⟨k,hk,he⟩ := native_walk_edge_index G p _ hE
    let a : Fin (m+1) := ⟨k,hm.symm ▸ hk⟩
    have h : s(e i,e j)=s(e a,e (a+1)) := by
      rw [hop]
      exact he
    rcases Sym2.eq_iff.mp h with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact Or.inl ((e.injective hj).trans (congrArg (fun x=>x+1) (e.injective hi).symm))
    · right
      have hA := e.injective hi
      have hB := e.injective hj
      rw [hA,hB,add_sub_cancel_right]

#print axioms native_nonforest_has_chordless_support
end
end JSP960.CriticalQuery.FixedSample

