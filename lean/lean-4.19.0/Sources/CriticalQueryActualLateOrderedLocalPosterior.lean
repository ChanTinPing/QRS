module

public import CriticalQueryOrderedActualPosterior
public import CriticalQueryTrueJointChronology
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def orderedActualBorn {W : ℕ} : OrderedArrival W V→Finset V
  | none => ∅
  | some (.inr x) => {x}
  | some (.inl b) => drawnOrderFinset b.1.val b.2

/-- On any positive actual pop atom, both the count and the ordered
physical draw are feasible; its tape cannot contain a padding label. -/
theorem ordered_actual_pop_supported_atom
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (x : V) (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (hCap : (hostHits G x U).card≤W+2)
    (a : IntegerAction W×OrderedArrival W V)
    (ha : 0<(orderedActualStep G W (.pop x U k hk)).mass a) :
    ∃ (m : Fin (W+3)) (w : Path (Option V) m.val),
      a=(some m,orderedChildPayload m w) ∧
      orderedDrawAdmissible (hostHits G x U) m.val w ∧ m.val≤k ∧
      k-m.val≤(U\hostHits G x U).card := by
  classical
  let B := hostHits G x U
  let A := orderedActualCount G W (.pop x U k hk)
  let M := orderedCursorUpdate G W (.pop x U k hk)
  have hm : 0<A.mass a.1 ∧ 0<(M a.1).mass a.2 := by
    change 0<A.mass a.1*(M a.1).mass a.2 at ha
    exact ⟨pos_of_mul_pos_left ha ((M a.1).nonneg a.2),pos_of_mul_pos_right ha (A.nonneg a.1)⟩
  obtain ⟨m,he,hmB,hmK,hLeft⟩:=ordered_actual_count_has_physical_support G W x U k hk hCap a.1 hm.1
  have hLaw : M a.1=physicalOrderedChildFiber B m hmB := by
    rw [he]
    simp only [M,orderedCursorUpdate,dite_eq_left hmB,B]
  have hP : 0<(mapLaw (trueUniformOrderedDraw m.val B hmB) (orderedChildPayload m)).mass a.2 := by
    have h := hm.2
    rw [hLaw] at h
    exact h
  obtain ⟨w,hw,hp⟩:=positive_mapLaw_has_source (trueUniformOrderedDraw m.val B hmB)
    (orderedChildPayload m) a.2 hP
  have hAd : orderedDrawAdmissible B m.val w := by
    rw [ordered_draw_atom] at hp
    split at hp <;> simp_all
  exact ⟨m,w,Prod.ext he hw.symm,hAd,hmK,hLeft⟩

theorem ordered_actual_root_atom_fresh_posterior
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (U : Finset V) (hU : U.Nonempty) (x : V) (hx : x∈U) (k : ℕ)
    (hk : k≤(U.erase x).card) (f : Finset V→ℝ) :
    sliceMean U (k+1) (fun S=>if x∈S then (1/(S.card:ℝ))*f (S.erase x) else 0)=
      (orderedActualStep G W (.root U hU)).mass (none,some (.inr x))*
        sliceMean (U.erase x) k f := by
  rw [sliceMean_restart U x k hx hk]
  congr 1
  change (1/(U.card:ℝ))=(orderedActualCount G W (.root U hU)).mass none *
    (orderedCursorUpdate G W (.root U hU) none).mass (some (.inr x))
  have hOne : (orderedActualCount G W (.root U hU)).mass none=1 := by
    unfold orderedActualCount arrivalLaw
    rw [map_comp_law]
    change (∑ v,if (integerArrival W (some (Sum.inr v)))=none then (uniformRootLaw U hU).mass v else 0)=_
    simp only [integerArrival,ite_true,FiniteLaw.total]
  rw [hOne,one_mul]
  change 1/(U.card:ℝ)=(∑ y,if (some (Sum.inr y) : OrderedArrival W V)=some (Sum.inr x)
    then (uniformRootLaw U hU).mass y else 0)
  simp only [Option.some.injEq,Sum.inr.injEq,sum_ite_eq',mem_univ,ite_true,uniformRootLaw,hx]

theorem ordered_actual_positive_root_update
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (hQ : T.state.queue.current=[]) (hK : 0<T.quota)
    (a : IntegerAction W×OrderedArrival W V)
    (ha : 0<(orderedActualStep G W (canonicalArrival T)).mass a) :
    ∃ x∈T.state.unseen,a=(none,some (.inr x)) ∧
      let U := orderedCanonicalAdvance G W T a.2
      U.state=actualRestart T.state x ∧ U.quota=T.quota-1 := by
  classical
  let S := T.state.unseen
  have hS : S.Nonempty := card_pos.mp (hK.trans_le T.valid)
  have hA : canonicalArrival T=ArrivalAction.root S hS := by
    have hR : T.state.unseen.Nonempty ∧ 0<T.quota := ⟨hS,hK⟩
    simp only [canonicalArrival,hQ,dite_eq_left hR,S]
  rw [hA] at ha
  have hM : 0<(orderedActualCount G W (.root S hS)).mass a.1 ∧
      0<(orderedCursorUpdate G W (.root S hS) a.1).mass a.2 := by
    change 0<(orderedActualCount G W (.root S hS)).mass a.1 *
      (orderedCursorUpdate G W (.root S hS) a.1).mass a.2 at ha
    exact ⟨pos_of_mul_pos_left ha ((orderedCursorUpdate G W (.root S hS) a.1).nonneg a.2),
      pos_of_mul_pos_right ha ((orderedActualCount G W (.root S hS)).nonneg a.1)⟩
  obtain ⟨z,hz,hPos⟩:=positive_mapLaw_has_source _ _ _ hM.1
  have hz0 : a.1=none := by
    change _< (arrivalLaw G (.root S hS)).mass z at hPos
    obtain ⟨y,hy,_⟩:=positive_mapLaw_has_source (uniformRootLaw S hS) (fun x=>some (Sum.inr x)) z hPos
    rw [←hy] at hz
    exact hz.symm
  have h2 := hM.2
  rw [hz0] at h2
  obtain ⟨x,hx,hPos⟩:=positive_mapLaw_has_source (uniformRootLaw S hS) (fun x=>some (Sum.inr x)) a.2 h2
  have hMem : x∈S := by
    by_contra hx
    have hZero : (uniformRootLaw S hS).mass x=0 := by simp [uniformRootLaw,hx]
    rw [hZero] at hPos
    exact (lt_irrefl _ hPos)
  refine ⟨x,hMem,Prod.ext hz0 hx.symm,?_⟩
  have hFit : T.quota-1≤(S.erase x).card := by
    rw [card_erase_of_mem hMem]
    exact Nat.sub_le_sub_right T.valid _
  rw [←hx]
  simp only [orderedCanonicalAdvance,hQ,eraseOrderArrival]
  change (canonicalAdvance G T (some (.inr x))).state=actualRestart T.state x ∧
    (canonicalAdvance G T (some (.inr x))).quota=T.quota-1
  have hf : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card :=
    ⟨hMem,hK,hFit⟩
  simp only [canonicalAdvance,hQ,dite_eq_left hf,and_self]

#print axioms ordered_actual_pop_supported_atom
#print axioms ordered_actual_root_atom_fresh_posterior
#print axioms ordered_actual_positive_root_update
end
end JSP960.CriticalQuery.FixedSample

