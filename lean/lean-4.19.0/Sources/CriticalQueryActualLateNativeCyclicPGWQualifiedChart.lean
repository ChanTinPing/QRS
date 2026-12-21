module

public import CriticalQueryActualLateNativeCyclicPGWChartReplay
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

private theorem native_pgw_chart_transport_fields {r : ℕ} {G H : SimpleGraph (Fin r)}
    (h : G=H) (F : NativePgwGraphChart G) :
    (h ▸ F : NativePgwGraphChart H).ls=F.ls ∧
    (h ▸ F : NativePgwGraphChart H).D=F.D ∧
    (h ▸ F : NativePgwGraphChart H).σ=F.σ := by subst H; exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 6200000 in
theorem native_pgw_qualified_tape_has_exact_chart {r W T L : ℕ}
    (u : Fin L→Option (Fin r)) (C : NativeLabelledCycleBlock r)
    (w : NativePgwQualifiedTape (W:=W) (T:=T) u C) :
    let ls := nativeCyclicCanonicalSeedList u
    let D := forestPlantedOrdinalFromTape ls.sum W T w.val.1
    let G := nativeGraphOfPairs C.2
    ∃ F : NativePgwGraphChart G,
      F.ls=ls ∧ F.D=D ∧ F.D.known=C.1.card ∧
      (∀ i : Fin C.1.card,F.σ (Fin.castLE (card_le_univ C.1 |>.trans_eq (Fintype.card_fin r)) i)=w.val.2 i) ∧
      nativePgwVisibleVertices G=C.1 := by
  intro ls D G
  have hQ : nativePgwQualifiedPlacement u C w.val.1 w.val.2 := w.property
  obtain ⟨hLegal,hk,hC⟩ := hQ
  have hR : C.1.card≤r := by simpa using card_le_univ C.1
  obtain ⟨hD,hP⟩ := native_pgw_clean_frame_parent ls.sum W T w.val.1 hLegal.1
  have hLens (l : ℕ) (h : l∈ls) : 4≤l := (native_pgw_seed_lengths_exact u l h).1
  let E := forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D
  let e := (finCongr hk).toEmbedding.trans w.val.2
  have hEdge : forestPlaceOrdinalPairs E e=C.2 := congrArg Prod.snd hC
  have hSelf : (forestPlaceOrdinalPairs E e).image Prod.fst=C.1 := congrArg Prod.fst hC
  obtain ⟨F,hLs,hFD,hSigma⟩:=native_pgw_prefix_injection_chart ls D hk hR hLens hD hP w.val.2
  have hG : nativeGraphOfPairs (forestPlaceOrdinalPairs E e)=G := congrArg nativeGraphOfPairs hEdge
  let F' : NativePgwGraphChart G := hG ▸ F
  have hMove : F'.ls=F.ls∧F'.D=F.D∧F'.σ=F.σ := native_pgw_chart_transport_fields hG F
  have hW : nativePairsWellFormed C.2 := by
    have hRaw := native_pgw_decorated_wellformed ls D (fun l hl=>(by decide : 3≤4).trans (hLens l hl)) hD
    intro a b h
    rw [←hEdge] at h
    obtain ⟨⟨i,j⟩,hM,hh⟩ := mem_image.mp h
    have hr := (mem_filter.mp hM).2
    have hN := hRaw _ _ hr
    have hi : e i=a := congrArg (fun p : Fin r×Fin r=>p.1) hh
    have hj : e j=b := congrArg (fun p : Fin r×Fin r=>p.2) hh
    refine ⟨fun hab=>hN.1 (congrArg Fin.val (e.injective (hi.trans (hab.trans hj.symm)))),?_⟩
    rw [←hEdge]
    exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,hN.2⟩,Prod.ext hj hi⟩
  have hSupp : nativePgwVisibleVertices G=C.1 := by
    rw [←hSelf,hEdge]
    ext x
    simp only [nativePgwVisibleVertices,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨y,hxy⟩
      exact ⟨(x,y),hxy.2.1,rfl⟩
    · rintro ⟨⟨a,b⟩,hm,rfl⟩
      exact ⟨b,(hW a b hm).1,hm,(hW a b hm).2⟩
  exact ⟨F',hMove.1.trans hLs,hMove.2.1.trans hFD,(congrArg ForestPlantedOrdinalFrame.known
    (hMove.2.1.trans hFD)).trans hk,fun i=>by rw [hMove.2.2];exact hSigma i,hSupp⟩

def nativePgwQualifiedGraphChart {r W T L : ℕ} (u : Fin L→Option (Fin r))
    (C : NativeLabelledCycleBlock r) (w : NativePgwQualifiedTape (W:=W) (T:=T) u C) :
    NativePgwGraphChart (nativeGraphOfPairs C.2) :=
  (native_pgw_qualified_tape_has_exact_chart u C w).choose

theorem native_pgw_qualified_chart_data {r W T L : ℕ} (u : Fin L→Option (Fin r))
    (C : NativeLabelledCycleBlock r) (w : NativePgwQualifiedTape (W:=W) (T:=T) u C) :
    let F := nativePgwQualifiedGraphChart u C w
    let ls := nativeCyclicCanonicalSeedList u
    F.ls=ls ∧ F.D=forestPlantedOrdinalFromTape ls.sum W T w.val.1 ∧
      F.D.known=C.1.card ∧ (∀ i : Fin C.1.card,
      F.σ (Fin.castLE (card_le_univ C.1 |>.trans_eq (Fintype.card_fin r)) i)=w.val.2 i) ∧
      nativePgwVisibleVertices (nativeGraphOfPairs C.2)=C.1 :=
  (native_pgw_qualified_tape_has_exact_chart u C w).choose_spec

#print axioms native_pgw_qualified_chart_data
end
end JSP960.CriticalQuery.FixedSample

