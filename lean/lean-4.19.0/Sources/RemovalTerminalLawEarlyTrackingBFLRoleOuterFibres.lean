module

public import RemovalTerminalLawEarlyTrackingBFLOuterExact
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable def bflOuterRolePool {N : ℕ} (a b : Fin N) (g : Graph) : Finset (Fin N×Fin N) := by
  classical
  exact Finset.univ.filter fun u =>
    u.1≠a ∧ u.1≠b ∧ u.2≠a ∧ u.2≠b ∧ u.1≠u.2 ∧ canonicalEdge u.1.val u.2.val∈g

def bflOuterRoleAnchors {N : ℕ} (y : ℕ) (a b : Fin N) (u : Fin N×Fin N) : ℕ→Fin N :=
  fun j => if j=0 then a else if j=1 then b else if j=y then u.1 else u.2

def bflOuterRoleKey (s : LadderState) (y : ℕ) (hy : y<s.last) {N : ℕ}
    (f : Fin (s.last+1)→Fin N) : Fin N×Fin N := (f ⟨y,by omega⟩,f (Fin.last s.last))

theorem bflOuterRole_key_mem (s : LadderState) (hs : LadderGood s)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hy₀ : 2≤y) (N : ℕ) (a b : Fin N) (g : Graph)
    (f : Fin (s.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g) :
    bflOuterRoleKey s y (hs.2.1 _ hy).1 f∈bflOuterRolePool a b g := by
  classical
  have hyl := (hs.2.1 _ hy).1
  obtain ⟨hin,ha,hb,hed⟩ := (bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf
  have hE := hed (y,s.last) hy
  have hY : bflVertex s f y=(f ⟨y,by omega⟩).val := by
    unfold bflVertex
    rw [dite_eq_left (by omega : y<s.last+1)]
  have hZ : bflVertex s f s.last=(f (Fin.last s.last)).val := by
    unfold bflVertex
    rw [dite_eq_left (by omega : s.last<s.last+1)]
    rfl
  rw [show (y,s.last).1=y by rfl,show (y,s.last).2=s.last by rfl,hY,hZ] at hE
  have H (u v : Fin (s.last+1)) (hne : u.val≠v.val) : f u≠f v :=
    fun eq => hne (congrArg Fin.val (hin eq))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_,?_,?_,?_,hE⟩
  · simpa only [bflOuterRoleKey,ha] using H ⟨y,by omega⟩ ⟨0,by omega⟩ (by dsimp; omega)
  · simpa only [bflOuterRoleKey,hb] using H ⟨y,by omega⟩ ⟨1,by omega⟩ (by dsimp; omega)
  · simpa only [bflOuterRoleKey,ha] using H (Fin.last s.last) ⟨0,by omega⟩ (by simp; omega)
  · simpa only [bflOuterRoleKey,hb] using H (Fin.last s.last) ⟨1,by omega⟩ (by simp; omega)
  · exact H ⟨y,by omega⟩ (Fin.last s.last) (by simp; omega)

set_option maxHeartbeats 900000 in
theorem bflOuterRole_fibre_eq (s : LadderState) (hs : LadderGood s)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hy₀ : 2≤y) (N : ℕ) (a b : Fin N) (g : Graph)
    (hE : bflOuterEdges s y=s.edges.erase (y,s.last))
    (u : Fin N×Fin N) (hu : u∈bflOuterRolePool a b g) :
    ((liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g).filter
      fun f => bflOuterRoleKey s y (hs.2.1 _ hy).1 f=u) =
      liveRootedExtensions (bflOuterEmbeddingRoster s y N (bflOuterRoleAnchors y a b u))
        (bflOuterTestEdges s y) g := by
  classical
  have hyl := (hs.2.1 _ hy).1
  have hz : 2≤s.last := by omega
  have hsEdge : canonicalEdge u.1.val u.2.val∈g := (Finset.mem_filter.mp hu).2.2.2.2.2.2
  ext f
  rw [Finset.mem_filter,bflRootedCopies_mem_iff,bflOuter_live_mem_iff]
  have hY : bflVertex s f y=(f ⟨y,by omega⟩).val := by
    unfold bflVertex
    rw [dite_eq_left (by omega : y<s.last+1)]
  have hZ : bflVertex s f s.last=(f (Fin.last s.last)).val := by
    unfold bflVertex
    rw [dite_eq_left (by omega : s.last<s.last+1)]
    rfl
  constructor
  · rintro ⟨⟨hin,ha,hb,hed⟩,hkey⟩
    refine ⟨hin,?_,fun e he => hed e (Finset.mem_filter.mp he).1⟩
    intro j hj hr
    simp only [bflOuterRoots,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · simpa [bflOuterRoleAnchors] using ha
    · simpa [bflOuterRoleAnchors] using hb
    · simpa [bflOuterRoleAnchors,bflOuterRoleKey,show j≠0 by omega,show j≠1 by omega] using congrArg Prod.fst hkey
    · simp [bflOuterRoleAnchors,show s.last≠0 by omega,show s.last≠1 by omega,show s.last≠y by omega]
      exact congrArg Prod.snd hkey
  · rintro ⟨hin,hfix,hed⟩
    have hA := hfix 0 (by omega) (by simp [bflOuterRoots])
    have hB := hfix 1 (by omega) (by simp [bflOuterRoots])
    have hY' : f ⟨y,by omega⟩=u.1 := by
      simpa [bflOuterRoleAnchors,show y≠0 by omega,show y≠1 by omega] using hfix y (by omega) (by simp [bflOuterRoots])
    have hZ' : f (Fin.last s.last)=u.2 := by
      have hh := hfix s.last (by omega) (by simp [bflOuterRoots])
      simp [bflOuterRoleAnchors,show s.last≠0 by omega,show s.last≠1 by omega,show s.last≠y by omega] at hh
      exact hh
    refine ⟨⟨hin,by simpa [bflOuterRoleAnchors] using hA,by simpa [bflOuterRoleAnchors] using hB,?_⟩,
      Prod.ext hY' hZ'⟩
    intro ed he
    by_cases hs : ed=(y,s.last)
    · subst ed
      simpa only [hY,hZ,hY',hZ'] using hsEdge
    · exact hed ed (hE.symm ▸ Finset.mem_erase.mpr ⟨hs,he⟩)

set_option maxHeartbeats 800000 in
theorem bflOuterRole_weighted_sum (s : LadderState) (hs : LadderGood s)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hy₀ : 2≤y) (N : ℕ) (a b : Fin N) (g : Graph)
    (hE : bflOuterEdges s y=s.edges.erase (y,s.last)) (T : Finset Offer) :
    bflRoleNumerator s hs.1 N a b T g (y,s.last)=
      ∑ u∈bflOuterRolePool a b g,
        ((trackingWedges T g (canonicalEdge u.1.val u.2.val)).card:ℝ)*
        (bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ) := by
  let W := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  let key := bflOuterRoleKey s y (hs.2.1 _ hy).1 (N:=N)
  let S := bflOuterRolePool a b g
  let D (f : Fin (s.last+1)→Fin N) := ((trackingWedges T g (canonicalEdge (bflVertex s f y) (bflVertex s f s.last))).card:ℝ)
  have maps : ∀ f∈W,key f∈S := fun f hf => bflOuterRole_key_mem s hs y hy hy₀ N a b g f hf
  change (∑ f∈W,D f)=_
  rw [←Finset.sum_fiberwise_of_maps_to maps D]
  apply Finset.sum_congr rfl
  intro u hu
  let A := W.filter (fun f => key f=u)
  let c := ((trackingWedges T g (canonicalEdge u.1.val u.2.val)).card:ℝ)
  calc
    _ = ∑ _f∈A,c := by
      apply Finset.sum_congr rfl
      intro f hf
      have hkey := (Finset.mem_filter.mp hf).2
      have fY : bflVertex s f y=u.1.val := by
        unfold bflVertex
        rw [dite_eq_left (by have := (hs.2.1 _ hy).1; omega : y<s.last+1)]
        exact congrArg (fun v : Fin N => v.val) (congrArg Prod.fst hkey)
      have fZ : bflVertex s f s.last=u.2.val := by
        unfold bflVertex
        rw [dite_eq_left (by omega : s.last<s.last+1)]
        exact congrArg (fun v : Fin N => v.val) (congrArg Prod.snd hkey)
      dsimp [D,c]
      rw [fY,fZ]
    _ = c*(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      have H : A=liveRootedExtensions (bflOuterEmbeddingRoster s y N (bflOuterRoleAnchors y a b u))
          (bflOuterTestEdges s y) g :=
        bflOuterRole_fibre_eq s hs y hy hy₀ N a b g hE u hu
      rw [H]
      rfl

theorem bflOuterRole_fibres_total (s : LadderState) (hs : LadderGood s)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hy₀ : 2≤y) (N : ℕ) (a b : Fin N) (g : Graph)
    (hE : bflOuterEdges s y=s.edges.erase (y,s.last)) :
    (bflRootedCopies s hs.1 N a b g:ℝ)=
      ∑ u∈bflOuterRolePool a b g,(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ) := by
  let W := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  let key := bflOuterRoleKey s y (hs.2.1 _ hy).1 (N:=N)
  let S := bflOuterRolePool a b g
  have maps : Set.MapsTo key ↑W ↑S := fun f hf => bflOuterRole_key_mem s hs y hy hy₀ N a b g f hf
  change (W.card:ℝ)=_
  rw [Finset.card_eq_sum_card_fiberwise maps,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [bflOuterRole_fibre_eq s hs y hy hy₀ N a b g hE u hu]
  rfl

end JSP960.RemovalTerminalLaw
