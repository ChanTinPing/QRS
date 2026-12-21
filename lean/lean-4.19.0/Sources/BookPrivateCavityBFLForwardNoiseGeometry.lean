module

public import BookPrivateCavityBFLForwardSideRoleDrift
public import RemovalTerminalLawEarlyTrackingBFLMomentOuterGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

def bflNoiseRoots (s : LadderState) : Finset (Fin (s.last+1)) :=
  Finset.univ.filter (fun j => j.val≤1)

def bflNoiseEdges (s : LadderState) : Finset (Fin (s.last+1) × Fin (s.last+1)) :=
  Finset.univ.filter (fun e => bflEdgePairEmbedding s e∈s.edges)

theorem bflNoiseEdges_map (s : LadderState) (hs : LadderGood s) :
    (bflNoiseEdges s).map (bflEdgePairEmbedding s)=s.edges := by
  ext e
  simp only [Finset.mem_map,bflNoiseEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro he
    have H := hs.2.1 e he
    exact ⟨(⟨e.1,by omega⟩,⟨e.2,by omega⟩),he,rfl⟩

theorem bflNoise_test_eq (s : LadderState) (hs : LadderGood s) {N : ℕ}
    (f : Fin (s.last+1)→Fin N) :
    (bflNoiseEdges s).image (bflTypedImage f)=bflTestEdges s f := by
  classical
  have H (e : Fin (s.last+1)×Fin (s.last+1)) :
      bflTypedImage f e=canonicalEdge (bflVertex s f (bflEdgePairEmbedding s e).1)
        (bflVertex s f (bflEdgePairEmbedding s e).2) := by
    have hV (i : Fin (s.last+1)) : bflVertex s f i.val = (f i).val := by
      rw [bflVertex,dite_eq_left i.isLt]
    exact congrArg₂ canonicalEdge (hV e.1).symm (hV e.2).symm
  unfold bflTestEdges
  rw [←bflNoiseEdges_map s hs,Finset.map_eq_image,Finset.image_image]
  exact Finset.image_congr (fun e _ => H e)

theorem bflNoise_no_root_edge (s : LadderState) (w : List LadderLetter)
    (h : ladderRun emptyLadder w=some s) :
    ∀ e∈s.edges,1<e.2 := by
  intro e he
  by_contra! hle
  have h0 : LadderGood emptyLadder := by simp [emptyLadder,LadderGood]
  have hNo := (ladderRun_edges_old_only emptyLadder s w h0 h e hle).mp he
  simp [emptyLadder] at hNo

theorem bflNoise_density_two (s : LadderState) (hi : LadderIncomingTwo s)
    (hRoot : ∀ e∈s.edges,1<e.2) (D : Finset (Fin (s.last+1))) :
    (exposedTestEdges (bflNoiseEdges s) (bflNoiseRoots s) D).card≤2*D.card := by
  classical
  let E := exposedTestEdges (bflNoiseEdges s) (bflNoiseRoots s) D
  have H := ladder_new_edge_density_le_two s hi (D.map Fin.valEmbedding) (E.map (bflEdgePairEmbedding s)) ?_
  · simpa only [Finset.card_map] using H
  · intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp he
    have hh := Finset.mem_filter.mp hp
    have hE : bflEdgePairEmbedding s p∈s.edges := (Finset.mem_filter.mp hh.1).2
    refine ⟨hE,?_⟩
    obtain hz | hz := Finset.mem_union.mp hh.2.2
    · have h2 := (Finset.mem_filter.mp hz).2
      exact ((not_lt_of_ge h2) (hRoot _ hE)).elim
    · exact Finset.mem_map.mpr ⟨p.2,hz,rfl⟩

theorem bflNoise_finite_quotient_scale {m e r l : ℕ} {p N : ℝ}
    (hN : 0<N) (hp : 0<p) (hp1 : p≤1) (hCut : 1≤N*p^2)
    (hr : 0<r) (hRm : r≤m) (hLe : l≤e) (hLr : l≤2*r) :
    N^(m-r)*p^(e-l)≤N^m*p^e/(N*p^2) := by
  have hP := pow_le_pow_of_le_one hp.le hp1 hLr
  have h1 : N*p^2≤N^r*p^l := by
    apply le_trans (le_self_pow₀ hCut hr.ne')
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have eq : (N^(m-r)*p^(e-l))*(N^r*p^l)=N^m*p^e := by
    rw [show (N^(m-r)*p^(e-l))*(N^r*p^l) =
      (N^(m-r)*N^r)*(p^(e-l)*p^l) by ring,←pow_add,←pow_add,Nat.sub_add_cancel hRm,Nat.sub_add_cancel hLe]
  apply (le_div_iff₀ (by positivity : 0<N*p^2)).mpr
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq eq

theorem bflNoise_image_injective (s : LadderState) (hs : LadderGood s) {N : ℕ}
    (f : Fin (s.last+1)→Fin N) (hf : Function.Injective f) :
    Set.InjOn (bflTypedImage f) ↑(bflNoiseEdges s) := by
  classical
  apply Finset.card_image_iff.mp
  rw [bflNoise_test_eq s hs f]
  have HC := congrArg Finset.card (bflNoiseEdges_map s hs)
  rw [Finset.card_map] at HC
  exact (bflTestEdges_card s f hs hf).trans HC.symm

theorem bflNoise_weighted_pin (s : LadderState) (hs : LadderGood s) (hi : LadderIncomingTwo s)
    (hRoot : ∀ e∈s.edges,1<e.2) {N : ℕ} (hN : 0<N)
    (A : Finset (Fin (s.last+1)→Fin N)) (V : Finset (Fin N)) (W : Finset Edge)
    (K : ℕ) (hK : 1≤K) (hV : V.card≤K) (rho : Fin (s.last+1)→Fin N)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) (hCut : 1≤(N:ℝ)*p^2)
    (hR : ∀ f∈A,∀ j∈bflNoiseRoots s,f j=rho j)
    (hIn : ∀ f∈A,Function.Injective f)
    (hOld : ∀ f∈A,∀ e∈bflNoiseEdges s,bflTypedImage f e∈W → f e.1∈V ∧ f e.2∈V)
    (hPin : ∀ f∈A,(exposedFreeMask (bflNoiseRoots s) V f).Nonempty) :
    let m := (Finset.univ \ bflNoiseRoots s).card;
    ∑ f∈A,p^(bflTestEdges s f \ W).card≤
      (2:ℝ)^m*(K:ℝ)^m*((N:ℝ)^m*p^(bflNoiseEdges s).card/((N:ℝ)*p^2)) := by
  classical
  dsimp only
  simp_rw [← bflNoise_test_eq s hs]
  let m := (Finset.univ \ bflNoiseRoots s).card
  let e := (bflNoiseEdges s).card
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have h := weighted_pin_attachments (bflNoiseRoots s) V (bflNoiseEdges s) W rho A
    bflTypedImage K hK hV p ((N:ℝ)^m*p^e/((N:ℝ)*p^2)) hp.le hp1 (by positivity)
    hR (fun f hf => bflNoise_image_injective s hs f (hIn f hf)) hOld hPin ?_
  · simpa only [Fintype.card_fin] using h
  · intro D hD hNe
    have hDiff : Finset.univ \ (bflNoiseRoots s∪D)=
        (Finset.univ \ bflNoiseRoots s) \ D := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union,not_or]
      tauto
    rw [hDiff,Finset.card_sdiff_of_subset hD,Fintype.card_fin]
    exact bflNoise_finite_quotient_scale hN0 hp hp1 hCut (Finset.card_pos.mpr hNe)
      (Finset.card_le_card hD) (Finset.card_filter_le ..) (bflNoise_density_two s hi hRoot D)

end JSP960.BookPrivateCavity

