module

public import BookPrivateCavityBFLForwardNoiseGeometry
public import RemovalTerminalLawEarlyTrackingBFLMomentOuterPin
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def bflNoisePinRoster (s : LadderState) (hs : LadderGood s) {N : ℕ}
    (a b : Fin N) (pin : Fin (s.last+1)) (tip : Fin N) :=
  (bflEmbeddingRoster s hs.1 N a b).filter fun f => f pin=tip

theorem bflNoisePin_forget (s : LadderState) (hs : LadderGood s) {N : ℕ}
    (a b : Fin N) (pin : Fin (s.last+1)) (tip : Fin N)
    (f : Fin (s.last+1)→Fin N) (hf : f∈bflNoisePinRoster s hs a b pin tip) :
    Function.Injective f ∧ f ⟨0,by have H:=hs.1; omega⟩=a ∧ f ⟨1,by have H:=hs.1; omega⟩=b :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2

set_option maxHeartbeats 1200000 in
/-- Fixed-cut actual normal-ladder pin concentration from the same
seed-spread law, with gain N p² per nonempty free overlap. -/
theorem bflNoisePin_tail_at_time (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (hRoot : ∀ e∈s.edges,1<e.2)
    {N : ℕ} (a b : Fin N) (pin : Fin (s.last+1)) (hpin : 1<pin.val) (tip : Fin N)
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (m₀ δ κ B : ℝ) (n r : ℕ) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hκ : 0<κ) (hB : 0<B)
    (hCut : 1≤(N:ℝ)*((m₀-3*(n:ℝ))/m₀)^2)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+δ)*(κ*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ);
    let p := m/m₀;
    let e := s.edges.card;
    let d := (Finset.univ \ bflNoiseRoots s).card;
    let L := 1+r*(s.last+1);
    let S := (N:ℝ)^d*p^e;
    let C := (2*(L:ℝ))^d*S/((N:ℝ)*p^2);
    let er := 2*δ*(Real.log m₀-Real.log m)+((r*e:ℕ):ℝ)/(κ*m^2)+3/m;
    guardedHostMean T good (fun G => if B≤rootedExtCount (bflNoisePinRoster s hs a b pin tip)
      (bflTestEdges s) G then 1 else 0) n 0 g ≤
      Real.exp (((r*e:ℕ):ℝ)*er)*(C/B)^r := by
  classical
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let e := s.edges.card
  let d := (Finset.univ \ bflNoiseRoots s).card
  let L := 1+r*(s.last+1)
  let S := (N:ℝ)^d*p^e
  let C := (2*(L:ℝ))^d*S/((N:ℝ)*p^2)
  let A := bflNoisePinRoster s hs a b pin tip
  let U : Fin N×Fin N := (tip,tip)
  let rho (v : Fin (s.last+1)) := if v.val=0 then a else b
  have hN : 0<N := tip.isLt.pos
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<p := div_pos hm hm0
  have hp1 : p≤1 := (div_le_one₀ hm0).mpr (by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hC : 0≤C := by dsimp [C,S]; positivity
  have hE : (bflNoiseEdges s).card=e := by
    have H := congrArg Finset.card (bflNoiseEdges_map s hs)
    rwa [Finset.card_map] at H
  have hIn (f) (hf : f∈A) : Function.Injective f := (bflNoisePin_forget s hs a b pin tip f hf).1
  refine guarded_pin_tail_of_attachment A (bflTestEdges s) (fun f => Finset.univ.image f)
    (Finset.range N) ({tip}:Finset (Fin N)) T good g m₀ δ κ C B n r (s.last+1) e L hm hδ hκ hC hB hg
    ?_ ?_ ?_ (bflHostSeenValid U) ?_ ?_ ?_
  · intro f hf
    refine ⟨(bflTestEdges_card s f hs (hIn f hf)).le,?_⟩
    intro ed he
    rw [← bflNoise_test_eq s hs] at he
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp he
    have hpd := (hs.2.1 _ (Finset.mem_filter.mp hp').2).1
    have hNe : (f p.1).val≠(f p.2).val := by
      intro h
      have H := congrArg Fin.val (hIn f hf (Fin.ext h))
      change p.1.val<p.2.val at hpd
      omega
    dsimp [bflTypedImage,canonicalEdge]
    rcases lt_or_gt_of_ne hNe with h|h
    · simp [min_eq_left h.le,max_eq_right h.le,h,(f p.2).isLt]
    · simp [min_eq_right h.le,max_eq_left h.le,h,(f p.1).isLt]
  · intro f _
    exact Finset.card_image_le.trans (by simp)
  · simp [L]
  · exact ⟨by simp [U],by simp⟩
  · intro V W f hv _
    refine ⟨hv.1.trans Finset.subset_union_left,?_⟩
    intro ed he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨x,hx,y,hy,rfl⟩ := hv.2 _ h
      exact ⟨x,Finset.mem_union_left _ hx,y,Finset.mem_union_left _ hy,rfl⟩
    · rw [← bflNoise_test_eq s hs] at h
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨f p.1,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        f p.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),rfl⟩
  · intro V W hv hV
    have H := bflNoise_weighted_pin s hs hi hRoot hN A V W L (by dsimp [L]; omega) hV rho p hp hp1 hCut
      (by
        intro f hf j hj
        have h := (Finset.mem_filter.mp hj).2
        obtain ⟨_,h0,h1⟩ := bflNoisePin_forget s hs a b pin tip f hf
        by_cases hj : j.val=0
        · have h' : j=⟨0,by have H:=hs.1; omega⟩ := Fin.ext hj
          simpa [rho,hj,h'] using h0
        · have h' : j=⟨1,by have H:=hs.1; omega⟩ := Fin.ext (by change j.val=1; omega)
          simpa [rho,hj,h'] using h1)
      hIn (fun f _ e _ he => bflHostSeen_endpoints U V W hv (f e.1) (f e.2) he)
      (by
        intro f hf
        refine ⟨pin, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _ ,?_⟩,?_⟩⟩
        · intro h
          exact (not_le_of_gt hpin) ((Finset.mem_filter.mp h).2)
        · have ht : tip∈V := hv.1 (by simp [U])
          exact ((Finset.mem_filter.mp hf).2).symm ▸ ht)
    dsimp only at H
    rw [hE] at H
    simpa [C,S,mul_pow,mul_div_assoc] using H

end JSP960.BookPrivateCavity

