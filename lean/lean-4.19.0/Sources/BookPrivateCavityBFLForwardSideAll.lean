module

public import BookPrivateCavityBFLForwardSideChart
public import BookPrivateCavityBFLForwardSideCutoff
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- Side rosters depend only on the actual pinned labels, so there are
exactly N^|I| root assignments to union rather than infinitely many
artificial extensions to all Nat labels. -/
theorem full_side_roster_root_congr {N : ℕ} (t : LadderState) (ht : LadderGood t)
    (I : Finset ℕ) (h0 : 0∈I) (h1 : 1∈I)
    (r r' : ℕ→Fin N) (hr : ∀ i∈I,r i=r' i) (g : Graph) :
    fullSideLadderRoster t ht I r g=fullSideLadderRoster t ht I r' g := by
  unfold fullSideLadderRoster
  have hf : (fun u : Fin (t.last+1)→Fin N => ∀ i∈I,bflVertex t u i=(r i).val) =
      (fun u : Fin (t.last+1)→Fin N => ∀ i∈I,bflVertex t u i=(r' i).val) := by
    funext u
    apply propext
    constructor <;> intro hu i hi
    · exact (hu i hi).trans (congrArg Fin.val (hr i hi))
    · exact (hu i hi).trans (congrArg Fin.val (hr i hi)).symm
  rw [hr 0 h0,hr 1 h1]
  exact congrArg (restrictedRoster (rootFilteredLadder I t) _ N (r' 0) (r' 1) g) hf

noncomputable def extendSideRoot {N : ℕ} (I : Finset ℕ) (r : I→Fin N)
    (base : Fin N) (i : ℕ) : Fin N := if hi : i∈I then r ⟨i,hi⟩ else base

/-- Quantifying over every root injection costs the exact finite
factor N^|I| on the stopped chain, regardless of correlations. -/
theorem trackingHit_side_root_union {N : ℕ} (I : Finset ℕ) (base : Fin N)
    (T : Finset Offer) (stop : TrackingState→Prop)
    (P : (ℕ→Fin N)→TrackingState→Prop) (n : ℕ) (x : TrackingState) (k : ℝ)
    (hExt : ∀ r r' : ℕ→Fin N,(∀ i∈I,r i=r' i) → ∀ z, P r z → P r' z)
    (hTail : ∀ r : ℕ→Fin N, Set.InjOn r I →
      trackingHit T ∅ stop (P r) n x ≤ (N:ℝ)^(-(k+(I.card:ℝ)))) :
    trackingHit T ∅ stop (fun z => ∃ r : ℕ→Fin N, Set.InjOn r I ∧ P r z) n x≤
      (N:ℝ)^(-k) := by
  classical
  let C : Finset (I→Fin N) := Finset.univ
  let R (c : I→Fin N) := extendSideRoot I c base
  let Q (c : I→Fin N) (z : TrackingState) := Set.InjOn (R c) I ∧ P (R c) z
  have hImp : trackingHit T ∅ stop (fun z => ∃ r : ℕ→Fin N,Set.InjOn r I ∧ P r z) n x ≤
      trackingHit T ∅ stop (fun z => ∃ c∈C,Q c z) n x := by
    apply trackingHit_mono
    rintro z ⟨r,hr,hPr⟩
    let c : I→Fin N := fun i => r i.val
    have hc : ∀ i∈I,r i=R c i := by intro i hi; simp [R,c,extendSideRoot,hi]
    refine ⟨c,Finset.mem_univ _,?_,hExt r (R c) hc z hPr⟩
    intro i hi j hj eq
    apply hr hi hj
    rw [hc i hi,hc j hj,eq]
  refine hImp.trans ((trackingHit_union C T ∅ stop Q n x).trans ?_)
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by have hh:=base.isLt; omega)
  have hS : ∀ c∈C,trackingHit T ∅ stop (Q c) n x≤(N:ℝ)^(-(k+(I.card:ℝ))) := by
    intro c _
    by_cases h : Set.InjOn (R c) I
    · apply (trackingHit_mono T ∅ stop (Q c) (P (R c)) (fun _ h => h.2) n x).trans
      exact hTail _ h
    · refine le_trans ?_ (Real.rpow_nonneg hN0.le _)
      have H : Q c = (fun _ => False) := by funext z; simp [Q,h]
      rw [H]
      exact (trackingHit_future_impossible T ∅ stop (fun _ => False) 0
        (fun _ h => False.elim h) n x (Nat.zero_le _) (by simp)).le
  calc
    _ ≤ ∑ c∈C, (N:ℝ)^(-(k+(I.card:ℝ))) := Finset.sum_le_sum hS
    _ = (N:ℝ)^(-k) := by
      simp only [Finset.sum_const,nsmul_eq_mul,C,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_coe,Nat.cast_pow]
      rw [← Real.rpow_natCast,← Real.rpow_add hN0]
      congr 1
      ring

set_option maxHeartbeats 2500000 in
theorem eventually_side_forward_all_roots {j : ℕ} (F : ForwardSideFan j)
    (I : Finset ℕ) (hI : F.RootCompatible I)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s) (hw : ladderRun s w=some t)
    (hR0 : 0∈I) (hR1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    {gamma eta k : ℝ} (heta : 0<eta) (hEg : eta<gamma)
    (hEm : eta<1/(2*(M:ℝ))) (hk : 0≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : Finset Offer) (good : ℕ→Graph→Prop) (n : ℕ) (x : TrackingState)
      (m₀ eps : ℝ),
    n≤N^2 → x.index=0 →
    (∀ e : Edge,e.1<e.2 → e.2<N → e∈x.graph) →
    (N:ℝ)^2/4≤m₀ → 0≤eps → eps≤(N:ℝ)^(-gamma) →
    (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀ →
    let κ := (N:ℝ)/m₀^2;
    (∀ i G,good i G → G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧
      G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
        (1-eps)*(κ*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
        ((trackingWedges T G e).card:ℝ)≤(1+eps)*(κ*(m₀-3*(i:ℝ))^2))) →
    (∀ face,face∈T ↔ faceVerts face⊆Finset.range N) →
    (∀ i G,i≤n → good i G →
      let p := (m₀-3*(i:ℝ))/m₀;
      let a := (N:ℝ)^(-eta);
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      (∀ u : Fin N, (1-a/2)*((N:ℝ)*p)≤(degree G u.val:ℝ) ∧
        (degree G u.val:ℝ)≤(1+a/2)*((N:ℝ)*p)) ∧
      (∀ u v : Fin N, u≠v →
        (1-a/2)*((N:ℝ)*p^2)≤((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ) ∧
        ((allPairWedges T G (canonicalEdge u.val v.val)).card:ℝ)≤(1+a/2)*((N:ℝ)*p^2))) →
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let a := (N:ℝ)^(-eta);
    let count (root : ℕ→Fin N) (z : TrackingState) := ((fullSideLadderRoster t ht I root z.graph).card:ℝ);
    let S (z : TrackingState) := (N:ℝ)^(j+1+w.length) *
      ((m₀-3*(z.index:ℝ))/m₀)^(F.edges.card+(w.map LadderLetter.edgeCount).sum);
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ good z.index z.graph ∧
        ∃ root : ℕ→Fin N, Set.InjOn root I ∧
        ¬((1-a)^(w.length+1)*S z≤count root z ∧ count root z≤(1+a)^(w.length+1)*S z)) n x ≤
    (N:ℝ)^(-k) := by
  have hk' : 0≤k+(I.card:ℝ) := by positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_side_forward_at_cutoff F I hI s t w hs hw hR0 hR1 hCov hEdges M hM hSz heta hEg hEm hk']
    with N hN h
  intro T good n x m₀ eps hn hx hComplete hM0 hE hEB hp
  dsimp only
  intro hg hT hBands
  let ht := (ladderRun_good_count _ _ _ hs hw).1
  let count (root : ℕ→Fin N) (z : TrackingState) := ((fullSideLadderRoster t ht I root z.graph).card:ℝ)
  let S (z : TrackingState) := (N:ℝ)^(j+1+w.length) *
    ((m₀-3*(z.index:ℝ))/m₀)^(F.edges.card+(w.map LadderLetter.edgeCount).sum)
  let a := (N:ℝ)^(-eta)
  let P (root : ℕ→Fin N) (z : TrackingState) :=
    z.index≤n ∧ good z.index z.graph ∧
      ¬((1-a)^(w.length+1)*S z≤count root z ∧ count root z≤(1+a)^(w.length+1)*S z)
  have hRoot : ∀ r r' : ℕ→Fin N,(∀ i∈I,r i=r' i) → ∀ z, P r z → P r' z := by
    intro r r' hr z hz
    have hc : count r z=count r' z := by
      unfold count
      rw [full_side_roster_root_congr t ht I hR0 hR1 r r' hr z.graph]
    simpa only [P,← hc] using hz
  refine (trackingHit_mono T ∅ _ _ _ ?_ n x).trans
    (trackingHit_side_root_union I ⟨0,by omega⟩ T (fun z => ¬good z.index z.graph)
      P n x k hRoot ?_)
  · rintro z ⟨hi,hgood,r,hr,hBad⟩
    exact ⟨r,hr,hi,hgood,hBad⟩
  · intro r hr
    exact h r hr T good n x m₀ eps hn hx hComplete hM0 hE hEB hp hg hT hBands

end JSP960.BookPrivateCavity

