module

public import RemovalTerminalLawEarlyTrackingBFLOuterTwoSided
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem actual_codegree_relative_floor_center (T : Finset Offer) (g : Graph)
    (m D δ : ℝ) (hm : 0<m) (hmc : (g.toFinset.card:ℝ)=m)
    (H : ∀ e∈g,(1-δ)*D≤((trackingWedges T g e).card:ℝ) ∧
      ((trackingWedges T g e).card:ℝ)≤(1+δ)*D) :
    let Q := ((ordinaryChoices T g ∅).card:ℝ)
    (1-δ)*D*m/3≤Q ∧
      ∀ e∈g.toFinset, |((trackingWedges T g e).card:ℝ)-3*Q/m|≤2*δ*D := by
  classical
  let Q := ((ordinaryChoices T g ∅).card:ℝ)
  have hchoices : ordinaryChoices T g ∅=liveProposals T g := by
    ext u
    simp [ordinaryChoices,liveProposals,touches]
  have hQ : (∑ e∈g.toFinset,((trackingWedges T g e).card:ℝ))=3*Q := by
    dsimp [Q]
    rw [hchoices,liveProposals_card_via_codegrees]
  have hlo : m*((1-δ)*D)≤3*Q := by
    rw [←hQ,←hmc,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun e he => (H e (List.mem_toFinset.mp he)).1
  have hhi : 3*Q≤m*((1+δ)*D) := by
    rw [←hQ,←hmc,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun e he => (H e (List.mem_toFinset.mp he)).2
  change (1-δ)*D*m/3≤Q ∧ ∀ e∈g.toFinset, |((trackingWedges T g e).card:ℝ)-3*Q/m|≤2*δ*D
  constructor
  · apply (div_le_iff₀ (show (0:ℝ)<3 by norm_num)).mpr
    simpa only [mul_comm _ m,mul_comm (3:ℝ) Q] using hlo
  · intro e he
    obtain ⟨he₁,he₂⟩ := H e (List.mem_toFinset.mp he)
    have hm₁ : (1-δ)*D≤3*Q/m := (le_div_iff₀ hm).mpr (by simpa only [mul_comm _ m] using hlo)
    have hm₂ : 3*Q/m≤(1+δ)*D := (div_le_iff₀ hm).mpr (by simpa only [mul_comm _ m] using hhi)
    exact abs_le.mpr ⟨by nlinarith only [he₁,hm₂],by nlinarith only [he₂,hm₁]⟩

theorem early_mass_error_max (m₀ δ K : ℝ) (R : ℕ)
    (n i : ℕ) (hi : i≤n) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K) :
    2*δ*(Real.log m₀-Real.log (m₀-3*(i:ℝ)))+
      (R:ℝ)/(K*(m₀-3*(i:ℝ))^2)+3/(m₀-3*(i:ℝ))≤
    2*δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
      (R:ℝ)/(K*(m₀-3*(n:ℝ))^2)+3/(m₀-3*(n:ℝ)) := by
  have hreal : (i:ℝ)≤n := by exact_mod_cast hi
  let a := m₀-3*(n:ℝ)
  let b := m₀-3*(i:ℝ)
  have hab : a≤b := by dsimp [a,b]; linarith
  have ha : 0<a := hm
  change 2*δ*(Real.log m₀-Real.log b)+(R:ℝ)/(K*b^2)+3/b≤
    2*δ*(Real.log m₀-Real.log a)+(R:ℝ)/(K*a^2)+3/a
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log ha hab) _) (by positivity)
    · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      · positivity
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) hK.le
  · exact div_le_div_of_nonneg_left (by norm_num) ha hab

theorem early_cutoff_monotone (m₀ N : ℝ) (M n i : ℕ) (hi : i≤n)
    (hm : 0<m₀-3*(n:ℝ)) (hN : 0≤N)
    (hcut : 1≤N^(M-2)*((m₀-3*(n:ℝ))/m₀)^(2*M)) :
    1≤N^(M-2)*((m₀-3*(i:ℝ))/m₀)^(2*M) := by
  have hi' : (i:ℝ)≤n := by exact_mod_cast hi
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := div_le_div_of_nonneg_right (show m₀-3*(n:ℝ)≤m₀-3*(i:ℝ) by linarith) hm₀.le
  exact hcut.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg hm.le hm₀.le) h _) (pow_nonneg hN _))

set_option maxHeartbeats 1300000 in
/-- All physical inputs to backward concentration are now the single
live-codegree corridor, the containing labelled host, and the cutoff.
The pin-loss term is paid by the real stopped seed-spread proof. -/
theorem bflOuter_two_sided_real_at_cutoff
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (N : ℕ) (rho : ℕ→Fin N)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (s : TrackingState)
    (m₀ δ K A θ β : ℝ) (n j : ℕ) (hs : s.index=0) (hN : 0<N)
    (hm : 3<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hδ' : δ<1) (hK : 0<K)
    (hA : 1≤A) (hA' : (A^2)^(3*M)≤(N:ℝ)) (hθ : 0≤θ) (hβ : 0≤β)
    (hcut : 1≤(N:ℝ)^(M-2)*((m₀-3*(n:ℝ))/m₀)^(2*M))
    (hsmall : ∀ i<n,
      let k := (bflOuterEdges l y).card
      let h := (bflOuterFree l.last y).card
      let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
      let p (u : ℕ) := (m₀-3*(u:ℝ))/m₀
      θ*(3*k*(C*((N:ℝ)^h*(p i)^k)/A)+1)≤(p (i+1))^k)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e∈G,e.1<e.2 ∧ e.2<N) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) :
    let k := (bflOuterEdges l y).card
    let h := (bflOuterFree l.last y).card
    let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
    let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
    let p (i : ℕ) := m i/m₀
    let scale (i : ℕ) := (p i)^k
    let score (z : TrackingState) := (bflOuterRootedCopies l y N rho z.graph:ℝ)/scale z.index
    let P (i : ℕ) := C*((N:ℝ)^h*scale i)/A
    let J (i : ℕ) := 3*k*P i+1
    let L (i : ℕ) := (1-δ)*(K*(m i)^2)*(m i)/3
    let r (i : ℕ) := 2*δ*(K*(m i)^2)
    let H (i : ℕ) := (score s+β)*scale i
    let D (i : ℕ) := 3*k*H i/m i+H i*k*r i/L i
    let B (i : ℕ) := (H i*(k*r i+(k.choose 2:ℝ))/L i+H i*(k.choose 2:ℝ)*(3/m i)^2)/scale (i+1)
    let pins := bflOuterEdges l y ×ˢ bflHostEdgeRoster N
    let e := 2*δ*(Real.log m₀-Real.log (m n))+(j*k:ℕ)/(K*(m n)^2)+3/(m n)
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ β≤|score z-score s|) n s ≤
      2*Real.exp (-θ*β+∑ i∈Finset.range n,(θ*B i+θ^2*J i*D i/(scale (i+1))^2))+
        (n+1:ℝ)*(pins.card:ℝ)*Real.exp ((j*k:ℕ)*e)*(1/A)^j := by
  dsimp only
  let k := (bflOuterEdges l y).card
  let h := (bflOuterFree l.last y).card
  let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
  let m (i : ℕ) := m₀-3*((min i n:ℕ):ℝ)
  let p (i : ℕ) := m i/m₀
  let scale (i : ℕ) := (p i)^k
  let P (i : ℕ) := C*((N:ℝ)^h*scale i)/A
  let L (i : ℕ) := (1-δ)*(K*(m i)^2)*(m i)/3
  let r (i : ℕ) := 2*δ*(K*(m i)^2)
  let pins := bflOuterEdges l y ×ˢ bflHostEdgeRoster N
  let Emax := 2*δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))+
    (j*k:ℕ)/(K*(m₀-3*(n:ℝ))^2)+3/(m₀-3*(n:ℝ))
  let ε := (n+1:ℝ)*(pins.card:ℝ)*Real.exp ((j*k:ℕ)*Emax)*(1/A)^j
  have hm₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hm' (i : ℕ) : 3<m i := by
    have H : ((min i n:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast min_le_right i n
    dsimp [m]
    linarith
  have hp (i : ℕ) : 0<p i := div_pos (by have H := hm' i; linarith) hm₀
  have hS (i : ℕ) : 0<scale i := pow_pos (hp i) _
  have hP (i : ℕ) : 0≤P i := by
    have hA₀ : 0<A := by linarith
    dsimp only [P,C]
    exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hS i).le)) hA₀.le
  have hL (i : ℕ) : 0<L i := by
    have H : 0<1-δ := by linarith
    have H' : 0<m i := by have H := hm' i; linarith
    dsimp only [L]
    positivity
  have hr (i : ℕ) : 0≤r i := by dsimp only [r]; positivity
  have hScale (i : ℕ) (hi : i<n) : scale (i+1)=scale i*(1-3/m i)^k := by
    have hmi : 0<m i := by have H := hm' i; linarith
    have h : m (i+1)=m i-3 := by dsimp [m]; rw [min_eq_left hi.le,min_eq_left hi]; push_cast; ring
    dsimp only [scale,p]
    rw [h,←mul_pow]
    congr 1
    field_simp [hm₀.ne',hmi.ne']

  have hsm (i : ℕ) (hi : i<n) : θ*(3*k*P i+1)≤scale (i+1) := by
    simpa only [P,scale,p,m,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)] using hsmall i hi
  have hgood (i G) (H : good i G) := by
    obtain ⟨hnd,hm,hne,hshape,hrows⟩ := hg i G H
    exact And.intro hnd (And.intro hm (And.intro hne
      (And.intro (fun e he => (hshape e he).1) hrows)))
  have hpins := bflOuter_pin_uniform_real M hM w l ht hB hmax y hy hye N rho T good s
    m₀ δ K A Emax n j hs hN (by linarith) hδ hK hA hA'
    (fun i hi => early_cutoff_monotone m₀ N M n i hi (by linarith) (by positivity) hcut)
    (fun i hi => early_mass_error_max m₀ δ K (j*k) n i hi (by linarith) hδ hK) hgood
  have hpin : trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index≤n ∧ ¬¬good z.index z.graph ∧ ∃ ed∈bflOuterEdges l y,
        ∃ e∈bflHostEdgeRoster N,P z.index≤((bflOuterPinnedCopies l y N rho z.graph ed e).card:ℝ))
      n s≤ε := by
    apply (trackingHit_mono T ∅ _ _ _ ?_ _ _).trans hpins
    intro z hz
    obtain ⟨hi,hg,ed,hed,e,he,hb⟩ := hz
    refine ⟨(z.index,(ed,e)),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨hed,he⟩⟩,rfl,Classical.byContradiction hg,?_⟩
    simpa only [P,scale,p,m,min_eq_left hi] using hb
  have H := bflOuter_two_sided_given_pin_guard l
    ((ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) ht).1) y N rho T
    (fun z => ¬good z.index z.graph) m scale L r P θ β ε n s hs hθ hβ hm' hS hScale hL hr hP hsm
    (by
      intro z hz hi hA
      have hg' := Classical.byContradiction hz
      obtain ⟨hnd,hmG,_,hshape,hrows⟩ := hg z.index z.graph hg'
      have hmEq : m z.index=m₀-3*(z.index:ℝ) := by dsimp [m]; rw [min_eq_left hi.le]
      have HH := actual_codegree_relative_floor_center T z.graph (m z.index)
        (K*(m z.index)^2) δ (by have hh := hm' z.index; linarith)
        (hmEq.symm ▸ hmG) (by rw [hmEq]; exact hrows)
      refine ⟨hnd,HH.1,HH.2,?_⟩
      intro u hu e he
      obtain ⟨_,huE,_⟩ := Finset.mem_filter.mp hu
      have h := hshape e (eligible_iff_edges.mp huE e ((mem_offerEdges _ _).mp he))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (h.1.trans h.2),Finset.mem_range.mpr h.2⟩,h.1.le⟩)
    hpin
  simpa only [m,p,scale,P,C,L,r,ε,Emax,pins,min_self] using H

end JSP960.RemovalTerminalLaw
