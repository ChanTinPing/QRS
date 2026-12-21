module

public import RemovalTerminalLawEarlyTrackingBFLRoleOuterFibres
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

def bflOuterRoleEdges {N : ℕ} (a b : Fin N) (g : Graph) : Finset Edge :=
  g.toFinset.filter fun e => e.1≠a.val ∧ e.1≠b.val ∧ e.2≠a.val ∧ e.2≠b.val

theorem bflOuterRole_oriented_sum {N : ℕ} (a b : Fin N) (g : Graph)
    (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N) (w : Edge→ℝ) :
    (∑ u∈bflOuterRolePool a b g,w (canonicalEdge u.1.val u.2.val))=
      2*(∑ e∈bflOuterRoleEdges a b g,w e) := by
  classical
  let P := bflOuterRolePool a b g
  let E := bflOuterRoleEdges a b g
  let p (u : Fin N×Fin N) := canonicalEdge u.1.val u.2.val
  have Hmaps : ∀ u∈P,p u∈E := by
    intro u hu
    obtain ⟨_,ha,hb,hc,hd,huv,hE⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr hE,?_⟩
    dsimp [p,canonicalEdge]
    by_cases H : u.1.val≤u.2.val
    · simpa only [min_eq_left H,max_eq_right H] using And.intro (fun hh => ha (Fin.ext hh))
        (And.intro (fun hh => hb (Fin.ext hh)) (And.intro (fun hh => hc (Fin.ext hh)) (fun hh => hd (Fin.ext hh))))
    · have H' : u.2.val≤u.1.val := by omega
      simpa only [min_eq_right H',max_eq_left H'] using And.intro (fun hh => hc (Fin.ext hh))
        (And.intro (fun hh => hd (Fin.ext hh)) (And.intro (fun hh => ha (Fin.ext hh)) (fun hh => hb (Fin.ext hh))))
  change (∑ u∈P,w (p u))=2*(∑ e∈E,w e)
  rw [←Finset.sum_fiberwise_of_maps_to Hmaps,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hE,ha,hb,hc,hd⟩ := Finset.mem_filter.mp he
  have he' : e∈g := List.mem_toFinset.mp hE
  have hv := hg e he'
  let x : Fin N := ⟨e.1, hv.1.trans hv.2⟩
  let y : Fin N := ⟨e.2,hv.2⟩
  have hxy : x≠y := by intro H; exact hv.1.ne (congrArg Fin.val H)
  have H₁ : p (x,y)=e := by
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left hv.1.le,max_eq_right hv.1.le]
  have H₂ : p (y,x)=e := by
    change (min e.2 e.1,max e.2 e.1)=e
    rw [min_eq_right hv.1.le,max_eq_left hv.1.le]
  have Hfin : (P.filter fun u => p u=e)={(x,y),(y,x)} := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨_,h⟩
      rcases finitePin_canonicalEdge_eq_roles _ _ _ _ (h.trans H₁.symm) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact Or.inl (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      · exact Or.inr (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
    · rintro (rfl|rfl)
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun H => ha (congrArg Fin.val H),
          fun H => hb (congrArg Fin.val H),fun H => hc (congrArg Fin.val H),
          fun H => hd (congrArg Fin.val H),hxy,by change p (x,y)∈g; rwa [H₁]⟩,H₁⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun H => hc (congrArg Fin.val H),
          fun H => hd (congrArg Fin.val H),fun H => ha (congrArg Fin.val H),
          fun H => hb (congrArg Fin.val H),Ne.symm hxy,by change p (y,x)∈g; rwa [H₂]⟩,H₂⟩
  rw [Hfin]
  have hequiv : (x,y)∉({(y,x)} : Finset (Fin N×Fin N)) := by
    simp only [Finset.mem_singleton]
    exact fun hh => hxy (congrArg Prod.fst hh)
  rw [Finset.sum_insert hequiv,Finset.sum_singleton,H₁,H₂]
  ring

theorem finite_complement_mean_error {I : Type*} [DecidableEq I] (E G : Finset I)
    (hGE : G⊆E) (hG : G.Nonempty) (f : I→ℝ) (μ r : ℝ)
    (hμ : (∑ e∈E,f e)=(E.card:ℝ)*μ)
    (hr : ∀ e∈E,|f e-μ|≤r) :
    |(∑ e∈G,f e)/(G.card:ℝ)-μ|≤((E \ G).card:ℝ)*r/(G.card:ℝ) := by
  let Bad := E \ G
  have hN : (0:ℝ)<G.card := by exact_mod_cast Finset.card_pos.mpr hG
  have hz : (∑ e∈E,(f e-μ))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hμ,sub_self]
  have hsum : (∑ e∈G,(f e-μ))+(∑ e∈Bad,(f e-μ))=0 := by
    rw [←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hGE]
    exact hz
  have hMean : (∑ e∈G,f e)/(G.card:ℝ)-μ=(∑ e∈G,(f e-μ))/(G.card:ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp [hN.ne']
  have hNeg : (∑ e∈G,(f e-μ))=-(∑ e∈Bad,(f e-μ)) := by linarith only [hsum]
  rw [hMean,hNeg,abs_div,abs_neg,abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  calc
    _ ≤ ∑ e∈Bad,|f e-μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e∈Bad,r := Finset.sum_le_sum fun e he => hr e (Finset.mem_sdiff.mp he).1
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem bflOuterRole_average_center {N : ℕ} (a b : Fin N) (g : Graph)
    (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N) (hG : (bflOuterRoleEdges a b g).Nonempty)
    (T : Finset Offer) (r : ℝ)
    (hrow : ∀ e∈g.toFinset,
      |((trackingWedges T g e).card:ℝ)-3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)|≤r) :
    let P := bflOuterRolePool a b g
    let E := bflOuterRoleEdges a b g
    let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
    |(∑ u∈P,((trackingWedges T g (canonicalEdge u.1.val u.2.val)).card:ℝ))/(P.card:ℝ)-μ|≤
      ((g.toFinset \ E).card:ℝ)*r/(E.card:ℝ) := by
  let E := bflOuterRoleEdges a b g
  let P := bflOuterRolePool a b g
  let c (e : Edge) := ((trackingWedges T g e).card:ℝ)
  let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
  have hsub : E⊆g.toFinset := Finset.filter_subset _ _
  have hN' : 0<(E.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hG
  have hN : 0<(g.toFinset.card:ℝ) := hN'.trans_le (by exact_mod_cast Finset.card_le_card hsub)
  have hμ : (∑ e∈g.toFinset,c e)=(g.toFinset.card:ℝ)*μ := by
    dsimp [μ,c]
    rw [liveProposals_card_via_codegrees]
    field_simp [hN.ne']
  have hPC : (P.card:ℝ)=2*(E.card:ℝ) := by
    have H := bflOuterRole_oriented_sum a b g hg (fun _ => 1)
    simpa [Finset.sum_const,nsmul_eq_mul] using H
  change |_/(P.card:ℝ)-μ|≤_
  rw [bflOuterRole_oriented_sum a b g hg c,hPC]
  have HD : 2*(∑ e∈E,c e)/(2*(E.card:ℝ))=(∑ e∈E,c e)/(E.card:ℝ) := by
    field_simp [hN'.ne']

  rw [HD]
  exact finite_complement_mean_error g.toFinset E hsub hG c μ r hμ hrow

set_option maxHeartbeats 900000 in
theorem bflOuterRole_covariance_center (s : LadderState) (hs : LadderGood s)
    (y : ℕ) (hy : (y,s.last)∈s.edges) (hy₀ : 2≤y) (N : ℕ) (a b : Fin N) (g : Graph)
    (hE : bflOuterEdges s y=s.edges.erase (y,s.last)) (T : Finset Offer)
    (hg : ∀ e∈g,e.1<e.2 ∧ e.2<N) (hG : (bflOuterRoleEdges a b g).Nonempty)
    (r C δ : ℝ) (hr : 0≤r) (hδ : 0≤δ)
    (hrow : ∀ e∈g.toFinset,
      |((trackingWedges T g e).card:ℝ)-3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)|≤r)
    (hf : ∀ u∈bflOuterRolePool a b g,
      |(bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ)-C|≤δ) :
    let P := bflOuterRolePool a b g
    let E := bflOuterRoleEdges a b g
    let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    |bflRoleNumerator s hs.1 N a b T g (y,s.last)-μ*W|≤
       (P.card:ℝ)*r*δ+W*(((g.toFinset \ E).card:ℝ)*r/(E.card:ℝ)) := by
  classical
  let P := bflOuterRolePool a b g
  let E := bflOuterRoleEdges a b g
  let μ := 3*((liveProposals T g).card:ℝ)/(g.toFinset.card:ℝ)
  let W := (bflRootedCopies s hs.1 N a b g:ℝ)
  let X (u : Fin N×Fin N) := ((trackingWedges T g (canonicalEdge u.1.val u.2.val)).card:ℝ)
  let Y (u : Fin N×Fin N) := (bflOuterRootedCopies s y N (bflOuterRoleAnchors y a b u) g:ℝ)
  let R := bflRoleNumerator s hs.1 N a b T g (y,s.last)
  have hPC : (P.card:ℝ)=2*(E.card:ℝ) := by
    have H := bflOuterRole_oriented_sum a b g hg (fun _ => 1)
    simpa [Finset.sum_const,nsmul_eq_mul] using H
  have hEpos : 0<(E.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hG
  have hPpos : 0<(P.card:ℝ) := by rw [hPC]; positivity
  have hP : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPpos)
  have hX (u) (hu : u∈P) : |X u-μ|≤r := hrow _ (List.mem_toFinset.mpr
    (Finset.mem_filter.mp hu).2.2.2.2.2.2)
  have H := finite_uniform_covariance_le P hP X Y μ C r δ hr hδ hX hf
  have hx := bflOuterRole_weighted_sum s hs y hy hy₀ N a b g hE T
  have hy' := bflOuterRole_fibres_total s hs y hy hy₀ N a b g hE
  change R=∑ u∈P,X u*Y u at hx
  change W=∑ u∈P,Y u at hy'
  rw [←hx,←hy'] at H
  let ν := (∑ u∈P,X u)/(P.card:ℝ)
  have hH : |R-ν*W|≤(P.card:ℝ)*r*δ := by simpa only [ν,div_mul_eq_mul_div] using H
  have HM := bflOuterRole_average_center a b g hg hG T r hrow
  change |ν-μ|≤_ at HM
  have hw : 0≤W := by dsimp [W]; positivity
  change |R-μ*W|≤_
  calc
    _ = |(R-ν*W)+(ν-μ)*W| := by congr 1; ring
    _ ≤ |R-ν*W|+|(ν-μ)*W| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hw, mul_comm |ν - μ| W]
      exact add_le_add hH (mul_le_mul_of_nonneg_left HM hw)

end JSP960.RemovalTerminalLaw
