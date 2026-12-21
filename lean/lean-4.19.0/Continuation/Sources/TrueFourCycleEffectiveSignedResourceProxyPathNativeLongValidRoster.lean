module

public import TrueFourCycleEffectiveSignedResourceProxyPathCoarseClosedRosterCount
public import TrueFourCycleNativeOwnedCoreRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

abbrev EffectiveProxyLongConeIndex (N k : ℕ) (g : Graph) (F : Finset Offer) :=
  Σ _T : CutFace F,Σ _v : GraphVertex g, ↥(nativeBoundedConeWords N (k+2))

def effectiveProxyLongConeValid
    {N k : ℕ} {g : Graph} {F : Finset Offer} (first : CutFace F→Edge)
    (x : EffectiveProxyLongConeIndex N k g F) : Prop :=
  (OwnedMarkedCore.cone x.2.1.val (k+2) x.2.2.val).valid x.1.val g (first x.1)

theorem effective_proxy_native_valid_center_in_graph
    {g : Graph} {T : Offer} {e : Edge} {L v : ℕ} {xs : Fin (L+1)↪ℕ}
    (hx : (OwnedMarkedCore.cone v L xs).valid T g e) : v∈graphEndpoints g := by
  have hS : coneSpoke v xs 0∈conePathCore v xs :=
    mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(0:Fin (L+1)),mem_univ _,rfl⟩))
  rw [←hx.2.2.2.2.1] at hS
  have hG : edge v (xs 0)∈g.toFinset := (mem_filter.mp hS).1
  change v∈g.toFinset.image Prod.fst∪g.toFinset.image Prod.snd
  by_cases hh : v≤xs 0
  · exact mem_union_left _ (mem_image.mpr ⟨edge v (xs 0),hG,min_eq_left hh⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨edge v (xs 0),hG,max_eq_left (le_of_not_ge hh)⟩)

set_option maxHeartbeats 6800000 in
/-- Literal accepted seed+anchor+named-word roster at any length,
with the first root chosen as a deterministic function of each
seed. Every valid entry has a distinct physical path. Thus one
such root assignment costs at most N²(2D)^L; if several assignments
are needed, they stay in a separate finite outer sum. -/
theorem effective_proxy_native_valid_roster_weighted_count
    (N k : ℕ) (g : Graph) (F : Finset Offer) (first : CutFace F→Edge)
    {D : ℝ} (hD : 0<D) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N) (hV : Fintype.card (GraphVertex g)≤N)
    (hRow : ∀ u : GraphVertex g,∀ x,∑ y,effectivePhysicalLink g u D x y≤2) :
    let X := EffectiveProxyLongConeIndex N k g F
    let J := (univ : Finset X).filter (effectiveProxyLongConeValid first)
    ((J.card:ℝ)*(D⁻¹)^(k+2))≤(N:ℝ)^2*2^(k+2:ℕ) := by
  classical
  intro X J
  let seed (x : ↑J) := x.val.1.val
  let ctr (x : ↑J) := x.val.2.1
  let word (x : ↑J) := x.val.2.2.val
  have hVal (x : ↑J) : (OwnedMarkedCore.cone (ctr x).val (k+2) (word x)).valid
      (seed x) g (first x.val.1) := (mem_filter.mp x.property).2
  have hI : Function.Injective (fun x : ↑J=>(seed x,ctr x,word x)) := by
    rintro ⟨⟨T,u,xs⟩,hv⟩ ⟨⟨T',u',xs'⟩,hv'⟩ h
    have hT : T=T' := Subtype.ext (congrArg Prod.fst h)
    have hu : u=u' := congrArg (fun y : Offer×GraphVertex g×(Fin (k+3)↪ℕ)=>y.2.1) h
    have hx : xs=xs' := Subtype.ext (congrArg
      (fun y : Offer×GraphVertex g×(Fin (k+3)↪ℕ)=>y.2.2) h)
    subst T'
    subst u'
    subst xs'
    rfl
  obtain ⟨e⟩ := effective_proxy_native_cone_wheel_injection hD.ne'
    seed ctr word (fun x=>first x.val.1) hVal hI
  have hCount : (J.card:ℝ)≤Fintype.card (effectivePhysicalClosedPath g k D) := by
    exact_mod_cast (show J.card≤Fintype.card (effectivePhysicalClosedPath g k D) by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e e.injective)
  exact (mul_le_mul_of_nonneg_right hCount (by positivity)).trans
    (effective_proxy_closed_roster_weighted_count N k g hD hSort hN hV hRow)

#print axioms effective_proxy_native_valid_roster_weighted_count
end
end JSP960.TrueFourCycle
