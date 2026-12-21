module

public import TrueFourCycleNativePhysicalDeadlines
public import BookJointSurvivalCommonFuel
@[expose] public section

/-! At a common raw-depth bound, a true named port has one stable
gate-free death time per resource. For a child pair the removed
parent is the only triangle containing both resources, so the
outside scan splits exactly on the same physical bank. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

def outsideSingleCall (ban : Finset Offer) (B' : ℕ) (e : HostEdge g) :
    Call Unit g (trimOffers os ban) B' := rootCall () {e}

@[simp] theorem outside_single_focus (ban : Finset Offer) (B' : ℕ) (e : HostEdge g) :
    (physicalCall (outsideSingleCall (os:=os) ban B' e)).focus={e.val} := by
  simp [outsideSingleCall,rootCall,physicalCall,physicalFocus]

@[simp] theorem outside_single_parent (ban : Finset Offer) (B' : ℕ) (e : HostEdge g) :
    (physicalCall (outsideSingleCall (os:=os) ban B' e)).parent=none := rfl

def actualOutsideResourceDeath (p : OfferType os→ℝ) (ban : Finset Offer) (B' d : ℕ)
    (u : ℝ) (e : Edge) : ℝ :=
  if h : e∈g.toFinset then actualDeathBound
    (fun a=>p (thinType ban a)) d (outsideSingleCall ban B' (⟨e,h⟩ : HostEdge g)) u else u

theorem trimmed_parent_gone_of_none_or_banned (ban : Finset Offer) (c : Call Root g os B)
    (h : (physicalCall c).parent=none ∨ ∃ o, (physicalCall c).parent=some o ∧ o∈ban) :
    (physicalCall (trimPhysicalReset ban B' c)).parent=none := by
  change c.parent.map Subtype.val=none ∨ ∃ o,c.parent.map Subtype.val=some o ∧ o∈ban at h
  change (trimPhysicalParent ban c.parent).map Subtype.val=none
  cases he : c.parent with
  | none => rfl
  | some o =>
    obtain ⟨x,hx,hb⟩ := h.resolve_left (by simp [he])
    have hp : o.val=x := by simpa [he] using hx
    simp [trimPhysicalParent, hp.symm ▸ hb]

def ActualCorePort (ban : Finset Offer) (c : Call Root g os B) : Prop :=
  (∃ e : HostEdge g,(physicalCall c).focus={e.val} ∧
    ((physicalCall c).parent=none ∨ ∃ o,(physicalCall c).parent=some o ∧ o∈ban)) ∨
  (∃ (e f : HostEdge g) (T : Offer),e.val≠f.val ∧
    e.val∈faceEdges T ∧ f.val∈faceEdges T ∧ T∈ban ∧
    (physicalCall c).focus={e.val,f.val} ∧ (physicalCall c).parent=some T)

set_option maxHeartbeats 1300000 in
theorem stable_outside_single_resource_death
    (p : OfferType os→ℝ) (ban : Finset Offer) (d : ℕ) (u : ℝ)
    (e : HostEdge g)
    (hShallow : ¬RawReach (fun a : Address Unit g (trimOffers os ban) B'=>p (thinType ban a.2))
      catalog nextCall (d+1) (outsideSingleCall ban B' e) u)
    (k : ℕ) (hk : d+1≤k) (t : ℝ) (ht : t<u)
    (hTie : ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠t) :
    (timed (fun a=>p (thinType ban a.2)) catalog nextCall k (outsideSingleCall ban B' e) t).2=true ↔
      t<actualOutsideResourceDeath (g:=g) p ban B' d u e.val := by
  classical
  let get (a : Address Unit g (trimOffers os ban) B') := p (thinType ban a.2)
  have hLocal : ¬RawReach get catalog nextCall (d+1) (outsideSingleCall ban B' e) t :=
    fun h=>hShallow (rawReach_mono_cut get catalog nextCall (d+1) _ ht.le h)
  rw [timed_agrees_above_raw_bound get catalog nextCall (d+1) k (d+1) _ t hk le_rfl hLocal]
  unfold actualOutsideResourceDeath
  rw [dif_pos e.property]
  exact actual_timed_survivors_lt_death_bound (fun a=>p (thinType ban a)) d
    (outsideSingleCall ban B' e) u t ht (fun he => by
      obtain ⟨o,_,hpiv,_⟩ :=
        (mem_actual_killer_times (fun a=>p (thinType ban a)) d (outsideSingleCall ban B' e) t).mp he
      exact hTie o.2 hpiv)

set_option maxHeartbeats 1800000 in
theorem stable_actual_trimmed_port_resource_deaths
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p)
    (ban : Finset Offer) (d : ℕ) (u : ℝ)
    (hShallow : ∀ e : HostEdge g,
      ¬RawReach (fun a : Address Unit g (trimOffers os ban) B'=>p (thinType ban a.2))
        catalog nextCall (d+1) (outsideSingleCall ban B' e) u)
    (k : ℕ) (hk : d+1≤k) (c : Call Root g os B) (hc : ActualCorePort ban c)
    (t : ℝ) (ht : t<u) (hTie : ∀ a : OfferType (trimOffers os ban),p (thinType ban a)≠t) :
    (timed (fun a=>p (thinType ban a.2)) catalog nextCall k (trimPhysicalReset ban B' c) t).2=true ↔
      ∀ e∈(physicalCall c).focus,t<actualOutsideResourceDeath (g:=g) p ban B' d u e := by
  classical
  let p' (a : OfferType (trimOffers os ban)) := p (thinType ban a)
  have hp' : Function.Injective p' := fun a b h => Subtype.ext
    (show a.val=b.val from congrArg (fun T : OfferType os=>T.val) (hp h))
  have hinit' : ∀ T∈trimOffers os ban,Eligible g T :=
    fun T hT=>hinit T ((mem_trim_iff os ban T).mp hT).1
  rcases hc with ⟨e,he,hP⟩|⟨e,f,T,hef,hEt,hFt,hGone,hF,hP⟩
  · have hParent := trimmed_parent_gone_of_none_or_banned (B':=B') ban c hP
    have hShape : physicalCall (trimPhysicalReset ban B' c)=physicalCall (outsideSingleCall (os:=os) ban B' e) := by
      have hf : (physicalCall (trimPhysicalReset ban B' c)).focus =
          (physicalCall (outsideSingleCall (os:=os) ban B' e)).focus :=
        he.trans (outside_single_focus ban B' e).symm
      have hp₀ : (physicalCall (trimPhysicalReset ban B' c)).parent =
          (physicalCall (outsideSingleCall (os:=os) ban B' e)).parent := hParent
      cases h₁ : physicalCall (trimPhysicalReset ban B' c)
      cases h₂ : physicalCall (outsideSingleCall (os:=os) ban B' e)
      simp_all
    have heq := (equal_physical_call_reads_and_bit hinit' p' hp'
      (trimPhysicalReset ban B' c) (outsideSingleCall ban B' e) hShape k t).2
    rw [heq,stable_outside_single_resource_death p ban d u e (hShallow e) k hk t ht hTie,he]
    simp
  · have hk0 : k≠0 := by omega
    cases k with
    | zero => contradiction
    | succ k =>
      have hParent := trimmed_parent_gone_of_none_or_banned (B':=B') ban c (Or.inr ⟨T,hP,hGone⟩)
      have hGone' : T∉trimOffers os ban := fun h=>(mem_trim_iff os ban T).mp h |>.2 hGone
      have hPair := trimmed_paired_physical_survival_iff_singletons hinit' p' hp'
        (trimPhysicalReset ban B' c) (outsideSingleCall ban B' e) (outsideSingleCall ban B' f)
        e.val f.val T hef hEt hFt hGone' hF
        (outside_single_focus ban B' e) (outside_single_focus ban B' f)
        hParent.symm hParent.symm k t
      rw [hPair,stable_outside_single_resource_death p ban d u e (hShallow e) (k+1) hk t ht hTie,
        stable_outside_single_resource_death p ban d u f (hShallow f) (k+1) hk t ht hTie,hF]
      simp [Finset.forall_mem_insert]

end
end JSP960.TrueFourCycle

