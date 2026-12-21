module

public import RemovalTerminalLawEarlyTrackingExtensionAdvance
public import RemovalTerminalLawEarlyTrackingCenteredExtension
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Attach a real triangle at the designated role, sharing exactly that
tested resource with the current occurrence. -/
noncomputable def extendRosterOnRole {I : Type*} (R : Finset I)
    (S : I→Finset Edge) (role : I→Edge) (T : Finset Offer) : Finset (I×Offer) :=
  (R ×ˢ T).filter (fun xu => role xu.1∈S xu.1 ∧ role xu.1∈xu.2.edges ∧
    ∀ f∈S xu.1, f≠role xu.1 → f∉xu.2.edges)

noncomputable def extendTester {I : Type*} (S : I→Finset Edge) (xu : I×Offer) : Finset Edge :=
  S xu.1 ∪ offerEdges xu.2

theorem live_extendRosterOnRole_iff {I : Type*} (R : Finset I)
    (S : I→Finset Edge) (role : I→Edge) (T : Finset Offer) (g : Graph) (x : I) (u : Offer) :
    (x,u) ∈ liveRootedExtensions (extendRosterOnRole R S role T) (extendTester S) g ↔
      x ∈ liveRootedExtensions R S g ∧ role x∈S x ∧
      u ∈ extendOnRealRole T g (S x) (role x) := by
  classical
  simp only [liveRootedExtensions,extendRosterOnRole,extendTester,extendOnRealRole,
    trackingWedges,Finset.mem_filter,Finset.mem_product,Finset.mem_union]
  simp only [eligible_iff_edges,←mem_offerEdges]
  constructor
  · rintro ⟨⟨⟨hx,hu⟩,hr,hm,hn⟩,ht⟩
    exact ⟨⟨hx,fun f hf => ht f (Or.inl hf)⟩,hr,⟨⟨hu,fun f hf => ht f (Or.inr hf),hm⟩,hn⟩⟩
  · rintro ⟨⟨hx,hk⟩,hr,⟨⟨hu,ht,hm⟩,hn⟩⟩
    refine ⟨⟨⟨hx,hu⟩,hr,hm,hn⟩,?_⟩
    intro f hf
    exact hf.elim (hk f) (ht f)

theorem live_extendRosterOnRole_card_step {I : Type*} (R : Finset I)
    (S : I→Finset Edge) (role : I→Edge) (T : Finset Offer) (g : Graph) (k : ℕ)
    (hk : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k) :
    ∀ xu∈liveRootedExtensions (extendRosterOnRole R S role T) (extendTester S) g,
      (extendTester S xu).card=k+2 := by
  intro xu hxu
  obtain ⟨x,u⟩ := xu
  obtain ⟨hx,hr,hu⟩ := (live_extendRosterOnRole_iff R S role T g x u).mp hxu
  change (S x∪offerEdges u).card=_
  rw [extension_advance_twoEdges T g (S x) (role x) hr u hu,hk x hx]

theorem live_extendRosterOnRole_card {I : Type*} (R : Finset I)
    (S : I→Finset Edge) (role : I→Edge) (T : Finset Offer) (g : Graph)
    (hr : ∀ x ∈ liveRootedExtensions R S g, role x∈S x) :
    (liveRootedExtensions (extendRosterOnRole R S role T) (extendTester S) g).card =
      ∑ x ∈ liveRootedExtensions R S g, (extendOnRealRole T g (S x) (role x)).card := by
  classical
  let W := liveRootedExtensions R S g
  let Y := liveRootedExtensions (extendRosterOnRole R S role T) (extendTester S) g
  have hproj : ∀ xu∈Y,xu.1∈W := by
    rintro ⟨x,u⟩ hy
    exact ((live_extendRosterOnRole_iff R S role T g x u).mp hy).1
  change Y.card=_
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) hproj]
  apply Finset.sum_congr rfl
  intro x hx
  have hmem (xu : I×Offer) : xu∈Y.filter (fun y => y.1=x) ↔
      xu.1=x ∧ xu.2∈extendOnRealRole T g (S x) (role x) := by
    obtain ⟨y,u⟩ := xu
    rw [Finset.mem_filter,live_extendRosterOnRole_iff]
    constructor
    · rintro ⟨⟨_,_,ht⟩,rfl⟩
      exact ⟨rfl,ht⟩
    · rintro ⟨rfl,ht⟩
      exact ⟨⟨hx,hr y hx,ht⟩,rfl⟩
  apply Finset.card_bij (fun xu _ => xu.2)
  · intro xu hxu
    exact ((hmem xu).mp hxu).2
  · intro a ha b hb hab
    exact Prod.ext (((hmem a).mp ha).1.trans ((hmem b).mp hb).1.symm) hab
  · intro u hu
    exact ⟨(x,u),(hmem (x,u)).mpr ⟨rfl,hu⟩,rfl⟩

/-- Any anchored weighted codegree term is the live count of the one-step
advanced family, with explicit finite-depth collision loss. -/
theorem live_extendRoster_signed_error {I : Type*} (R : Finset I)
    (S : I→Finset Edge) (role : I→Edge) (T : Finset Offer) (g : Graph) (k : ℕ) (c : ℝ)
    (hk : ∀ x ∈ liveRootedExtensions R S g, (S x).card=k)
    (hr : ∀ x ∈ liveRootedExtensions R S g, role x∈S x) :
    let W := liveRootedExtensions R S g;
    let Z := ((liveRootedExtensions (extendRosterOnRole R S role T) (extendTester S) g).card:ℝ);
    let P := ∑ x ∈ W, (((trackingWedges T g (role x)).card:ℝ)-c);
    0 ≤ P-(Z-c*(W.card:ℝ)) ∧ P-(Z-c*(W.card:ℝ)) ≤ ((k-1:ℕ):ℝ)*(W.card:ℝ) := by
  let W := liveRootedExtensions R S g
  have hc := live_extendRosterOnRole_card R S role T g hr
  dsimp only
  rw [hc,Nat.cast_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have he : (∑ x ∈ W, ((trackingWedges T g (role x)).card:ℝ))-(W.card:ℝ)*c -
      ((∑ x ∈ W, ((extendOnRealRole T g (S x) (role x)).card:ℝ))-c*(W.card:ℝ)) =
      ∑ x ∈ W, (((trackingWedges T g (role x)).card:ℝ)-((extendOnRealRole T g (S x) (role x)).card:ℝ)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  constructor
  · apply Finset.sum_nonneg
    intro x _
    apply sub_nonneg.mpr
    exact_mod_cast (extension_advance_count T g (S x) (role x)).1
  calc
    _ ≤ ∑ _x ∈ W, ((k-1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := (extension_advance_count T g (S x) (role x)).2
      rw [Finset.card_erase_of_mem (hr x hx),hk x hx] at h
      have hh : ((trackingWedges T g (role x)).card:ℝ) ≤
          ((extendOnRealRole T g (S x) (role x)).card:ℝ)+((k-1:ℕ):ℝ) := by exact_mod_cast h
      linarith only [hh]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end JSP960.RemovalTerminalLaw
