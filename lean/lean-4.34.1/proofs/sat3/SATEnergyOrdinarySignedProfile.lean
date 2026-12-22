module

public import SATEnergySocketWords
@[expose] public section

/-!
Ordinary iid signed clause-slot words have no auxiliary per-variable incidence order.
The actual exact, unaugmented conditioning class is the census of the two signed
multiplicities C(v,false), C(v,true). It is precisely an orbit under independent
permutations of variable names and clause slots, even when a clause repeats a variable.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

variable {V L : Type} [Finite V] [Finite L]

def signedOwnerProfile (w : L → V×Bool) (v : V) : Bool→ℕ :=
  fun b => Nat.card {l // w l = (v,b)}

def signedOwnerCensus (w : L → V×Bool) (p : Bool→ℕ) : ℕ :=
  Nat.card {v // signedOwnerProfile w v = p}

def signedSlotRelabel (pi : Equiv.Perm V) (tau : Equiv.Perm L) (w : L→V×Bool) : L→V×Bool :=
  fun l => (pi (w (tau l)).1,(w (tau l)).2)

def equiv_of_equal_fiber_card {T S : Type} [Finite T] (f g : T→S)
    (h : ∀ s, Nat.card {t // f t = s} = Nat.card {t // g t = s}) : Equiv.Perm T :=
  Equiv.ofFiberEquiv (f := f) (g := g) (fun s => by
    letI : Fintype {t // f t=s} := Fintype.ofFinite _
    letI : Fintype {t // g t=s} := Fintype.ofFinite _
    exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h s))

theorem equiv_of_equal_fiber_card_maps {T S : Type} [Finite T] (f g : T→S)
    (h : ∀ s, Nat.card {t // f t = s} = Nat.card {t // g t = s}) (t : T) :
    g (equiv_of_equal_fiber_card f g h t) = f t :=
  Equiv.ofFiberEquiv_map (f := f) (g := g) _ t

theorem exists_perm_of_fiber_card_eq {T S : Type} [Finite T] (f g : T→S)
    (h : ∀ s, Nat.card {t // f t = s} = Nat.card {t // g t = s}) :
    ∃ pi : Equiv.Perm T, ∀ t, g (pi t)=f t :=
  ⟨equiv_of_equal_fiber_card f g h,equiv_of_equal_fiber_card_maps f g h⟩

def signedSlotRelabel_fiber (pi : Equiv.Perm V) (tau : Equiv.Perm L) (w : L→V×Bool)
    (v : V) (b : Bool) :
    {l // signedSlotRelabel pi tau w l = (v,b)} ≃ {l // w l = (pi.symm v,b)} where
  toFun l := ⟨tau l, by
    have he := l.property
    change (pi (w (tau l)).1,(w (tau l)).2)=(v,b) at he
    have hh : (w (tau l)).2=b := congrArg (fun z : V×Bool => z.2) he
    exact Prod.ext (by simpa using congrArg pi.symm (congrArg (fun z : V×Bool => z.1) he)) hh⟩
  invFun l := ⟨tau.symm l,by
    change (pi (w (tau (tau.symm l))).1,(w (tau (tau.symm l))).2)=(v,b)
    rw [tau.apply_symm_apply,l.property]
    exact Prod.ext (pi.apply_symm_apply v) rfl⟩
  left_inv l := Subtype.ext (tau.symm_apply_apply l)
  right_inv l := Subtype.ext (tau.apply_symm_apply l)

omit [Finite V] [Finite L] in
theorem signedSlotRelabel_profile (pi : Equiv.Perm V) (tau : Equiv.Perm L) (w : L→V×Bool)
    (v : V) : signedOwnerProfile (signedSlotRelabel pi tau w) v = signedOwnerProfile w (pi.symm v) := by
  funext b
  exact Nat.card_congr (signedSlotRelabel_fiber pi tau w v b)

omit [Finite V] [Finite L] in
theorem signedSlotRelabel_census (pi : Equiv.Perm V) (tau : Equiv.Perm L) (w : L→V×Bool)
    (p : Bool→ℕ) : signedOwnerCensus (signedSlotRelabel pi tau w) p = signedOwnerCensus w p := by
  unfold signedOwnerCensus
  refine Nat.card_congr
    { toFun := fun v => ⟨pi.symm v,(signedSlotRelabel_profile pi tau w v).symm.trans v.property⟩
      invFun := fun v => ⟨pi v, by rw [signedSlotRelabel_profile,pi.symm_apply_apply]; exact v.property⟩
      left_inv := fun v => Subtype.ext (pi.apply_symm_apply v)
      right_inv := fun v => Subtype.ext (pi.symm_apply_apply v) }

theorem signedOwnerCensus_eq_iff_relabel (w z : L→V×Bool) :
    (∀ p,signedOwnerCensus w p = signedOwnerCensus z p) ↔
    ∃ pi tau,signedSlotRelabel pi tau w = z := by
  constructor
  · intro h
    have h' : ∀ p : Bool→ℕ, Nat.card {v // signedOwnerProfile w v = p} =
        Nat.card {v // signedOwnerProfile z v = p} := h
    obtain ⟨pi,hpi⟩ := exists_perm_of_fiber_card_eq (signedOwnerProfile w) (signedOwnerProfile z) h'
    let u := signedSlotRelabel pi (Equiv.refl L) w
    have hU (v : V) : signedOwnerProfile u v = signedOwnerProfile z v := by
      change signedOwnerProfile (signedSlotRelabel pi (Equiv.refl L) w) v = _
      rw [signedSlotRelabel_profile]
      rw [← hpi,pi.apply_symm_apply]
    have hF (s : V×Bool) : Nat.card {l // z l=s} = Nat.card {l // u l=s} := by
      rcases s with ⟨v,b⟩
      exact (congrFun (hU v) b).symm
    obtain ⟨tau,htau⟩ := exists_perm_of_fiber_card_eq z u hF
    exact ⟨pi,tau,funext htau⟩
  · rintro ⟨pi,tau,rfl⟩ p
    exact (signedSlotRelabel_census pi tau w p).symm

#print axioms signedSlotRelabel_profile
#print axioms signedSlotRelabel_census
#print axioms signedOwnerCensus_eq_iff_relabel
end Response.SATModel.EnergyBridge
