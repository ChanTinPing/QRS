module

public import RemovalTerminalLawEarlyTrackingBFLMomentPhysical
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

def exposedFreeMask {L H : Type*} [Fintype L] [DecidableEq L] [DecidableEq H]
    (R : Finset L) (V : Finset H) (f : L→H) : Finset L :=
  (Finset.univ \ R).filter fun x => f x∈V

def exposedTestEdges {L : Type*} [DecidableEq L]
    (E : Finset (L×L)) (R C : Finset L) : Finset (L×L) :=
  E.filter fun e => e.1∈R∪C ∧ e.2∈R∪C

set_option maxHeartbeats 800000 in
/-- Uniform weighted attachment sum at a fixed exposed host. The
overlap class is actual image overlap, not overlap in an abstract tuple. -/
theorem weighted_pin_attachments {L H G : Type*}
    [Fintype L] [Fintype H] [DecidableEq L] [DecidableEq H] [DecidableEq G]
    (R : Finset L) (V : Finset H) (E : Finset (L×L)) (W : Finset G)
    (rho : L→H) (A : Finset (L→H)) (I : (L→H)→(L×L)→G)
    (B : ℕ) (hB : 1≤B) (hV : V.card≤B)
    (p C : ℝ) (hp : 0≤p) (hp' : p≤1) (hC : 0≤C)
    (hR : ∀ f∈A,∀ j∈R,f j=rho j)
    (hI : ∀ f∈A,Set.InjOn (I f) ↑E)
    (hOld : ∀ f∈A,∀ e∈E,I f e∈W → f e.1∈V ∧ f e.2∈V)
    (hPin : ∀ f∈A,(exposedFreeMask R V f).Nonempty)
    (hscale : ∀ D⊆Finset.univ \ R,D.Nonempty →
      ((Fintype.card H:ℕ):ℝ)^(Finset.univ \ (R∪D)).card *
        p^(E.card-(exposedTestEdges E R D).card)≤C) :
    (∑ f∈A,p^((E.image (I f)) \ W).card)≤
      (2:ℝ)^(Finset.univ \ R).card*(B:ℝ)^(Finset.univ \ R).card*C := by
  classical
  let U : Finset L := Finset.univ \ R
  let P := U.powerset.filter fun D => D.Nonempty
  let G := exposedFreeMask R V
  let weight f := p^((E.image (I f)) \ W).card
  have Ubound (f : L→H) : G f⊆U := Finset.filter_subset _ _
  have Hmaps : ∀ f∈A,G f∈P := fun f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Ubound f),hPin f hf⟩
  rw [←Finset.sum_fiberwise_of_maps_to Hmaps weight]
  calc
    _ ≤ ∑ _D∈P,(B:ℝ)^U.card*C := by
      apply Finset.sum_le_sum
      intro D hDP
      obtain ⟨hD,hDne⟩ := Finset.mem_filter.mp hDP
      have hsub := Finset.mem_powerset.mp hD
      let A' := A.filter fun f => G f=D
      let q := E.card-(exposedTestEdges E R D).card
      have hfit : ∀ f∈A',∀ j∈D,f j∈V := by
        intro f hf j hj
        have hd := (Finset.mem_filter.mp hf).2
        exact (Finset.mem_filter.mp (hd.symm ▸ hj : j∈G f)).2
      have hCA := labelled_overlap_card_bound R D V rho A' (fun f hf => hR f (Finset.mem_filter.mp hf).1) hfit
      have hnew : ∀ f∈A',q≤((E.image (I f)) \ W).card := by
        intro f hf
        obtain ⟨hfA,hfD⟩ := Finset.mem_filter.mp hf
        apply overlap_new_resource_lower E _ W (I f) (hI f hfA)
        intro e he hW
        have inc := hOld f hfA e he hW
        have lift (j : L) (hj : f j∈V) : j∈R∪D := by
          by_cases hR : j∈R
          · exact Finset.mem_union_left _ hR
          · have hh : j∈G f :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hR⟩,hj⟩
            exact Finset.mem_union_right _ (hfD ▸ hh)
        exact Finset.mem_filter.mpr ⟨he,lift _ inc.1,lift _ inc.2⟩
      have Hsum := overlap_weight_sum_bound A' (fun f => E.image (I f)) W p hp hp' q _ hnew hCA
      change (∑ f∈A',weight f)≤_
      apply Hsum.trans
      push_cast
      have Hv : (V.card:ℝ)^D.card≤(B:ℝ)^U.card := by
        have H₁ : (V.card:ℝ)≤B := by exact_mod_cast hV
        have H₂ : (1:ℝ)≤B := by exact_mod_cast hB
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) H₁ _).trans
          (pow_le_pow_right₀ H₂ (Finset.card_le_card hsub))
      have Hq := hscale D hsub hDne
      change (V.card:ℝ)^D.card * (Fintype.card H:ℝ)^(Finset.univ \ (R∪D)).card * p^q≤_
      rw [mul_assoc]
      exact mul_le_mul Hv Hq (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hp _)) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have H := Finset.card_filter_le (s:=U.powerset) (p:=fun D => D.Nonempty)
      rw [Finset.card_powerset] at H
      have H' : (P.card:ℝ)≤(2:ℝ)^U.card := by exact_mod_cast H
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right H' (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC)

theorem balanced_overlap_quotient_scale (n p a : ℝ) (hn : 0<n) (hp : 0<p) (hp' : p≤1)
    (ha : 1≤a) (m e r s : ℕ) (hr : 0<r) (hrm : r≤m) (hse : s≤e)
    (hb : m*s≤e*r) (hscale : a^m≤n^m*p^e) :
    n^(m-r)*p^(e-s)≤n^m*p^e/a := by
  have hm : 0<m := lt_of_lt_of_le hr hrm
  have ha₀ : 0≤a := by linarith
  have hb₀ : 0≤n^r*p^s := by positivity
  have h1 : 1≤n^m*p^e := (one_le_pow₀ ha).trans hscale
  have h2 := balancedScale_pow_lower n p hn.le hp.le hp' m e r s hb
  have h3 : a^m≤(n^r*p^s)^m := hscale.trans ((le_self_pow₀ h1 hr.ne').trans h2)
  have h4 := (pow_le_pow_iff_left₀ ha₀ hb₀ hm.ne').mp h3
  have heq : (n^(m-r)*p^(e-s))*(n^r*p^s)=n^m*p^e := by
    calc
      _ = (n^(m-r)*n^r)*(p^(e-s)*p^s) := by ring
      _ = _ := by rw [←pow_add,←pow_add,Nat.sub_add_cancel hrm,Nat.sub_add_cancel hse]
  apply (le_div_iff₀ (by linarith : 0<a)).mpr
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq heq

theorem weighted_balanced_pin_attachments {L H G : Type*}
    [Fintype L] [Fintype H] [DecidableEq L] [DecidableEq H] [DecidableEq G]
    (R : Finset L) (V : Finset H) (E : Finset (L×L)) (W : Finset G)
    (rho : L→H) (A : Finset (L→H)) (I : (L→H)→(L×L)→G)
    (B : ℕ) (hB : 1≤B) (hV : V.card≤B)
    (p a : ℝ) (hp : 0<p) (hp' : p≤1) (ha : 1≤a) (hN : 0<Fintype.card H)
    (hR : ∀ f∈A,∀ j∈R,f j=rho j)
    (hI : ∀ f∈A,Set.InjOn (I f) ↑E)
    (hOld : ∀ f∈A,∀ e∈E,I f e∈W → f e.1∈V ∧ f e.2∈V)
    (hPin : ∀ f∈A,(exposedFreeMask R V f).Nonempty)
    (hBal : ∀ D⊆Finset.univ \ R,
      (Finset.univ \ R).card*(exposedTestEdges E R D).card≤E.card*D.card)
    (hScale : a^(Finset.univ \ R).card≤(Fintype.card H:ℝ)^(Finset.univ \ R).card*p^E.card) :
    let m := (Finset.univ \ R).card
    (∑ f∈A,p^((E.image (I f)) \ W).card)≤
      (2:ℝ)^m*(B:ℝ)^m*((Fintype.card H:ℝ)^m*p^E.card/a) := by
  classical
  let U : Finset L := Finset.univ \ R
  let n := (Fintype.card H:ℝ)
  have hn : 0<n := by change 0<(Fintype.card H:ℝ); exact_mod_cast hN
  have ha₀ : 0≤a := by linarith
  have hC : 0≤n^U.card*p^E.card/a := by positivity
  apply weighted_pin_attachments R V E W rho A I B hB hV p _ hp.le hp' hC hR hI hOld hPin
  intro D hD hne
  have hdiff : Finset.univ \ (R∪D)=U \ D := by
    ext d
    simp only [U,Finset.mem_sdiff,Finset.mem_union,not_or]
    tauto
  rw [hdiff,Finset.card_sdiff_of_subset hD]
  exact balanced_overlap_quotient_scale n p a hn hp hp' ha U.card E.card D.card _
    (Finset.card_pos.mpr hne) (Finset.card_le_card hD) (Finset.card_filter_le _ _) (hBal D hD) hScale

end JSP960.RemovalTerminalLaw
