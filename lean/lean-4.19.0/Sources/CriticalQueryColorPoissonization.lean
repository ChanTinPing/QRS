module

public import CriticalQueryDependentFields
public import CriticalQueryPoissonWindowHellinger
@[expose] public section

/-!
# Aggregate actual offspring sites into the joint independent Poisson bins
Sitewise rare jumps are paid before grouping. Every bin has its own count
and saturation, and an empty bin has exact zero Poisson rate. The real
hypergeometric correction is not assumed independent over these bins.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable
noncomputable section

theorem independent_right_map {A B C Y : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype Y] [DecidableEq C] [DecidableEq Y]
    (p : FiniteLaw A) (q : FiniteLaw B) (f : B→C) (g : A×C→Y) :
    mapLaw (join p (fun _ => q)) (fun a => g (a.1,f a.2)) =
      mapLaw (join p (fun _ => mapLaw q f)) g := by
  apply eqLaw_of_mass
  funext y
  change (∑ a : A×B, if g (a.1,f a.2)=y then p.mass a.1*q.mass a.2 else 0) =
    ∑ a : A×C, if g a=y then p.mass a.1*(∑ b : B, if f b=a.2 then q.mass b else 0) else 0
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hf (c : C) : (if g (a,c)=y then p.mass a*(∑ b : B, if f b=c then q.mass b else 0) else 0) =
      ∑ b : B, if f b=c ∧ g (a,c)=y then p.mass a*q.mass b else 0 := by
    by_cases h : g (a,c)=y
    · rw [ite_eq_left h,mul_sum]
      exact sum_congr rfl fun b _ => by by_cases hb : f b=c <;> simp [h,hb]
    · simp [h]
  simp_rw [hf]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : g (a,f b)=y
  · rw [ite_eq_left hb]
    have he (c : C) : (f b=c ∧ g (a,c)=y) ↔ c=f b :=
      ⟨fun h => h.1.symm, fun h => by subst c; exact ⟨rfl,hb⟩⟩
    simp [he]
  · rw [ite_eq_right hb]
    have he (c : C) : ¬(f b=c ∧ g (a,c)=y) := fun h => hb (h.1.symm ▸ h.2)
    simp [he]

def countFold (W : ℕ) : (m : ℕ) → Path (Option (Fin (W+2))) m → Option (Fin (W+2))
  | 0,_ => some 0
  | m+1,x => addWindow (x.1,countFold W m x.2)

theorem window_zero (W : ℕ) : window 0 (by norm_num) (W+2) = dummy (some 0) := by
  have h (k : Fin (W+2)) : Poisson.mass 0 k.val = if k=0 then 1 else 0 := by
    by_cases hk : k=0
    · rw [ite_eq_left hk,hk]
      simp [Poisson.mass]
    · rw [ite_eq_right hk]
      have hv : k.val≠0 := fun h => hk (Fin.ext h)
      simp [Poisson.mass,zero_pow hv]
  apply eqLaw_of_mass
  funext y
  cases y with
  | none =>
    simp [window,h,dummy]
  | some k =>
    simp [window,h,dummy]

theorem constant_path {A : Type*} [Fintype A] (P : FiniteLaw A)
    (h : List A) (n : ℕ) : pathLaw (fun _ => P) h n = constantTape P n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [pathLaw,constantTape,ih]
    rfl

theorem poisson_countFold (q : ℝ) (hq : 0≤q) (W m : ℕ) :
    mapLaw (constantTape (window q hq (W+2)) m) (countFold W m) =
      window (m*q) (by positivity) (W+2) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,window_zero]
    apply eqLaw_of_mass
    funext y
    change (∑ a : PUnit, if some (0 : Fin (W+2))=y then (1:ℝ) else 0) = _
    simp [dummy,eq_comm]
  | succ m ih =>
    let p := window q hq (W+2)
    change mapLaw (join p (fun _ => constantTape p m))
      (fun a => addWindow (a.1,countFold W m a.2)) = _
    rw [independent_right_map,ih, window_add_law]
    congr 1
    push_cast
    ring

def siteBitTapes {I : Type*} [Fintype I] [DecidableEq I] (m : I→ℕ)
    (q : ℝ) (h0 : 0<q) (h1 : q<1) (W : ℕ) :
    FiniteLaw (∀ i, Path (Option (Fin (W+2))) (m i)) :=
  depPiLaw (fun i => constantTape (bitWindow q h0.le h1.le W) (m i))

def sitePoiTapes {I : Type*} [Fintype I] [DecidableEq I] (m : I→ℕ)
    (q : ℝ) (h0 : 0≤q) (W : ℕ) :
    FiniteLaw (∀ i, Path (Option (Fin (W+2))) (m i)) :=
  depPiLaw (fun i => constantTape (window q h0 (W+2)) (m i))

def outputColors {I : Type*} (m : I→ℕ) (W : ℕ)
    (x : ∀ i, Path (Option (Fin (W+2))) (m i)) (i : I) : Option (Fin (W+2)) :=
  countFold W (m i) (x i)

def poiColors {I : Type*} [Fintype I] [DecidableEq I] (a : I→ℝ)
    (ha : ∀ i, 0≤a i) (W : ℕ) : FiniteLaw (I→Option (Fin (W+2))) :=
  piLaw fun i => window (a i) (ha i) (W+2)

theorem poi_site_aggregation {I : Type*} [Fintype I] [DecidableEq I] (m : I→ℕ)
    (q : ℝ) (hq : 0≤q) (W : ℕ) :
    mapLaw (sitePoiTapes m q hq W) (outputColors m W) =
      poiColors (fun i => m i*q) (fun _ => by positivity) W := by
  apply eqLaw_of_mass
  funext y
  change (mapLaw (depPiLaw (fun i => constantTape (window q hq (W+2)) (m i)))
    (fun x i => countFold W (m i) (x i))).mass y = _
  rw [mass_depPiMap]
  change (∏ i, (mapLaw (constantTape (window q hq (W+2)) (m i))
    (countFold W (m i))).mass (y i)) = _
  simp_rw [poisson_countFold]
  rfl

/-- Hellinger spent exactly once per real candidate site; the number of bins
and the part of the law at overflow add no further cost. -/
theorem colored_poissonization_hsq {I : Type*} [Fintype I] [DecidableEq I] (m : I→ℕ)
    (q : ℝ) (h0 : 0<q) (h1 : q<1) (W : ℕ) :
    hsq (mapLaw (siteBitTapes m q h0 h1 W) (outputColors m W))
      (poiColors (fun i => m i*q) (fun _ => by positivity) W) ≤
      (∑ i, (m i : ℝ))*q^2 := by
  rw [← poi_site_aggregation m q h0.le W]
  apply (hsq_mapLaw _ _ _).trans
  unfold siteBitTapes sitePoiTapes
  apply (dep_pi_hsq_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simpa only [constant_path] using sparse_site_product_hsq q h0 h1 W (m i)

#print axioms poisson_countFold
#print axioms poi_site_aggregation
#print axioms colored_poissonization_hsq
end
end JSP960.CriticalQuery.Poissonization
