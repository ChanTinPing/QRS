module

public import TerminalDegreeRealForkWindow
public import TerminalDegreeForkNumeric
@[expose] public section

/-! The first-internal-defect witness is averaged over an actual live
neighbor seed. Each layer has fixed stem and arm lengths. This theorem
sums those layers with no depth-dependent factor hidden in a constant. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival
open Catalog Visits PriorCompetition RareCover PathLayout LayoutDegrees SeedAndAncestors
open PreparedWitness PreparedCalibration LongBin WitnessMass OffPathEnvelope
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ}

set_option maxHeartbeats 1600000 in
theorem degree_first_extra_seed_average
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (N K s₀ M fuel J : ℕ) {σ D : ℝ}
    (hC : ¬t4RootedBoundedSizeBad K σ N g) (hN : 0<(N:ℝ)) (hp : 0<t4CutP N)
    (hp1 : t4CutP N≤1) (hD : D=(N:ℝ)*(t4CutP N)^2) (hD1 : 1≤D)
    (hSmall : D^s₀*t4CutP N≤1) (hK : 10+s₀≤K)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (hM' : (M:ℝ)≤2*D) (hF : fuel≤L+1)
    (hg : ∀ e∈g.toFinset,e.1<N ∧ e.2<N)
    (u : Fin N) (S : Finset (Fin N)) (hDen : (N:ℝ)*t4CutP N/2≤(S.card:ℝ))
    (focus : Fin N→Unit→Finset (HostEdge g))
    (hReg : ∀ x∈S,Regular (physicalCall (rootCall (os:=os) (L:=L) () (focus x ()))))
    (W : Fin N→ℕ→ℕ→ℕ→Finset (DegreeForkWords os))
    (hLen : ∀ x∈S,∀ a b c,∀ v∈W x a b c,
      v.1.length=a ∧ v.2.1.length=b ∧ v.2.2.length=c)
    (hLeg : ∀ x∈S,∀ a b c,∀ v∈W x a b c,
      DegreeLegalFork (rootCall (L:=L) () (focus x ())) v)
    (hCal : ∀ x (hx : x∈S) a b c v (hv : v∈W x a b c),
      SiteCalibrated (degreeForkLayout () (focus x ()) v (hLeg x hx a b c v hv)) (focus x) D fuel)
    (hPos : ∀ x∈S,∀ a b c,∀ v∈W x a b c,0<a+b+c)
    (hShort : ∀ x∈S,∀ a b c, a+b+c<s₀→∀ v∈W x a b c,∀ m,a+b+c=m+1→
      DegreeShortForkChart g u x m ((degreeForkConcat v).map Subtype.val))
    (hLong : ∀ x∈S,∀ a b c,s₀≤a+b+c→∀ v∈W x a b c,
      DegreeLateForkChart g N s₀
        (degreeFixedForkPins (rootCall (L:=L) () (focus x ())) {u.val,x.val} (degreeForkClip (a+b+c-s₀) v))
        (((degreeForkConcat v).drop (a+b+c-s₀)).map Subtype.val))
    (event : Fin N→Set (Address Unit g os L→ℝ))
    (hCover : ∀ x∈S,∀ z∈event x,(∀ v,z v∈Icc (0:ℝ) 1) ∧ ∃ a<J+1,∃ b<J+1,∃ c<J+1,∃ p∈W x a b c,
      pathConditions z fuel (rootCall () (focus x ())) 1 (p.1++p.2.1) ∧
      pathConditions z fuel (rootCall () (focus x ())) 1 (p.1++p.2.2)) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    (∑ x∈S,(μ (event x)).toReal)/(S.card:ℝ) ≤
      (10+s₀:ℝ)^(3*s₀+2)*(N:ℝ)^σ*(2*t4CutP N+(D^s₀)⁻¹)*(scale D)^15 := by
  classical
  let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
  let A := range (J+1)
  let d : ℝ := S.card
  let K₀ : ℝ := (10+s₀:ℝ)^(3*s₀+2)
  let T := A.product (A.product A)
  let E (x : Fin N) (a b c : ℕ) : Set (Address Unit g os L→ℝ) :=
    {z | (∀ v,z v∈Icc (0:ℝ) 1) ∧ ∃ p∈W x a b c,
      pathConditions z fuel (rootCall () (focus x ())) 1 (p.1++p.2.1) ∧
      pathConditions z fuel (rootCall () (focus x ())) 1 (p.1++p.2.2)}
  let q (a b c : ℕ) := (scale D)^3*coeff (2*timeBudget D) a*
      coeff (2*timeBudget D) b*coeff (2*timeBudget D) c
  let F (a b c : ℕ) := (∑ x∈S,((W x a b c).card:ℝ))/d*q a b c
  have hd : 0<d := lt_of_lt_of_le (by positivity) hDen
  have hD0 : 0<D := by linarith
  have hF0 (a b c : ℕ) : 0≤q a b c := by
    have hT := JSP960.BookSingleSurvival.AnnealedBudget.timeBudget_nonneg hD0
    have ha := coeff_nonneg (show 0≤2*timeBudget D by positivity) a
    have hb := coeff_nonneg (show 0≤2*timeBudget D by positivity) b
    have hc := coeff_nonneg (show 0≤2*timeBudget D by positivity) c
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (scale_pos hD0.le).le _) ha) hb) hc
  have hLayer (x : Fin N) (hx : x∈S) (a b c : ℕ) : (μ (E x a b c)).toReal≤(W x a b c).card*q a b c :=
    degree_fork_bucket_mass () (focus x) fuel hF 1 a b c (W x a b c) (hLen x hx a b c)
      (hLeg x hx a b c) hD0 (hCal x hx a b c)
  have hSum (x : Fin N) (hx : x∈S) : (μ (event x)).toReal≤∑ a∈A,∑ b∈A,∑ c∈A,(W x a b c).card*q a b c := by
    have hh := degree_measure_cover_real μ T (event x) (fun j=>E x j.1 j.2.1 j.2.2) (by
      intro z hz
      obtain ⟨hu,a,ha,b,hb,c,hc,p,hP,h1,h2⟩:=hCover x hx z hz
      have hJ : (a,b,c)∈T :=
        mem_product.mpr ⟨mem_range.mpr ha,mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr hc⟩⟩
      exact mem_iUnion.mpr ⟨⟨(a,b,c),hJ⟩,hu,p,hP,h1,h2⟩)
    apply hh.trans
    calc
      _=∑ a∈A,∑ bc∈A.product A,(μ (E x a bc.1 bc.2)).toReal :=
        Finset.sum_product A (A.product A) (fun i : ℕ×ℕ×ℕ=>(μ (E x i.1 i.2.1 i.2.2)).toReal)
      _=∑ a∈A,∑ b∈A,∑ c∈A,(μ (E x a b c)).toReal := by
        apply sum_congr rfl
        intro a ha
        exact Finset.sum_product A A (fun i : ℕ×ℕ=>(μ (E x a i.1 i.2)).toReal)
      _≤_ := sum_le_sum fun a _=>sum_le_sum fun b _=>sum_le_sum fun c _=>hLayer x hx a b c
  have hS (a b c : ℕ) (hShort0 : a+b+c<s₀) :
      F a b c≤K₀*(N:ℝ)^σ*D^(a+b+c+1)/d*q a b c := by
    by_cases h0 : a+b+c=0
    · have hh (x) (hx : x∈S) : W x a b c=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro v hv
        exact (Nat.ne_of_gt (hPos x hx a b c v hv)) h0
      have hn0 : (∑ x∈S,((W x a b c).card:ℝ))=0 := by
        apply sum_eq_zero
        intro x hx
        simp [hh x hx]
      simp only [F,hn0,zero_div,zero_mul]
      exact mul_nonneg (by positivity) (hF0 ..)
    let m := a+b+c-1
    have hm : a+b+c=m+1 := by omega
    let f (z : (x : Fin N) × DegreeForkWords os) := (z.1,(degreeForkConcat z.2).map Subtype.val)
    let V := S.sigma (fun x=>W x a b c)
    have hInj : Set.InjOn f ↑V := by
      intro i hi j hj hh
      obtain ⟨i,iv⟩:=i
      obtain ⟨j,jv⟩:=j
      have hij := congrArg Prod.fst hh
      change i=j at hij
      subst j
      have ht := congrArg Prod.snd hh
      have hv : degreeForkConcat iv=degreeForkConcat jv := List.map_injective_iff.mpr Subtype.val_injective ht
      obtain ⟨hi',hiW⟩:=mem_sigma.mp (show ⟨i,iv⟩∈V from hi)
      obtain ⟨hj',hjW⟩:=mem_sigma.mp (show ⟨i,jv⟩∈V from hj)
      have hI := hLen i hi' a b c iv hiW
      have hJ := hLen i hj' a b c jv hjW
      rw [degree_fork_concat_inj_at_lengths a b iv jv ⟨hI.1,hI.2.1⟩ ⟨hJ.1,hJ.2.1⟩ hv]
    have hc := degree_short_fork_word_count hC (by omega : m+3≤K) hN hp hp1 hD hD1
      u (V.image f) (by
        intro y hy
        obtain ⟨v,hv,rfl⟩:=mem_image.mp hy
        obtain ⟨hx,hm'⟩:=mem_sigma.mp hv
        exact hShort v.1 hx a b c hShort0 v.2 hm' m hm)
    rw [card_image_of_injOn hInj] at hc
    have hCard : (V.card:ℝ)=∑ x∈S,((W x a b c).card:ℝ) := by simp [V,card_sigma,Nat.cast_sum]
    rw [hCard] at hc
    have hPow : (m+3:ℝ)^(3*(m+1)+2)≤K₀ := by
      have hM : (m+3:ℝ)≤10+s₀ := by exact_mod_cast (show m+3≤10+s₀ by omega)
      exact (pow_le_pow_left₀ (by positivity) hM _).trans
        (pow_le_pow_right₀ (by linarith [show 0≤(s₀:ℝ) by positivity] : (1:ℝ)≤10+s₀) (by omega))
    have hX : D^(m+2)=D^(a+b+c+1) := by congr 1; omega
    rw [hX] at hc
    apply mul_le_mul_of_nonneg_right _ (hF0 ..)
    apply div_le_div_of_nonneg_right _ hd.le
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by positivity))
  have hL (a b c : ℕ) (hLong0 : s₀≤a+b+c) :
      F a b c≤K₀*(N:ℝ)^σ*(4*D)^(a+b+c-s₀)*q a b c := by
    have hBound (x) (hx : x∈S) :
        ((W x a b c).card:ℝ)≤K₀*(N:ℝ)^σ*(4*D)^(a+b+c-s₀) := by
      let cr := rootCall (os:=os) (L:=L) () (focus x ())
      have hP (v) (hv : v∈W x a b c) :
          v.1∈routes cr a ∧ v.2.1∈routes (follow cr v.1) b ∧ v.2.2∈routes (follow cr v.1) c := by
        have hh := hLeg x hx a b c v hv
        have hlen := hLen x hx a b c v hv
        have hLp := (degree_append_route_iff cr v.1 v.2.1).mp (by simpa only [List.length_append] using hh.2.2.2.1)
        have hRp := (degree_append_route_iff cr v.1 v.2.2).mp (by simpa only [List.length_append] using hh.2.2.2.2)
        simpa only [hlen.1,hlen.2.1,hlen.2.2] using And.intro hLp.1 (And.intro hLp.2 hRp.2)
      have hxU : ∀ v∈({u.val,x.val}:Finset ℕ),v<N := by
        intro v hv
        rcases (show v=u.val∨v=x.val from by simpa using hv) with rfl|rfl
        · exact u.2
        · exact x.2
      have hX := degree_late_fork_layer_count hw cr (hReg x hx) M hM K N a b c s₀ hC hN hp hp1 hD hD1
        hSmall hLong0 hK u {u.val,x.val} ((card_insert_le _ _).trans (by simp)) hxU hg
        (W x a b c) hP (hLong x hx a b c hLong0)
      have h2 : (2*(M:ℝ))^(a+b+c-s₀)≤(4*D)^(a+b+c-s₀) := pow_le_pow_left₀ (by positivity) (by linarith) _
      calc
        _≤_ := hX
        _≤(4*D)^(a+b+c-s₀)*K₀*(N:ℝ)^σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        _=_ := by ring
    have hV := sum_le_sum hBound
    apply mul_le_mul_of_nonneg_right _ (hF0 ..)
    apply (div_le_iff₀ hd).mpr
    simpa only [sum_const,nsmul_eq_mul,←show d=(S.card:ℝ) from rfl,mul_comm d] using hV
  have hLast := degree_first_extra_factorial_budget A A A N s₀ hN hp hD1 hD hDen
    (show 0≤K₀ by positivity) F (fun a _ b _ c _ h=>hS a b c h) (fun a _ b _ c _ h=>hL a b c h)
  change (∑ x∈S,(μ (event x)).toReal)/d≤_
  refine (div_le_div_of_nonneg_right (sum_le_sum hSum) hd.le).trans ?_
  refine le_trans ?_ hLast
  unfold F
  rw [sum_comm]
  simp only [Finset.sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [←Finset.sum_div,←sum_mul,←Finset.sum_div]
  ring

#print axioms degree_first_extra_seed_average
end
end JSP960.TerminalDegreeAdaptive
