module

public import TrueFourCycleThinSignedRectangle
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev OffThinForkLayout := ℕ × ℕ × ℕ

def offThinForkBox (K A : ℕ) : Finset OffThinForkLayout :=
  range K ×ˢ (range A ×ˢ range A)

def offThinForkTotal (w : OffThinForkLayout) : ℕ := w.1+w.2.1+w.2.2

def offThinForkTriangle (K : ℕ) : Finset OffThinForkLayout :=
  (offThinForkBox K K).filter (fun w=>offThinForkTotal w<K)

/-- The positive common aperture has a common first offer in addition to
the three entries of the layout. The short arm cutoff tests each arm. -/
def offThinForkLongRetained (J L : ℕ) : Finset OffThinForkLayout :=
  (offThinForkTriangle J) \ offThinForkBox J (L+1)

def offThinForkLayoutTerm (S : ℝ) (w : OffThinForkLayout) : ℝ :=
  offThinSignedForkTerm S w.1 w.2.1 w.2.2

private theorem off_thin_fork_triangle_mem (K k a b : ℕ) :
    (k,a,b) ∈ offThinForkTriangle K ↔ k+a+b<K := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show k < K by omega),
      mem_product.mpr ⟨mem_range.mpr (show a < K by omega),mem_range.mpr (show b < K by omega)⟩⟩,h⟩

theorem off_thin_fork_long_retained_mem (J L : ℕ) (w : OffThinForkLayout) :
    w∈offThinForkLongRetained J L ↔
      offThinForkTotal w+1≤J ∧ (L<w.2.1 ∨ L<w.2.2) := by
  rcases w with ⟨k,a,b⟩
  rw [offThinForkLongRetained,mem_sdiff,off_thin_fork_triangle_mem]
  simp only [offThinForkBox,offThinForkTotal,mem_product,mem_range]
  omega

private theorem off_thin_fork_term_abs (S : ℝ) (hS : 0≤S) (w : OffThinForkLayout) :
    |offThinForkLayoutTerm S w|=
      (2:ℝ)^w.1*((w.2.1+w.2.2).choose w.2.1:ℝ)*
        S^(offThinForkTotal w+1)/((offThinForkTotal w+1).factorial:ℝ) := by
  unfold offThinForkLayoutTerm offThinSignedForkTerm offThinForkTotal offFreshDividedPower
  simp only [abs_mul,abs_neg,abs_pow,abs_div,abs_of_nonneg hS,Nat.abs_cast,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_one,one_pow,mul_one,mul_div_assoc]

/-- The positive common fork clock on a finite total-length triangle. -/
theorem off_thin_fork_triangle_abs_sum (K : ℕ) (S : ℝ) (hS : 0≤S) :
    (∑ w∈offThinForkTriangle K,|offThinForkLayoutTerm S w|)≤S*Real.exp (2*S) := by
  let C := (range K).sigma (fun u=>(range (u+1)).sigma (fun k=>range (u-k+1)))
  let F (u k a : ℕ) : ℝ :=
    (2:ℝ)^k*((u-k).choose a:ℝ)*S^(u+1)/((u+1).factorial:ℝ)
  have hC : (∑ w∈offThinForkTriangle K,|offThinForkLayoutTerm S w|)=
      ∑ q∈C,F q.1 q.2.1 q.2.2 := by
    refine Finset.sum_bij'
      (fun w _=>⟨offThinForkTotal w,⟨w.1,w.2.1⟩⟩)
      (fun q _=>(q.2.1,q.2.2,q.1-q.2.1-q.2.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k,a,b⟩ hw
      have h := (mem_filter.mp hw).2
      change k+a+b<K at h
      refine mem_sigma.mpr ⟨mem_range.mpr h,mem_sigma.mpr ⟨?_,?_⟩⟩
      · exact mem_range.mpr (by change k<k+a+b+1; omega)
      · exact mem_range.mpr (by change a<k+a+b-k+1; omega)
    · rintro ⟨u,k,a⟩ hq
      have hu := mem_range.mp (mem_sigma.mp hq).1
      have hk := mem_range.mp (mem_sigma.mp (mem_sigma.mp hq).2).1
      have ha := mem_range.mp (mem_sigma.mp (mem_sigma.mp hq).2).2
      change u<K at hu
      change k<u+1 at hk
      change a<u-k+1 at ha
      apply (off_thin_fork_triangle_mem K k a (u-k-a)).mpr
      omega
    · rintro ⟨k,a,b⟩ _
      have hb : k+a+b-k-a=b := by omega
      simp [offThinForkTotal,hb]
    · rintro ⟨u,k,a⟩ hq
      have hk := mem_range.mp (mem_sigma.mp (mem_sigma.mp hq).2).1
      have ha := mem_range.mp (mem_sigma.mp (mem_sigma.mp hq).2).2
      change k<u+1 at hk
      change a<u-k+1 at ha
      have hu : k+a+(u-k-a)=u := by omega
      simp [offThinForkTotal,hu]
    · rintro ⟨k,a,b⟩ _
      rw [off_thin_fork_term_abs S hS]
      have hab : k+a+b-k=a+b := by omega
      simp [F,offThinForkTotal,hab]
  rw [hC]
  have hFlatten : (∑ q∈C,F q.1 q.2.1 q.2.2)=
      ∑ u∈range K,
        (∑ k∈range (u+1),∑ a∈range (u-k+1),(2:ℝ)^k*((u-k).choose a:ℝ))*
          S^(u+1)/((u+1).factorial:ℝ) := by
    unfold C
    simp only [sum_sigma,F,Finset.sum_div,Finset.sum_mul]
  rw [hFlatten]
  exact off_thin_positive_fork_clock_le K S hS

theorem off_thin_fork_subset_abs_sum (K : ℕ) (S : ℝ) (hS : 0≤S)
    (T : Finset OffThinForkLayout) (hT : T⊆offThinForkTriangle K) :
    (∑ w∈T,|offThinForkLayoutTerm S w|)≤S*Real.exp (2*S) := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _=>abs_nonneg _)).trans
    (off_thin_fork_triangle_abs_sum K S hS)

private theorem off_thin_fork_box_sum (K A : ℕ) (S : ℝ) :
    (∑ w∈offThinForkBox K A,offThinForkLayoutTerm S w)=offThinSignedForkCube S K A := by
  simp [offThinForkBox,offThinForkLayoutTerm,offThinSignedForkCube,Finset.sum_product]

private theorem off_thin_fork_layout_stretch (S : ℝ) (hS : 0≤S) (w : OffThinForkLayout) :
    |offThinForkLayoutTerm (2*S) w|=
      (2:ℝ)^(offThinForkTotal w+1)* |offThinForkLayoutTerm S w| := by
  rw [off_thin_fork_term_abs (2*S) (by positivity),off_thin_fork_term_abs S hS,mul_pow]
  ring

/-- Remove the positive-common overrun *after* completing the signed
rectangle. Only the discarded high-total-degree monomials use the
doubled-clock exponential. -/
theorem off_thin_fork_retained_rectangle_error (J L : ℕ) (hL : L≤J)
    (S : ℝ) (hS : 0≤S) :
    |offThinSignedForkCube S (J+1) (J+1)-offThinSignedForkCube S (J+1) (L+1)
      -(∑ w∈offThinForkLongRetained J L,offThinForkLayoutTerm S w)| ≤
        ((2:ℝ)^J)⁻¹*(2*S*Real.exp (4*S)) := by
  let A := offThinForkBox (J+1) (J+1)
  let B := offThinForkBox (J+1) (L+1)
  let R := offThinForkLongRetained J L
  let T := (A \ B) \ R
  have hB : B⊆A := by
    intro w hw
    have h := mem_product.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp h.2
    exact mem_product.mpr ⟨h.1,mem_product.mpr
      ⟨mem_range.mpr (by have H:=mem_range.mp ha; omega),
       mem_range.mpr (by have H:=mem_range.mp hb; omega)⟩⟩
  have hR : R⊆A \ B := by
    rintro ⟨k,a,b⟩ hw
    have h := (off_thin_fork_long_retained_mem J L _).mp hw
    simp only [A,B,offThinForkBox,mem_sdiff,mem_product,mem_range]
    change k+a+b+1≤J ∧ (L<a ∨ L<b) at h
    omega
  have hTotal (w : OffThinForkLayout) (hw : w∈T) : J≤offThinForkTotal w := by
    rcases w with ⟨k,a,b⟩
    simp only [T,A,B,R,offThinForkBox,mem_sdiff,mem_product,mem_range,
      off_thin_fork_long_retained_mem,offThinForkTotal] at hw
    change J ≤ k+a+b
    omega
  have hT : T⊆offThinForkTriangle (3*J+1) := by
    rintro ⟨k,a,b⟩ hw
    simp only [T,A,B,R,offThinForkBox,mem_sdiff,mem_product,mem_range,
      off_thin_fork_long_retained_mem,offThinForkTotal] at hw
    apply (off_thin_fork_triangle_mem _ _ _ _).mpr
    omega
  rw [←off_thin_fork_box_sum (J+1) (J+1) S,←off_thin_fork_box_sum (J+1) (L+1) S]
  change |(∑ w∈A,offThinForkLayoutTerm S w)-(∑ w∈B,offThinForkLayoutTerm S w)
      -(∑ w∈R,offThinForkLayoutTerm S w)|≤_
  have hA := Finset.sum_sdiff hB (f:=offThinForkLayoutTerm S)
  have hC := Finset.sum_sdiff hR (f:=offThinForkLayoutTerm S)
  change ((∑ w∈T,offThinForkLayoutTerm S w)+(∑ w∈R,offThinForkLayoutTerm S w)) =
      ∑ w∈A \ B,offThinForkLayoutTerm S w at hC
  have hExact : (∑ w∈A,offThinForkLayoutTerm S w)-(∑ w∈B,offThinForkLayoutTerm S w)
      -(∑ w∈R,offThinForkLayoutTerm S w)=(∑ w∈T,offThinForkLayoutTerm S w) := by
    rw [←hA,←hC]
    ring
  rw [hExact]
  calc
    _ ≤ ∑ w∈T,|offThinForkLayoutTerm S w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w∈T,((2:ℝ)^J)⁻¹* |offThinForkLayoutTerm (2*S) w| := by
      refine Finset.sum_le_sum (fun w hw=>?_ )
      rw [off_thin_fork_layout_stretch S hS]
      have hp : (0:ℝ)<2^J := by positivity
      have hp' : (2:ℝ)^J≤(2:ℝ)^(offThinForkTotal w+1) :=
        pow_le_pow_right₀ (by norm_num) (by have H:=hTotal w hw; omega)
      calc
        _ = ((2:ℝ)^J)⁻¹*((2:ℝ)^J* |offThinForkLayoutTerm S w|) := by
          rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hp' (abs_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [show 2*(2*S)=4*S by ring] using
          off_thin_fork_subset_abs_sum (3*J+1) (2*S) (by positivity) T hT)
        (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
