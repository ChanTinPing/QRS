module

public import Response.SATSign.FaceHighCorrection
@[expose] public section

namespace Response.SATSign
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted completion of one row, in the form used when the two
distinguished directions are checked rather than numerically solved. -/
theorem schurSquare_paid {δ W x r : ℝ} (hδ : 0<δ) (hW : 0<W) :
    -(W/δ)*r^2≤δ*x^2/W+2*x*r := by
  have hP : 0≤(δ*x+W*r)^2/(δ*W) := by positivity
  have he : (δ*x+W*r)^2/(δ*W)=δ*x^2/W+2*x*r+W/δ*r^2 := by
    field_simp [hδ.ne',hW.ne']
    ring
  rw [he] at hP
  linarith only [hP]

noncomputable def highSchurEntry (A : ι→ι→ℝ) (S : Finset ι) (W : ι→ℝ) (δ : ℝ)
    (f g : ι→ℝ) : ℝ :=
  bilinearRows A f g-∑ i∈S,(W i/δ)*rowResponse A f i*rowResponse A g i

theorem twoPivot_schur {A : ι→ι→ℝ} (hA : ∀ i j,A i j=A j i)
    {p q : ι} (hpq : p≠q) (W : ι→ℝ) {δ : ℝ} (hδ : 0<δ) (hW : ∀ i,0<W i)
    (f g : ι→ℝ) (hfp : f p=1) (hfq : f q=0) (hgp : g p=0) (hgq : g q=1)
    (hPos : ∀ u:ι→ℝ,u p=0→u q=0→
      δ*(∑ i,u i^2/W i)≤bilinearRows A u u) (x : ι→ℝ) :
    let S := univ.erase p |>.erase q
    let K := highSchurEntry A S W δ
    K f f*(x p)^2+2*K f g*x p*x q+K g g*(x q)^2≤bilinearRows A x x := by
  let S : Finset ι := (univ.erase p).erase q
  let d := x p
  let e := x q
  let v (i : ι) := d*f i+e*g i
  let u (i : ι) := x i-v i
  have hup : u p=0 := by simp [u,v,d,hfp,hgp]
  have huq : u q=0 := by simp [u,v,e,hfq,hgq]
  have hSeg (i : ι) : i∈S ↔ i≠q ∧ i≠p := by simp [S,mem_erase]
  have sum_support (F : ι→ℝ) (hp : F p=0) (hq : F q=0) :
      (∑ i,F i)=∑ i∈S,F i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),hp,add_zero,
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hpq.symm,Finset.mem_univ q⟩),hq,add_zero]
  have hu := hPos u hup huq
  rw [sum_support (fun i=>u i^2/W i) (by simp [hup]) (by simp [huq])] at hu
  have hEx : bilinearRows A x x =
      bilinearRows A v v+2*(∑ i∈S,u i*rowResponse A v i)+bilinearRows A u u := by
    have he : (fun i=>v i+u i)=x := by ext i; unfold u; ring
    have he' := congrArg (fun w=>bilinearRows A w w) he
    have heAdd : v+u=x := he
    rw [←heAdd]
    have hb := bilinearRows_split A v u
    rw [bilinearRows_symm A hA v u] at hb
    have huv : bilinearRows A u v=∑ i,u i*rowResponse A v i := by
      unfold bilinearRows rowResponse
      exact sum_congr rfl fun i _=>by rw [mul_sum]; exact sum_congr rfl fun _ _=>by ring
    rw [huv,sum_support (fun i=>u i*rowResponse A v i) (by simp [hup]) (by simp [huq])] at hb
    linarith only [hb]
  have hSq := sum_le_sum (s:=S) fun i _=>schurSquare_paid (x:=u i) (r:=rowResponse A v i) hδ (hW i)
  have hSq' : -(∑ i∈S,(W i/δ)*(rowResponse A v i)^2)≤
      δ*(∑ i∈S,u i^2/W i)+2*(∑ i∈S,u i*rowResponse A v i) := by
    rw [←sum_neg_distrib,mul_sum,mul_sum,←sum_add_distrib]
    simp only [neg_mul,mul_assoc,mul_div_assoc] at hSq
    exact hSq
  have hBound : bilinearRows A v v-(∑ i∈S,(W i/δ)*(rowResponse A v i)^2)≤bilinearRows A x x :=
    by linarith only [hSq',hEx,hu]
  have hRow (i : ι) : rowResponse A v i=d*rowResponse A f i+e*rowResponse A g i := by
    unfold rowResponse v
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _=>by ring
  have hScale (b : ℝ) (f g : ι→ℝ) :
      bilinearRows A (fun i=>b*f i) g=b*bilinearRows A f g := by
    unfold bilinearRows
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun _ _=>by ring
  have hScale' (b : ℝ) (f g : ι→ℝ) :
      bilinearRows A f (fun i=>b*g i)=b*bilinearRows A f g := by
    rw [bilinearRows_symm A hA,hScale,bilinearRows_symm A hA g f]
  have hBilin : bilinearRows A v v=d^2*bilinearRows A f f+
      2*d*e*bilinearRows A f g+e^2*bilinearRows A g g := by
    change bilinearRows A ((fun i=>d*f i)+(fun i=>e*g i))
      ((fun i=>d*f i)+(fun i=>e*g i))=_
    rw [bilinearRows_split]
    simp only [hScale,hScale',bilinearRows_symm A hA g f]
    ring
  have hC : (∑ i∈S,(W i/δ)*(rowResponse A v i)^2)=
      d^2*(∑ i∈S,(W i/δ)*rowResponse A f i*rowResponse A f i)+
      2*d*e*(∑ i∈S,(W i/δ)*rowResponse A f i*rowResponse A g i)+
      e^2*(∑ i∈S,(W i/δ)*rowResponse A g i*rowResponse A g i) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _=>by rw [hRow]; ring
  rw [hBilin,hC] at hBound
  change highSchurEntry A S W δ f f*d^2+
    2*highSchurEntry A S W δ f g*d*e+
    highSchurEntry A S W δ g g*e^2≤_
  unfold highSchurEntry
  linarith only [hBound,
    show (bilinearRows A f f-∑ i∈S,W i/δ*rowResponse A f i*rowResponse A f i)*d^2=
      d^2*bilinearRows A f f-d^2*(∑ i∈S,W i/δ*rowResponse A f i*rowResponse A f i) by ring,
    show 2*(bilinearRows A f g-∑ i∈S,W i/δ*rowResponse A f i*rowResponse A g i)*d*e=
      2*d*e*bilinearRows A f g-2*d*e*(∑ i∈S,W i/δ*rowResponse A f i*rowResponse A g i) by ring,
    show (bilinearRows A g g-∑ i∈S,W i/δ*rowResponse A g i*rowResponse A g i)*e^2=
      e^2*bilinearRows A g g-e^2*(∑ i∈S,W i/δ*rowResponse A g i*rowResponse A g i) by ring]

#print axioms twoPivot_schur
end Response.SATSign
