module


public import BookPrivateCavitySameMStaticPositiveOverlapMoment
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

theorem positiveEmbedding_card_lower_rel (n k : ℕ) (hn : 0<n) (hk : k≤n) :
    1-(k:ℝ)^2/n≤((n.descFactorial k:ℕ):ℝ)/(n:ℝ)^k := by
  have hN0 : (0:ℝ)<n := by exact_mod_cast hn
  have hpw : 0<(n:ℝ)^k := pow_pos hN0 _
  have hL := (Nat.pow_le_pow_left (show n-k≤n+1-k by omega) k).trans (Nat.pow_sub_le_descFactorial n k)
  have hl : ((n-k:ℕ):ℝ)^k≤(n.descFactorial k:ℝ) := by exact_mod_cast hL
  have hNorm : ((n-k:ℕ):ℝ)/(n:ℝ)=1-(k:ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hk,sub_div,div_self hN0.ne']
  have hB : (-2:ℝ) ≤ -(k:ℝ)/(n:ℝ) := by
    have hq : (k:ℝ)≤n := by exact_mod_cast hk
    have hh := (div_le_iff₀ hN0).mpr (show (k:ℝ)≤(1:ℝ)*n by simpa using hq)
    rw [neg_div]
    linarith only [hh]
  have hb := one_add_mul_le_pow hB k
  rw [show (1:ℝ)+k*(-(k:ℝ)/(n:ℝ))=1-(k:ℝ)^2/n by ring,
    show (1:ℝ)+(-(k:ℝ)/(n:ℝ))=1-(k:ℝ)/(n:ℝ) by ring,←hNorm,div_pow] at hb
  exact hb.trans (div_le_div_of_nonneg_right hl hpw.le)

theorem positiveTemplate_scale (n : ℝ) (hn : 0<n) (v e : ℕ)
    (h : (v:ℝ)=(e:ℝ)/2+5/2) :
    n^v*n^(-(e:ℝ)/2)=n^(5/2:ℝ) := by
  rw [←Real.rpow_natCast,←Real.rpow_add hn]
  congr 1
  linarith

set_option maxHeartbeats 750000 in
theorem positiveFixedTemplate_L2_from_relative_queries
    {U V Ω : Type*} [Fintype U] [Fintype V] [Fintype Ω] [DecidableEq U]
    (P : Ω→ℝ) (hP : ∀ x,0≤P x) (hMass : ∑ x,P x=1)
    (ok : (U↪V)→Ω→Bool) (e δ : ℕ) (hδ : δ≤1)
    (hV : 0<Fintype.card V) (hUV : Fintype.card U≤Fintype.card V)
    (hScale : (Fintype.card U:ℝ)=(e:ℝ)/2+5/2) (he : 2*(Fintype.card U-1)+δ≤2*e)
    (b η C : ℝ) (hb : 0≤b) (hη : 0≤η) (hη' : η≤1) (hC : 0≤C)
    (hOne : ∀ f, (1-η)*(b^e*(Fintype.card V:ℝ)^(-(e:ℝ)/2))≤weightedTest P (ok f))
    (hTwo : ∀ f g, ¬(exactPositiveOverlapChart f g).1.Nonempty→
      weightedTest P (fun x=>ok f x && ok g x)≤(1+η)*(b^e*(Fintype.card V:ℝ)^(-(e:ℝ)/2))^2)
    (hOverlap : ∀ c : @ExactPositiveOverlapChart U U, ∀ p : ExactPositiveOverlapCell (V:=V) c,
      c.1.Nonempty → weightedTest P (fun x=>ok p.1.1.1 x && ok p.1.1.2 x)≤
        C*(1/Real.sqrt (Fintype.card V))^(2*e-2*(c.1.card-1)-δ)) :
    let n : ℝ := Fintype.card V
    letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
    finiteWeightedMean P (fun x=>(literalPositiveCount ok x/n^(5/2:ℝ)-b^e)^2) ≤
      (b^e)^2*(3*η+2*(Fintype.card U:ℝ)^2/n)+
        (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ) := by
  classical
  letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
  let n : ℝ := Fintype.card V
  let N := n^(5/2:ℝ)
  let m := b^e
  let q := m*n^(-(e:ℝ)/2)
  let B := (Fintype.card (@ExactPositiveOverlapChart U U):ℝ)*C*n^(-1/2:ℝ)
  have hn : 0<n := by dsimp [n]; exact_mod_cast hV
  have hN : 0<N := Real.rpow_pos_of_pos hn _
  have hm : 0≤m := by unfold m; positivity
  have hN5 : N^2=n^5 := by
    dsimp [N]
    rw [←show ((n^(5/2:ℝ))^((2:ℕ):ℝ))=(n^(5/2:ℝ))^2 by rw [Real.rpow_natCast],
      ←Real.rpow_mul hn.le]
    have hE : (5/2:ℝ)*((2:ℕ):ℝ)=((5:ℕ):ℝ) := by norm_num
    rw [hE,Real.rpow_natCast]
  have hBase:= positiveTemplate_scale n hn (Fintype.card U) e hScale
  have hCardLo : (1-(Fintype.card U:ℝ)^2/n) * n^(Fintype.card U) ≤ (Fintype.card (U↪V):ℝ) := by
    apply (le_div_iff₀ (pow_pos hn _)).mp
    rw [Fintype.card_embedding_eq]
    exact positiveEmbedding_card_lower_rel _ _ hV hUV
  have hCardUp : (Fintype.card (U↪V):ℝ) ≤ n^(Fintype.card U) := by
    rw [Fintype.card_embedding_eq]
    dsimp [n]
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) (Fintype.card U)
  have hMarg : N*(m-m*(η+(Fintype.card U:ℝ)^2/n)) ≤ ∑ f,weightedTest P (ok f) := by
    calc
      _ ≤ ((1-(Fintype.card U:ℝ)^2/n)*n^(Fintype.card U))*((1-η)*q) := by
        have hEq : ((1-(Fintype.card U:ℝ)^2/n)*n^(Fintype.card U))*((1-η)*q) =
            N*m*((1-(Fintype.card U:ℝ)^2/n)*(1-η)) := by
          dsimp [q,N]
          calc
            _ = (n^(Fintype.card U)*n^(-(e:ℝ)/2))*m*((1-(Fintype.card U:ℝ)^2/n)*(1-η)) := by ring
            _ = _ := by rw [hBase]
        rw [hEq]
        have hProd : 0≤((Fintype.card U:ℝ)^2/n)*η := by positivity
        nlinarith only [mul_nonneg (mul_nonneg hN.le hm) hProd]
      _ ≤ (Fintype.card (U↪V):ℝ)*((1-η)*q) := mul_le_mul_of_nonneg_right hCardLo (by
        exact mul_nonneg (sub_nonneg.mpr hη') (mul_nonneg hm (Real.rpow_nonneg hn.le _)))
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=(Finset.univ : Finset (U↪V))) (fun f _=>hOne f))
  let test (p : (U↪V)×(U↪V)) := weightedTest P (fun x=>ok p.1 x && ok p.2 x)
  let ov (f g : U↪V) := decide (exactPositiveOverlapChart f g).1.Nonempty
  have hTest : ∀ p,0≤test p := by
    intro p
    unfold test weightedTest
    exact Finset.sum_nonneg (fun x _=>by split; exact hP x; exact le_rfl)
  have hOver : (∑ f,∑ g,if ov f g then test (f,g) else 0)≤N^2*B := by
    rw [mul_comm (N^2) B]
    apply (div_le_iff₀ (sq_pos_of_pos hN)).mp
    rw [hN5]
    have hh := exactPositiveOverlap_normalized_second_term test hTest C hC (2*e) δ hδ (by omega)
      (by push_cast; linarith) he hOverlap
    simpa only [Fintype.sum_prod_type,B,n,ov,decide_eq_true_eq] using hh
  have hMain := literalPositiveCount_normalized_L2_bound P hMass ok ov N m
    (m*(η+(Fintype.card U:ℝ)^2/n)) ((1+η)*q^2) (N^2*B)
    hN hm (by positivity) hMarg (fun f g h=>hTwo f g (of_decide_eq_false h)) hOver
  have hM2 : (Fintype.card (U↪V):ℝ)^2*((1+η)*q^2)≤ (1+η)*m^2*N^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCardUp 2) (by positivity)).trans_eq ?_
    dsimp [q,N]
    calc
      _ = (1+η)*m^2*(n^(Fintype.card U)*n^(-(e:ℝ)/2))^2 := by ring
      _ = _ := by rw [hBase]
  refine hMain.trans ?_
  have hx := div_le_div_of_nonneg_right (add_le_add_right hM2 (N^2*B)) (sq_nonneg N)
  have hEq : ((1+η)*m^2*N^2+N^2*B)/N^2=(1+η)*m^2+B := by
    have hn' : N≠0 := hN.ne'
    field_simp
    ring
  rw [hEq] at hx
  change _≤m^2*(3*η+2*(Fintype.card U:ℝ)^2/n)+B
  calc
    _ ≤ ((1+η)*m^2+B)-m^2+2*m*(m*(η+(Fintype.card U:ℝ)^2/n)) := by linarith only [hx]
    _ = _ := by ring

end JSP960.BookPrivateCavity.SameM

