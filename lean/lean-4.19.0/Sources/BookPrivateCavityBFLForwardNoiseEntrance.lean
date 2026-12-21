module

public import BookPrivateCavityBFLForwardNoiseRealMGF
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

theorem bflNoise_bernoulli (e : ℕ) {r : ℝ} (hr : 0≤r) (_hr1 : r≤1) :
    1-(e:ℝ)*(1-r)≤r^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hr
    have h' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) (sq_nonneg (1-r))
    nlinarith only [h,h']

theorem bflNoise_scale_and_rescale (e : ℕ) (m : ℝ) (hm : 6*((e+1:ℕ):ℝ)≤m) :
    let r := 1-3/m;
    0<r ∧ r≤1 ∧ (1:ℝ)/2≤r^e ∧ |r/r^e-1|≤6*((e+1:ℕ):ℝ)/m := by
  dsimp only
  push_cast at hm
  let r := 1-3/m
  have hm0 : 0<m := lt_of_lt_of_le (by positivity) hm
  have hm' : 6≤m := by linarith [Nat.cast_nonneg (α:=ℝ) e]
  have hsmall : 3/m≤(1:ℝ)/2 := (div_le_iff₀ hm0).mpr (by linarith only [hm'])
  have hr : 0<r := by unfold r; linarith only [hsmall]
  have hr1 : r≤1 := by unfold r; have h := div_nonneg (show (0:ℝ)≤3 by norm_num) hm0.le; linarith
  have hlow := bflNoise_bernoulli e hr.le hr1
  have hhigh : r^e≤1 := pow_le_one₀ hr.le hr1
  have hhalf : (1:ℝ)/2≤r^e := by
    have H : (e:ℝ)*(1-r)≤(1:ℝ)/2 := by
      unfold r
      rw [show 1-(1-3/m)=3/m by ring, ←mul_div_assoc,div_le_iff₀ hm0]
      linarith only [hm]
    exact (show (1:ℝ)/2≤1-(e:ℝ)*(1-r) by linarith only [H]).trans hlow
  change 0<r ∧ r≤1 ∧ (1:ℝ)/2≤r^e ∧ |r/r^e-1|≤_
  refine ⟨hr,hr1,hhalf,?_⟩
  rw [show r/r^e-1=(r-r^e)/r^e by field_simp [hr.ne'],
    abs_div,abs_of_pos (pow_pos hr _)]
  apply (div_le_iff₀ (pow_pos hr _)).mpr
  have hAbs : |r-r^e|≤((e+1:ℕ):ℝ)*(1-r) := by
    apply abs_le.mpr
    rw [Nat.cast_succ]
    constructor <;> nlinarith only [hlow,hhigh,hr1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) (sub_nonneg.mpr hr1)]
  refine hAbs.trans ?_
  have hC : 0≤6*((e+1:ℕ):ℝ)/m := by positivity
  have hh := mul_le_mul_of_nonneg_left hhalf hC
  unfold r at hAbs ⊢
  rw [show 1-(1-3/m)=3/m by ring]
  convert hh using 1
  ring

/-- Bound the deterministic motion of one signed-normalized term on an
entrance step. Here e=0 is also allowed (empty predecessor). -/
theorem bflNoise_actual_rescale_jump (e : ℕ) (m S ζ W : ℝ)
    (hm : 6*((e+1:ℕ):ℝ)≤m) (hS : 0<S) (hζ : 0<ζ) (hW : 0≤W) (hW' : W≤2*S) :
    let r := 1-3/m;
    let S' := S*r^e;
    let ζ' := ζ/r;
    0<S' ∧ 0<ζ' ∧ S/2≤S' ∧ ζ≤ζ' ∧
      |W/(ζ'*S')-W/(ζ*S)|≤12*((e+1:ℕ):ℝ)/(m*ζ) := by
  dsimp only
  let r := 1-3/m
  obtain ⟨hr,hr1,hhalf,hU⟩ := bflNoise_scale_and_rescale e m hm
  have hm0 : 0<m := lt_of_lt_of_le (by positivity) hm
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · exact (show S/2=S*((1:ℝ)/2) by ring).trans_le (mul_le_mul_of_nonneg_left hhalf hS.le)
  · exact (le_div_iff₀ hr).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr1 hζ.le])
  · change |W/((ζ/r)*(S*r^e))-W/(ζ*S)|≤_
    rw [show W/((ζ/r)*(S*r^e))-W/(ζ*S)=
      (W/(ζ*S))*(r/r^e-1) by field_simp [hr.ne', hS.ne', hζ.ne'],
      abs_mul,abs_of_nonneg (by positivity : 0≤W/(ζ*S))]
    have hB : W/(ζ*S)≤2/ζ := by
      apply (div_le_iff₀ (show 0<ζ*S by positivity)).mpr
      rwa [show 2/ζ*(ζ*S)=2*S by field_simp]
    refine (mul_le_mul hB hU (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring

set_option maxHeartbeats 1800000 in
/-- Deterministic signed entrance jump on every actual next
triangle, including the motion of the target and predecessor scales. -/
theorem bflNoise_entrance_jump_actual (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hRootS : ∀ e∈s.edges,1<e.2) (hRootT : ∀ e∈t.edges,1<e.2)
    {N : ℕ} (a b : Fin N) (g : Graph) (hnd : g.Nodup) (u : Offer)
    (m S U ζ A : ℝ) (hmS : 6*((s.edges.card+1:ℕ):ℝ)≤m)
    (hmT : 6*((t.edges.card+1:ℕ):ℝ)≤m)
    (hS : 0<S) (hU : 0<U) (hζ : 0<ζ) (hA : 0<A) (hA' : 1/m≤A)
    (hWS : (bflRootedCopies s hs.1 N a b g:ℝ)≤2*S)
    (hWT : (bflRootedCopies t ht.1 N a b g:ℝ)≤2*U)
    (hPinS : ∀ (pin : Fin (s.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) g≤A*S)
    (hPinT : ∀ (pin : Fin (t.last+1)) (tip : Fin N),1<pin.val →
      rootedExtCount (bflNoisePinRoster t ht a b pin tip) (bflTestEdges t) g≤A*U) :
    let r := 1-3/m; let ζ' := ζ/r;
    let S' := S*r^s.edges.card; let U' := U*r^t.edges.card;
    let W (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
    let V (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
    |(W (removeOffer g u)/(ζ'*S')-V (removeOffer g u)/(ζ'*U'))-
      (W g/(ζ*S)-V g/(ζ*U))|≤
      (12*((s.edges.card+1:ℕ):ℝ)+12*((t.edges.card+1:ℕ):ℝ)+
       6*((s.last+1:ℕ):ℝ)+6*((t.last+1:ℕ):ℝ))*A/ζ := by
  dsimp only
  let W (G : Graph) := (bflRootedCopies s hs.1 N a b G:ℝ)
  let V (G : Graph) := (bflRootedCopies t ht.1 N a b G:ℝ)
  let r := 1-3/m
  let ζ' := ζ/r
  let S' := S*r^s.edges.card
  let U' := U*r^t.edges.card
  obtain ⟨hSP,hζP,hS2,hζ2,hRS⟩ := bflNoise_actual_rescale_jump (s.edges.card) m S ζ
    (W g) hmS hS hζ (by exact Nat.cast_nonneg _) hWS
  obtain ⟨hUP,_,hU2,_,hRU⟩ := bflNoise_actual_rescale_jump (t.edges.card) m U ζ
    (V g) hmT hU hζ (by exact Nat.cast_nonneg _) hWT
  have hS2' : S/2≤S' := hS2
  have hU2' : U/2≤U' := hU2
  have hζP' : 0<ζ' := hζP
  have hζ2' : ζ≤ζ' := hζ2
  have HS := bflNoise_actual_deletion_jump s hs hRootS a b g hnd u (A*S) (by positivity)
    (fun pin tip hp _ => hPinS pin tip hp)
  have HT := bflNoise_actual_deletion_jump t ht hRootT a b g hnd u (A*U) (by positivity)
    (fun pin tip hp _ => hPinT pin tip hp)
  have hloss (l : LadderState) (C C' L : ℝ) (hC : 0<C) (hC' : C/2≤C')
      (hL : 0≤L ∧ L≤3*((l.last-1:ℕ):ℝ)*(A*C)) :
      |L/(ζ'*C')|≤6*((l.last+1:ℕ):ℝ)*A/ζ := by
    have hC'0 : 0<C' := by linarith only [hC,hC']
    rw [abs_div,abs_of_nonneg hL.1,abs_of_pos (mul_pos hζP' hC'0)]
    apply (div_le_iff₀ (mul_pos hζP' hC'0)).mpr
    have hD : ((l.last-1:ℕ):ℝ)≤((l.last+1:ℕ):ℝ) := by exact_mod_cast (show l.last-1≤l.last+1 by omega)
    have h1 := mul_le_mul_of_nonneg_right hD (show 0≤3*(A*C) by positivity)
    have h2 := mul_le_mul hζ2' hC' (show 0≤C/2 by positivity) hζP'.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤6*((l.last+1:ℕ):ℝ)*A/ζ by positivity)
    refine hL.2.trans (le_trans ?_ h3)
    rw [show 6*((l.last+1:ℕ):ℝ)*A/ζ*(ζ*(C/2))=3*((l.last+1:ℕ):ℝ)*(A*C) by field_simp; ring]
    linarith only [h1]
  have hSjump := hloss s S S' (W g-W (removeOffer g u)) hS hS2' HS
  have hTjump := hloss t U U' (V g-V (removeOffer g u)) hU hU2' HT
  have hbound (e : ℕ) : 12*((e+1:ℕ):ℝ)/(m*ζ)≤12*((e+1:ℕ):ℝ)*A/ζ := by
    have H := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA' (show 0≤12*((e+1:ℕ):ℝ) by positivity)) hζ.le
    simpa only [mul_one_div,div_div] using H
  change |(W (removeOffer g u)/(ζ'*S')-V (removeOffer g u)/(ζ'*U'))-
    (W g/(ζ*S)-V g/(ζ*U))|≤_
  rw [show (W (removeOffer g u)/(ζ'*S')-V (removeOffer g u)/(ζ'*U'))-
    (W g/(ζ*S)-V g/(ζ*U))=
      ((W g/(ζ'*S')-W g/(ζ*S))-(V g/(ζ'*U')-V g/(ζ*U)))-
      ((W g-W (removeOffer g u))/(ζ'*S')-(V g-V (removeOffer g u))/(ζ'*U')) by ring]
  have H := (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((show |W g/(ζ'*S')-W g/(ζ*S)|≤_ from hRS).trans (hbound _))
      ((show |V g/(ζ'*U')-V g/(ζ*U)|≤_ from hRU).trans (hbound _))))
    ((abs_sub _ _).trans (add_le_add hSjump hTjump)))
  exact H.trans_eq (by ring)

end JSP960.BookPrivateCavity

