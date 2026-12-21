module

public import Response.SAT.GScalarZ
public import Response.SAT.GTwoArms
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive)
variable {P : Law} {r D a b A B c e t : ℝ}

def squareScale : ℝ := 46/73

def mixZ (i : Bool) (f : ℝ → ℝ → ℝ) :=
  blend (fun t => f (1-t) 1) +
  if i then 1.073*(blend (fun t => f 1 (1-t))-f 1 1-
    β*(f 1 1+(squareScale/0.73)*f squareScale squareScale-f 1 0.73-f 0.73 1)) else 0

def massZ (A B : ℝ) := A+B-A*B
def billZ (A B W c e : ℝ) := W / massZ (c*A) (e*B)
def hitZ (A B : ℝ) := A*(1-B)/massZ A B

theorem mass_pos (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1) :
    0 < massZ A B := by
  unfold massZ
  linarith only [hb.1,mul_le_of_le_one_right ha.1.le hb.2]

theorem prod_pos (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1) :
    A*B ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos ha.1 hb.1,(mul_le_of_le_one_right ha.1.le hb.2).trans ha.2⟩

theorem one_price (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1)
    (W t : ℝ) :
    W/massZ A B * lens t (hitZ A B) = billZ A B W (1-t) 1 := by
  have h := mass_pos ha hb
  unfold lens hitZ billZ
  rw [one_mul, ←mul_div_assoc, mul_one,←mul_div_assoc,sub_div' h.ne',div_div_eq_mul_div,
    div_mul_cancel₀ _ h.ne']
  congr 1
  unfold massZ
  ring

theorem other_price (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1)
    (W t : ℝ) :
    W/massZ A B * lens t (hitZ B A) = billZ A B W 1 (1-t) := by
  rw [show massZ A B = massZ B A by unfold massZ;ring,one_price hb ha W t]
  unfold billZ massZ
  ring

theorem joint_price (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1)
    (W : ℝ) :
    W/massZ A B * lens 0.27 (hitZ B A + hitZ A B) =
      squareScale/0.73 * billZ A B W squareScale squareScale := by
  have h := mass_pos ha hb
  unfold lens hitZ billZ
  rw [show massZ B A = massZ A B by unfold massZ;ring,←add_div,←mul_div_assoc,mul_one,
      ←mul_div_assoc,sub_div' h.ne',div_div_eq_mul_div,div_mul_cancel₀ _ h.ne']
  let u := massZ A B-0.27*(B*(1-A)+A*(1-B))
  have he : massZ (squareScale*A) (squareScale*B) = (squareScale/0.73)*u := by
    unfold u squareScale massZ
    ring
  rw [he,←mul_div_assoc,mul_div_mul_left _ _ (by norm_num [squareScale] : squareScale/0.73 ≠ 0)]
  simp [u]

theorem mix_at (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1)
    (W : ℝ) (i : Bool) :
    W/massZ A B * ceilingFee i (hitZ B A) (hitZ A B) = mixZ i (billZ A B W) := by
  have hl : W/massZ A B * five (hitZ A B) = blend (fun t => billZ A B W (1-t) 1) := by
    simp only [five,blend,mul_add]
    simp only [←one_price ha hb]
    ring
  have hr : W/massZ A B * five (hitZ B A) = blend (fun t => billZ A B W 1 (1-t)) := by
    simp only [five,blend,mul_add]
    simp only [←other_price ha hb]
    ring
  have he : W/massZ A B = billZ A B W 1 1 := by simp [billZ]
  have hz : W/massZ A B * bump (hitZ B A) (hitZ A B) =
      billZ A B W 1 1+(squareScale/0.73)*billZ A B W squareScale squareScale-
      billZ A B W 1 0.73-billZ A B W 0.73 1 := by
    rw [bump,mul_sub,mul_sub,mul_add,mul_one,joint_price ha hb,other_price ha hb,
      one_price ha hb,he]
    norm_num
  cases i
  · simpa [mixZ,ceilingFee] using hl
  simp only [mixZ,ceilingFee,ite_true]
  rw [mul_add,hl,mul_left_comm (_/_) 1.073,mul_sub (_/_),mul_sub (_/_),hr,mul_one,
    mul_left_comm (_/_) β,hz,he]

theorem side_eq (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    side false a b D = hitZ (D*a) b ∧ side true a b D = hitZ b (D*a) := by
  have h := mass_pos (prod_pos hD ha) hb
  have hw : base a b D = massZ (D*a) b := by unfold base massZ;ring
  constructor <;> rw [side,slope,right_eq,hw] <;> simp only [left,Green.model,Green.Coeff.eval,
    Green.plane,ite_true,Bool.false_eq_true,ite_false,hitZ]
  · rw [sub_div' h.ne'];congr 1;unfold massZ;ring
  rw [show massZ b (D*a) = massZ (D*a) b by unfold massZ;ring,sub_div' h.ne']
  congr 1
  unfold massZ
  ring

def deskZ (r D : ℝ) (z : Input) :=
  billZ (r*z.1.val) (D*z.2.val) (√(r*D)*z.1.val*z.2.val)

def panelZ (P : Law) (r D c e : ℝ) := Z P (c*r) (e*D)/√(c*e)

theorem desk_eq (r D : ℝ)
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (he : e ∈ Set.Ioc (0:ℝ) 1) (z : Input) :
    deskZ r D z c e = atomZ (c*r) (e*D) z.1.val z.2.val/√(c*e) := by
  have h := (sqrt_pos.mpr (mul_pos hc.1 he.1)).ne'
  unfold deskZ billZ atomZ massZ
  rw [show c*r*(e*D) = (c*e)*(r*D) by ring, sqrt_mul (mul_pos hc.1 he.1).le,
    div_right_comm, mul_assoc _ _ z.1.val,mul_assoc (√(c*e)) _ z.2.val,
    mul_div_cancel_left₀ _ h]
  ring

theorem scaled_mix (i : Bool) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    atomZ r D a b * ceilingFee i (hitZ (D*b) (r*a)) (hitZ (r*a) (D*b)) =
      mixZ i (billZ (r*a) (D*b) (√(r*D)*a*b)) := by
  rw [←mix_at (prod_pos hr ha) (prod_pos hD hb)]
  unfold atomZ massZ
  ring



def Bill (P : Law) (f : Input → ℝ) (x : ℝ) :=
  Integrable f (independent P P) ∧ (∫ z, f z ∂independent P P) = x

variable {f g : Input → ℝ} {x y : ℝ}

theorem Bill.add (hf : Bill P f x) (hg : Bill P g y) :
    Bill P (fun z => f z + g z) (x+y) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩
theorem Bill.sub (hf : Bill P f x) (hg : Bill P g y) :
    Bill P (fun z => f z - g z) (x-y) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩
theorem Bill.scaled (hf : Bill P f x) (a : ℝ) :
    Bill P (fun z => a*f z) (a*x) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2]⟩

theorem Bill.blended {F : Input → ℝ → ℝ} {X : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ico (0:ℝ) 1, Bill P (fun z => F z t) (X t)) :
    Bill P (fun z => blend (F z)) (blend X) :=
  (((((hf 0 (by norm_num)).scaled 0.48806).add ((hf 0.2 (by norm_num)).scaled 0.06759)).add
      ((hf 0.54 (by norm_num)).scaled 0.15818)).add ((hf 0.56 (by norm_num)).scaled 0.28277)).add
      ((hf 0.99 (by norm_num)).scaled 0.00340)

theorem desk_bill (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (he : e ∈ Set.Ioc (0:ℝ) 1) :
    Bill P (fun z => deskZ r D z c e) (panelZ P r D c e) := by
  simp_rw [desk_eq r D hc he]
  exact ⟨(Z_int (prod_pos hc hr) (prod_pos he hD) hp hp).div_const _,
    by rw [integral_div];rfl⟩

theorem mix_bill (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    Bill P (fun z => mixZ i (deskZ r D z)) (mixZ i (panelZ P r D)) := by
  have h1 : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h2 : (0.73:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h3 : squareScale ∈ Set.Ioc (0:ℝ) 1 := by norm_num [squareScale]
  have he {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) : 1-t ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩
  have hl := Bill.blended (F:=fun z t => deskZ r D z (1-t) 1)
    (X:=fun t => panelZ P r D (1-t) 1) fun _ ht => desk_bill hp hr hD (he ht) h1
  have hu := Bill.blended (F:=fun z t => deskZ r D z 1 (1-t))
    (X:=fun t => panelZ P r D 1 (1-t)) fun _ ht => desk_bill hp hr hD h1 (he ht)
  cases i
  · simpa [mixZ] using hl
  simp only [mixZ,ite_true]
  have hb := (((desk_bill hp hr hD h1 h1).add ((desk_bill hp hr hD h3 h3).scaled
    (squareScale/0.73))).sub (desk_bill hp hr hD h1 h2)).sub (desk_bill hp hr hD h2 h1)
  exact hl.add (((hu.sub (desk_bill hp hr hD h1 h1)).sub (hb.scaled β)).scaled 1.073)

theorem scaled_price (hp : Alive P) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (i : Bool) (s r : UnitInterval) (hs : 0 < s.val) (hr : 0 < r.val) :
    √D * panelCost P.toMeasure (splitFee D i) (s,r) =
      mixZ i (panelZ P r.val (s.val*D)) := by
  have hu := prod_pos (A:=s.val) ⟨hs,s.property.2⟩ hD
  have hv : r.val ∈ Set.Ioc (0:ℝ) 1 := ⟨hr,r.property.2⟩
  rw [← (mix_bill hp hv hu i).2]
  unfold panelCost
  rw [←integral_prod_swap,←integral_const_mul]
  refine integral_congr_ae ?_
  have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hh : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
  filter_upwards [hl,hh] with z ha hb
  have ha' : z.1.val ∈ Set.Ioc (0:ℝ) 1 := ⟨ha,z.1.property.2⟩
  have hb' : z.2.val ∈ Set.Ioc (0:ℝ) 1 := ⟨hb,z.2.property.2⟩
  have hs' := prod_pos hb' (show s.val ∈ Set.Ioc (0:ℝ) 1 from ⟨hs,s.property.2⟩)
  obtain ⟨he,hf⟩ := side_eq hs' (prod_pos ha' hv) hD
  simp only [baseline,Prod.fst_swap,Prod.snd_swap,splitFee,mult,he,hf,deskZ]
  rw [←scaled_mix i hv hu ha' hb',show D*(z.2.val*s.val) = s.val*D*z.2.val by ring,
    mul_comm z.1.val r.val]
  unfold base atomZ
  rw [sqrt_mul hr.le,sqrt_mul hs.le]
  ring

end Response.SAT.Frame
#print axioms Response.SAT.Frame.mix_at
#print axioms Response.SAT.Frame.mix_bill
#print axioms Response.SAT.Frame.scaled_price
