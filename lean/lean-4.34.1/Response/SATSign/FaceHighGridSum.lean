module

public import Response.SATSign.FaceHighGridRound
@[expose] public section

namespace Response.SATSign.WarningGrid
open Response.SATModel.Field.Mesh
open Response.SATModel.Pack
open Response.ER (UnitInterval Law)
open MeasureTheory
open Response.SAT (independent)

def old : List Atom := [
    ⟨10000000000000000000000,10^22,48249205082877470698⟩,
    ⟨9277434863285528690688,10^22,158825582877525999616⟩,
    ⟨8500160902253981466624,10^22,194457012257241169920⟩,
    ⟨7595721232249684754432,10^22,320715353228035555328⟩,
    ⟨6703200460356393631744,10^22,559367250830963900416⟩,
    ⟨5419941884591870050304,10^22,935798465349539332096⟩,
    ⟨4723665527410146672640,10^22,214185105909818163200⟩,
    ⟨4065696597405990912000,10^22,1088628469862545358848⟩,
    ⟨3127034442588536963072,10^22,1146978258187347034112⟩,
    ⟨2375208190954581262336,10^22,1070948756635172864000⟩,
    ⟨1891906579819820744704,10^22,498747265796696244224⟩,
    ⟨1604135677751728275456,10^22,818570116378082148352⟩,
    ⟨1153251210380626100224,10^22,921835572862737711104⟩,
    ⟨784730519807207931904,10^22,682095729323641798656⟩,
    ⟨629760993480151531520,10^22,109472352968121860096⟩,
    ⟨505395035491347660800,10^22,414189331484082962432⟩,
    ⟨383883980175521415168,10^22,174610849843416891392⟩,
    ⟨291587569893972672512,10^22,242100483198036639744⟩,
    ⟨198410947443703382016,10^22,140189691865911246848⟩,
    ⟨159228515045117394944,10^22,56836775279713812480⟩,
    ⟨120945541250778726400,10^22,68891752077622050816⟩,
    ⟨91866861562447036416,10^22,43860550885717843968⟩,
    ⟨66045267093148344320,10^22,35461473035836227584⟩,
    ⟨47481509994114940928,10^22,20346027185686417408⟩,
    ⟨40259273384597544960,10^22,1261581163215443968⟩,
    ⟨32308823683450032128,10^22,15500797935085862912⟩,
    ⟨20808059174495408128,10^22,8651604212286241792⟩,
    ⟨14158857103468107776,10^22,3493486172886475264⟩,
    ⟨10754673152520206336,10^22,1813440719173624320⟩,
    ⟨8630827370839856128,10^22,1326911730851555840⟩,
    ⟨6204906636050643968,10^22,998120887144507904⟩,
    ⟨4979554215032769536,10^22,549287845008839872⟩,
    ⟨3388340833634285056,10^22,522679216467901056⟩,
    ⟨2435958642256205312,10^22,176358575339578848⟩,
    ⟨1751268481576599552,10^22,166668169114997728⟩,
    ⟨1330214718888103936,10^22,49504466359607160⟩,
    ⟨956322931969135872,10^22,67180423048908928⟩,
    ⟨650730547475436288,10^22,26438097518773672⟩,
    ⟨442790015027420352,10^22,18593333139860916⟩,
    ⟨318332250729891776,10^22,4610263181863481⟩,
    ⟨228856610166521760,10^22,6616122102335978⟩,
    ⟨155725625987435040,10^22,1265837140127821⟩,
    ⟨118284844371813552,10^22,1862006100724424⟩,
    ⟨85037781924198544,10^22,585681152021185⟩,
    ⟨55873804177420288,10^22,615954682167009⟩,
    ⟨38209938462825752,10^22,101545862611433⟩,
    ⟨28734418380711352,10^22,80043715491351⟩,
    ⟨23762189738479260,10^22,107760874875503⟩,
    ⟨12220265142842004,10^22,52157369292047⟩,
    ⟨5715007736466630,10^22,13179760384662⟩,
    ⟨2672717248447324,10^22,3114124396127⟩,
    ⟨1249940125989109,10^22,759912473965⟩,
    ⟨642811118014488,10^22,86908022392⟩,
    ⟨483403123581872,10^22,98274413839⟩,
    ⟨226071411610963,10^22,26412680276⟩,
    ⟨140590432574810,10^22,4155413159⟩,
    ⟨87431089100227,10^22,4039328241⟩,
    ⟨44963494622806,10^22,575895841⟩,
    ⟨27962125392369,10^22,572198749⟩,
    ⟨7395346343896,10^22,68246630⟩,
    ⟨1617450153539,10^22,1332953⟩,
    ⟨756427134172,10^22,819416⟩]

def newAtom (p : ℕ×ℕ) : Atom := ⟨31^p.1,32^p.1,p.2⟩
def new : List Atom := small.map newAtom
def budget (l : List Atom) := (l.map Atom.weight).sum

def pairLo (D t : ℕ) (l : List Atom) : ℕ :=
  (l.map fun a=>(l.map fun b=>a.weight*b.weight*atomLo D t a b).sum).sum

def pairHi (D t : ℕ) (l : List Atom) : ℕ :=
  (l.map fun a=>(l.map fun b=>a.weight*b.weight*atomHi D t a b).sum).sum

noncomputable def pairPrice (t : ℕ) (l : List Atom) : ℝ :=
  (l.map fun a=>(l.map fun b=>(a.weight:ℝ)*b.weight*atomPrice t a b).sum).sum/(budget l:ℝ)^2

theorem new_mass : budget new=10^18 := by decide +kernel
theorem old_mass : budget old=10^22 := by decide +kernel
theorem old_pos (a : Atom) (h : a∈old) : PosAtom a := by
  have H : old.all (fun p=>decide (0<p.num ∧ p.num≤p.den))=true := by decide +kernel
  change 0<a.num ∧ a.num≤a.den
  exact of_decide_eq_true ((List.all_eq_true.mp H) a h)
theorem new_pos (a : Atom) (h : a∈new) : PosAtom a := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 h
  exact ⟨Nat.pow_pos (by decide),Nat.pow_le_pow_left (by decide) _⟩

private theorem sumMap_le {X : Type} (l : List X) (f g : X→ℝ)
    (h : ∀ a∈l,f a≤g a) : (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact add_le_add (h a List.mem_cons_self) (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

private theorem sumMap_div {X : Type} (l : List X) (f : X→ℝ) (D : ℝ) :
    (l.map (fun a=>f a/D)).sum=(l.map f).sum/D := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,add_div]

private theorem sumMap_weight {X : Type} (l : List X) (f : X→ℝ) (w : ℝ) :
    (l.map (fun x=>w*f x)).sum=w*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem sumMap_cast {X : Type} (l : List X) (f : X→ℕ) :
    ((l.map f).sum:ℝ)=(l.map (fun a=>(f a:ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem pair_bounds {D : ℕ} (hD : 0<D) (l : List Atom)
    (hl : ∀ a∈l,PosAtom a) (t : ℕ) :
    ((pairLo D t l:ℕ):ℝ)/(D*(budget l:ℝ)^2)≤pairPrice t l ∧
      pairPrice t l≤((pairHi D t l:ℕ):ℝ)/(D*(budget l:ℝ)^2) := by
  have hL : ((pairLo D t l:ℕ):ℝ)/D ≤
        (l.map fun a=>(l.map fun b=>(a.weight:ℝ)*b.weight*atomPrice t a b).sum).sum := by
    unfold pairLo
    rw [sumMap_cast,← sumMap_div]
    refine sumMap_le _ _ _ fun a ha=>?_
    rw [sumMap_cast,← sumMap_div]
    exact sumMap_le _ _ _ fun b hb=>by
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (atom_bounds hD (hl a ha) (hl b hb) t).1 (by positivity)
  have hU : (l.map fun a=>(l.map fun b=>(a.weight:ℝ)*b.weight*atomPrice t a b).sum).sum≤
        ((pairHi D t l:ℕ):ℝ)/D := by
    unfold pairHi
    rw [sumMap_cast,← sumMap_div]
    refine sumMap_le _ _ _ fun a ha=>?_
    rw [sumMap_cast,← sumMap_div]
    exact sumMap_le _ _ _ fun b hb=>by
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (atom_bounds hD (hl a ha) (hl b hb) t).2 (by positivity)
  unfold pairPrice
  simp only [← div_div]
  exact ⟨div_le_div_of_nonneg_right hL (sq_nonneg _),div_le_div_of_nonneg_right hU (sq_nonneg _)⟩

theorem sumNat_is_map {X : Type} (l : List X) (w : X→ℕ) (f : X→ℕ) :
    Batch.sumNat w f l=(l.map (fun a=>w a*f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Batch.sumNat,List.map_cons,List.sum_cons,ih]

theorem sumReal_is_map {X : Type} (l : List X) (w : X→ℕ) (f : X→ℝ) :
    Batch.sumReal w f l=(l.map (fun a=>(w a:ℝ)*f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Batch.sumReal,List.map_cons,List.sum_cons,ih]

theorem highPrice_mesh (t : ℕ) : highPriorCoefficient surrogate surrogate t=pairPrice t new := by
  have hf := highPriceTest_integrable surrogate surrogate t
  change Integrable (fun p:Response.SAT.Input=>highPriceTest t p.1 p.2) (independent (law small small_pos) (law small small_pos)) at hf
  unfold highPriorCoefficient
  unfold surrogate
  change (∫ x:Response.SAT.Input,highPriceTest t x.1 x.2 ∂independent (law small small_pos) (law small small_pos))=_
  rw [pair_eval small small_pos hf,pair_small]
  unfold pairPrice
  rw [new_mass]
  norm_num [sampleMass]
  congr 1
  change Batch.sumReal Prod.snd (fun p=>Batch.sumReal Prod.snd
    (fun q=>highPriceTest t (position p.1) (position q.1)) small) small=_
  rw [sumReal_is_map]
  unfold new
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [sumReal_is_map,← sumMap_weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have ap : PosAtom (newAtom a) := new_pos _ (List.mem_map.2 ⟨a,ha,rfl⟩)
  have bp : PosAtom (newAtom b) := new_pos _ (List.mem_map.2 ⟨b,hb,rfl⟩)
  have hE (p : ℕ×ℕ) : (position p.1).val=surv (newAtom p) := by
    unfold position surv newAtom
    push_cast
    rw [div_pow]
  rw [atomPrice_eq ap bp _ _ (hE a) (hE b)]
  simp only [Function.comp_apply,newAtom,mul_assoc]

end Response.SATSign.WarningGrid
