module

public import Response.Zigzag.OffDiagonal
public import Response.Zigzag.Unit
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Uniform
variable {Ω : Type} [Fintype Ω] {P : Palm I Ω}

theorem mgf {x p : ℝ} (hx : x ≤ 1/2) (hp : 0 ≤ p) :
    1-p+p*exp x ≤ exp (p*x + 2*p*x^2) := by
  have he := add_one_le_exp (-x)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
  have hh : exp x ≤ 1+x+2*x^2 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < -x+1)
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  linarith [mul_le_mul_of_nonneg_left hh hp,add_one_le_exp (p*x + 2*p*x^2)]

omit [Fintype I] in
theorem bernoulli {M : ℝ} {a : I → ℝ} (ha : ∀ i, |a i| ≤ M) (hm : M ≤ 1/2)
    (s : Finset I) :
    P.iid s (fun t => exp (∑ i ∈ t, a i)) ≤
      exp (∑ i ∈ s, (P.p i * a i + 2*P.p i*M^2)) := by
  induction s using Finset.induction_on with
  | empty => simp [Palm.iid]
  | @insert i s hi ih =>
    have he : P.iid s (fun t => exp (∑ j ∈ insert i t, a j)) =
        exp (a i)*P.iid s (fun t => exp (∑ j ∈ t, a j)) := by
      unfold Palm.iid
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      dsimp only
      rw [sum_insert (fun h => hi (mem_powerset.mp ht h)),exp_add]
      ring
    rw [P.iid_step hi,he,sum_insert hi,exp_add,← mul_assoc (P.p i),← add_mul]
    have hp := P.range i
    apply mul_le_mul _ ih _ (exp_pos _).le
    · apply (mgf (((le_abs_self _).trans (ha i)).trans hm) hp.1).trans
      apply exp_le_exp.mpr
      have hh := pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      rw [sq_abs] at hh
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by have := hp.1;positivity))
    unfold Palm.iid
    exact sum_nonneg fun t _ => mul_nonneg (mul_nonneg
      (prod_nonneg (fun j _ => (P.range j).1))
      (prod_nonneg (fun j _ => sub_nonneg.mpr (P.range j).2))) (exp_pos _).le

end Uniform

namespace Uniform
variable {Ω : Type} [Fintype Ω] {P : Palm I Ω}
  {V : Type} [Fintype V] [Nonempty V] {a : V → I → ℝ} {M : ℝ}

def diff (P : Palm I Ω) (a : I → ℝ) (s : Finset I) :=
  (∑ i ∈ s, a i) - ∑ i, P.p i * a i

def worst (P : Palm I Ω) (a : V → I → ℝ) (s : Finset I) :=
  univ.sup' univ_nonempty fun v => |diff P (a v) s|

theorem attain (P : Palm I Ω) (a : V → I → ℝ) (s : Finset I) :
    ∃ v, worst P a s = |diff P (a v) s| := by
  obtain ⟨v,_,he⟩ := exists_mem_eq_sup' univ_nonempty (fun v => |diff P (a v) s|)
  exact ⟨v,he⟩

theorem point (P : Palm I Ω) (a : V → I → ℝ) (s : Finset I) (v : V) :
    |diff P (a v) s| ≤ worst P a s := le_sup' (fun v => |diff P (a v) s|) (mem_univ v)

theorem lipschitz (P : Palm I Ω) (ha : ∀ v i, |a v i| ≤ M)
    (s : Finset I) (i : I) (hi : i ∉ s) : |Palm.inc (worst P a) i s| ≤ M := by
  obtain ⟨v,hv⟩ := attain P a s
  obtain ⟨u,hu⟩ := attain P a (insert i s)
  have he (v : V) : abs (|diff P (a v) (insert i s)| - |diff P (a v) s|) ≤ M := by
    apply (abs_abs_sub_abs_le _ _).trans
    rw [diff,diff,sum_insert hi,sub_sub_sub_cancel_right,add_sub_cancel_right]
    exact ha v i
  rw [Palm.inc,abs_le]
  constructor
  · linarith [(abs_le.mp (he v)).1,point P a (insert i s) v]
  linarith [(abs_le.mp (he u)).2,point P a s u]

theorem bound (P : Palm I Ω) (ha : ∀ v i, |a v i| ≤ M) :
    P.Bound univ (fun _ _ => 2*M) (worst P a) := by
  intro i _ j _ hn _ s hi _
  have hx := abs_le.mp (lipschitz P ha (insert j s) i (by simp [hn.symm,hi]))
  have hy := abs_le.mp (lipschitz P ha s i hi)
  linarith
end Uniform

namespace Uniform
variable {Ω : Type} [Fintype Ω] (P : Palm I Ω) {a : I → ℝ} {M t : ℝ}

theorem mgf_center (ha : ∀ i, |a i| ≤ M) (ht : |t| * M ≤ 1/2) :
    P.iid univ (fun s => exp (t*diff P a s)) ≤ exp (2*(∑ i, P.p i)*(t*M)^2) := by
  let c := ∑ i, P.p i*a i
  have he : P.iid univ (fun s => exp (t*diff P a s)) =
      P.iid univ (fun s => exp (∑ i ∈ s, t*a i))/exp (t*c) := by
    unfold Palm.iid
    rw [sum_div]
    apply sum_congr rfl
    intro s _
    dsimp only [diff,c]
    rw [mul_sub,exp_sub,mul_sum,← mul_div_assoc]
  rw [he,div_le_iff₀ (exp_pos _),← exp_add]
  have hh (i : I) : |t*a i| ≤ |t| * M := by rw [abs_mul];exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
  apply (bernoulli hh ht _).trans_eq
  congr 1
  unfold c
  rw [sum_add_distrib,← sum_mul,← mul_sum,add_comm]
  rw [mul_pow,mul_pow,sq_abs]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Uniform

namespace Uniform
variable {Ω : Type} [Fintype Ω] (P : Palm I Ω) {V : Type} [Fintype V] [Nonempty V]
    {a : V → I → ℝ} {M t : ℝ}

theorem mgf_worst (ha : ∀ v i, |a v i| ≤ M) (ht : 0 < t) (hm : t*M ≤ 1/2) :
    P.iid univ (fun s => exp (t*worst P a s)) ≤
      (Fintype.card V:ℝ) * (2*exp (2*(∑ i, P.p i)*(t*M)^2)) := by
  let f (s : Finset I) v := exp (t*diff P (a v) s) + exp ((-t)*diff P (a v) s)
  have he (s : Finset I) : exp (t*worst P a s) ≤ ∑ v, f s v := by
    obtain ⟨v,hv⟩ := attain P a s
    apply le_trans _ (single_le_sum (f := f s) (fun _ _ => by unfold f;positivity) (mem_univ v))
    rw [hv]
    unfold f
    rcases le_total 0 (diff P (a v) s) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hh (v : V) : P.iid univ (fun s => f s v) ≤ 2*exp (2*(∑ i, P.p i)*(t*M)^2) := by
    have hy := mgf_center P (ha v) (show |-t| * M ≤ 1/2 by rw [abs_neg,abs_of_pos ht];exact hm)
    have hx := mgf_center P (ha v) (show |t| * M ≤ 1/2 by rw [abs_of_pos ht];exact hm)
    rw [neg_mul,neg_sq] at hy
    unfold f Palm.iid
    simp only [mul_add,sum_add_distrib]
    rw [two_mul]
    exact add_le_add hx hy
  have hu := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  apply le_trans _ hu
  unfold Palm.iid
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_le_sum
  intro s _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (he s) (mul_nonneg
    (prod_nonneg (fun j _ => (P.range j).1))
    (prod_nonneg (fun j _ => sub_nonneg.mpr (P.range j).2)))
end Uniform

namespace Uniform
variable {Ω : Type} [Fintype Ω] (P : Palm I Ω) {V : Type} [Fintype V] [Nonempty V]
    {a : V → I → ℝ} {M t : ℝ}

omit [Fintype I] in
theorem normalized (s : Finset I) : P.iid s (fun _ => 1) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Palm.iid]
  | @insert i s hi ih => rw [P.iid_step hi,ih];ring

theorem jensen {f : Finset I → ℝ} {u : ℝ}
    (hu : P.iid univ (fun s => exp (t*f s)) ≤ exp u) :
    t*P.iid univ f ≤ u := by
  have he (s : Finset I) : (t*f s-u+1)*exp u ≤ exp (t*f s) := by
    have hh := add_one_le_exp (t*f s-u)
    rw [exp_sub,le_div_iff₀ (exp_pos _)] at hh
    exact hh
  have hh : (t*P.iid univ f + (1-u)*P.iid univ (fun _ => 1))*exp u ≤
      P.iid univ (fun s => exp (t*f s)) := by
    unfold Palm.iid
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul]
    apply sum_le_sum
    intro s _
    have hz : 0 ≤ (∏ i ∈ s, P.p i)* ∏ i ∈ univ \ s, (1-P.p i) :=
      mul_nonneg (prod_nonneg fun i _ => (P.range i).1)
        (prod_nonneg fun i _ => sub_nonneg.mpr (P.range i).2)
    apply le_trans _ (mul_le_mul_of_nonneg_left (he s) hz)
    exact le_of_eq (by ring)
  rw [normalized] at hh
  have hw := (mul_le_iff_le_one_left (exp_pos _)).mp (hh.trans hu)
  linarith

theorem iid_worst (ha : ∀ v i, |a v i| ≤ M) (ht : 0 < t) (hm : t*M ≤ 1/2) :
    t * P.iid univ (worst P a) ≤ log (Fintype.card V*2:ℝ) + 2*(∑ i, P.p i)*(t*M)^2 := by
  apply jensen
  rw [exp_add,exp_log (by positivity),mul_assoc]
  exact mgf_worst P ha ht hm
end Uniform

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]
namespace Uniform
variable {Ω : Type} [DecidableEq Ω]

def duplicate (a : I → Finset Ω) (T : Finset I) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ((a i ∩ a j).card:ℝ)

omit [Fintype I] in
theorem loss (a : I → Finset Ω) (T : Finset I) :
    (∑ i ∈ T, ((a i).card:ℝ)) ≤ (T.biUnion a).card + duplicate a T := by
  induction T using Finset.induction_on with
  | empty => simp [duplicate]
  | @insert i T hi ih =>
    have hh : duplicate a T + (∑ j ∈ T, ((a i ∩ a j).card:ℝ)) ≤ duplicate a (insert i T) := by
      unfold duplicate
      rw [sum_insert hi,sum_insert hi,ite_eq_left rfl,zero_add,add_comm]
      apply add_le_add
      · exact le_of_eq (sum_congr rfl fun j hj => by rw [ite_eq_right
          (show i ≠ j from fun he => hi (he.symm ▸ hj))])
      exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_insert i T)
        (fun _ _ _ => by split <;> positivity)
    have hu : ((a i ∩ T.biUnion a).card:ℝ) ≤ ∑ j ∈ T, ((a i ∩ a j).card:ℝ) := by
      have he : a i ∩ T.biUnion a = T.biUnion (fun j => a i ∩ a j) := by
        ext u; simp;grind
      rw [he]
      exact_mod_cast card_biUnion_le
    rw [sum_insert hi,biUnion_insert]
    have he := congrArg (Nat.cast (R := ℝ)) (card_union_add_card_inter (a i) (T.biUnion a))
    push_cast at he
    linarith

omit [Fintype I] in
theorem loss_abs (a : I → Finset Ω) (T : Finset I) :
    |((T.biUnion a).card:ℝ) - ∑ i ∈ T, ((a i).card:ℝ)| ≤ duplicate a T := by
  have hh : ((T.biUnion a).card:ℝ) ≤ ∑ i ∈ T, ((a i).card:ℝ) := by exact_mod_cast card_biUnion_le
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith [loss a T]
end Uniform

namespace Uniform
variable {n b : ℕ}

def places (i : Label n b) := inside i.val

theorem overlap_cov (i j : Label n b) :
    (∑ G, if i ∈ (cand n b).live G ∧ j ∈ (cand n b).live G then (1:ℝ) else 0) *
      ((places i ∩ places j).card:ℝ) ≤
      (cand n b).cov i j * (2*(b:ℝ)^2) := by
  let P := cand n b
  let C := (Fintype.card (Graph n):ℝ) * P.p i * P.p j
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (P.range i).1) (P.range j).1
  have he : (∑ G, if i ∈ P.live G ∧ j ∈ P.live G then (1:ℝ) else 0) = P.cov i j+C := by
    rw [P.cov_eq];unfold C;ring
  have hh : P.cov i j = C * (2^((places i ∩ places j).card)-1) := by
    unfold C P cand places
    rw [labels_cov,← inside_inter,inside_size]
  rw [he]
  have hu := P.cov_nonneg i j
  by_cases hz : (places i ∩ places j).card = 0
  · rw [hz,Nat.cast_zero,mul_zero]
    exact mul_nonneg hu (by positivity)
  have ha : C ≤ P.cov i j := by
    rw [hh]
    apply le_mul_of_one_le_right hc
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.one_le_iff_ne_zero.mpr hz)
    linarith
  have hb : ((places i ∩ places j).card:ℝ) ≤ (b:ℝ)^2 := by
    have ht : (places i ∩ places j).card ≤ (places i).card := card_le_card inter_subset_left
    rw [places,inside_size,(mem_powersetCard.mp i.property).2] at ht
    exact_mod_cast ht.trans (Nat.choose_le_pow _ _)
  apply (mul_le_mul (by linarith : P.cov i j + C ≤ 2*P.cov i j) hb
    (by positivity) (by positivity)).trans_eq
  unfold P;ring

theorem dupe_cost (n b : ℕ) :
    (∑ G : Graph n, duplicate places (seen G b)) ≤
      (cand n b).price univ (fun _ _ => 4*b^2) := by
  let P := cand n b
  have he (G : Graph n) : duplicate places (seen G b) =
      ∑ i, ∑ j, if i = j then 0 else
        (if i ∈ P.live G ∧ j ∈ P.live G then (1:ℝ) else 0) *
        ((places i ∩ places j).card:ℝ) := by
    have hs (f : Label n b → ℝ) :
        ∑ i ∈ seen G b, f i = ∑ i, if i ∈ P.live G then f i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter];rfl
    unfold duplicate
    rw [hs]
    apply sum_congr rfl
    intro i _
    rw [hs]
    by_cases h : i ∈ P.live G
    · rw [ite_eq_left h]
      apply sum_congr rfl;intro j _
      split_ifs <;> simp_all
    simp [h]
  simp_rw [he]
  rw [sum_comm]
  unfold Palm.price
  rw [le_div_iff₀ (by norm_num),sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases hi : i = j
  · simp [hi]
  simp only [ite_eq_right hi,← sum_mul]
  have hh := overlap_cov i j
  unfold P
  linarith
end Uniform

namespace Uniform
variable {n b : ℕ}

theorem contained (hk : 2 ≤ b) (A : Finset (Fin n)) (ha : A.card = 2) :
    (univ.filter (fun i : Label n b => A ⊆ i.val)).card = (n-2).choose (b-2) := by
  let T := powersetCard (b-2) Aᶜ
  have ht : T.card = (n-2).choose (b-2) := by simp [T,card_compl,ha]
  rw [← ht]
  apply card_bij (fun i _ => i.val \ A)
  · intro i hi
    have := (mem_powersetCard.mp i.property).2
    exact mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,by
      rw [card_sdiff_of_subset (mem_filter.mp hi).2,this,ha]⟩
  · intro i hi j hj he
    apply Subtype.ext
    have hh := congrArg (· ∪ A) he
    rw [sdiff_union_of_subset (mem_filter.mp hi).2,sdiff_union_of_subset (mem_filter.mp hj).2] at hh
    exact hh
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have hd : Disjoint t A := disjoint_left.mpr fun _ h => mem_compl.mp (hs h)
  have he : t ∪ A ∈ powersetCard b univ := by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_union_of_disjoint hd,hc,ha,Nat.sub_add_cancel hk]
  refine ⟨⟨t ∪ A,he⟩,mem_filter.mpr ⟨mem_univ _,subset_union_right⟩,?_⟩
  change (t ∪ A) \ A = t
  exact union_sdiff_cancel_right hd

theorem pair_count (hb : 2 ≤ b) (e : Fin n × Fin n) (he : e.1 < e.2) :
    (univ.filter (fun i : Label n b => e ∈ places i)).card = (n-2).choose (b-2) := by
  have hh (i : Label n b) : e ∈ places i ↔ ({e.1,e.2} : Finset (Fin n)) ⊆ i.val := by
    simp [places,inside,he,insert_subset_iff]
  simp_rw [hh]
  exact contained hb _ (by simp [he.ne])

end Uniform

namespace Uniform
variable {n b : ℕ}

def amount (V : Finset (Fin n)) (i : Label n b) := ((places i ∩ inside V).card:ℝ)
def intensity (n b : ℕ) := expected n b * (b.choose 2) / (n.choose 2)

theorem mean (hb : 2 ≤ b) (hn : b ≤ n) (V : Finset (Fin n)) :
    ∑ i, (cand n b).p i * amount V i = intensity n b * V.card.choose 2 := by
  let p := ((2:ℝ)^(b.choose 2))⁻¹
  have he (i : Label n b) :
      (cand n b).p i * amount V i = ∑ e ∈ inside V, if e ∈ places i then p else 0 := by
    rw [cand,labels_p,(mem_powersetCard.mp i.property).2,← sum_filter,
      filter_mem_eq_inter,sum_const,nsmul_eq_mul,inter_comm]
    unfold amount p;ring
  have hu (e) (he : e ∈ inside V) :
      (∑ i : Label n b, if e ∈ places i then p else 0) = (n-2).choose (b-2) * p := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,pair_count hb e (mem_filter.mp he).2]
  simp_rw [he]
  rw [sum_comm,sum_congr rfl hu,sum_const,nsmul_eq_mul,inside_size]
  have hx : (n.choose b:ℝ) * (b.choose 2) = (n.choose 2:ℝ) * ((n-2).choose (b-2)) := by
    exact_mod_cast Nat.choose_mul (n := n) hb
  have hh : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (hb.trans hn)
  unfold p intensity expected
  rw [div_mul_eq_mul_div _ _ (b.choose 2:ℝ),hx]
  field_simp

theorem small (V : Finset (Fin n)) (i : Label n b) : |amount V i| ≤ (b:ℝ)^2 := by
  have he : (places i ∩ inside V).card ≤ (places i).card := card_le_card inter_subset_left
  rw [places,inside_size,(mem_powersetCard.mp i.property).2] at he
  unfold amount
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast he.trans (Nat.choose_le_pow _ _)

end Uniform

namespace Uniform
variable {n b : ℕ}

def holes (b : ℕ) (G : Graph n) := (seen G b).biUnion places

def discrepant (n b : ℕ) (W : ℝ) :=
  univ.filter (fun G : Graph n => ∃ V : Finset (Fin n),
    W ≤ |((holes b G ∩ inside V).card:ℝ) - intensity n b * V.card.choose 2|)

theorem discrepancy (hb : 2 ≤ b) (hn : b ≤ n) (G : Graph n) (V : Finset (Fin n)) :
    |((holes b G ∩ inside V).card:ℝ) - intensity n b * V.card.choose 2| ≤
      duplicate places (seen G b) + worst (cand n b) amount (seen G b) := by
  let f (i : Label n b) := places i ∩ inside V
  have he : holes b G ∩ inside V = (seen G b).biUnion f := by
    ext e;simp [holes,f];grind
  have hu : duplicate f (seen G b) ≤ duplicate places (seen G b) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    apply Nat.cast_le.mpr
    apply card_le_card
    exact inter_subset_inter inter_subset_left inter_subset_left
  rw [he,← mean hb hn V]
  apply (abs_sub_le _ (∑ i ∈ seen G b, amount V i) _).trans
  exact add_le_add ((loss_abs f (seen G b)).trans hu) (point _ _ _ V)

theorem tail (hb : 2 ≤ b) (hn : b ≤ n) (W : ℝ) :
    (discrepant n b W).card * W ≤
      (∑ G : Graph n, duplicate places (seen G b)) +
        (cand n b).actual univ (worst (cand n b) amount) := by
  simp only [Palm.actual,univ_inter]
  rw [← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (discrepant n b W)) ?_)
  · apply sum_le_sum
    intro G hG
    obtain ⟨V,hV⟩ := (mem_filter.mp hG).2
    exact hV.trans (discrepancy hb hn G V)
  intro G _ _
  have := discrepancy hb hn G ∅
  exact (abs_nonneg _).trans this
end Uniform

namespace Uniform
variable {n b : ℕ}

theorem iid_graph {t : ℝ} (ht : 0 < t) (hm : t*b^2 ≤ 1/2) :
    (cand n b).iid univ (worst (cand n b) amount) ≤
      (((n:ℝ)+1)*log 2 + 2*expected n b*(t*b^2)^2) / t := by
  have he : (∑ i, (cand n b).p i) = expected n b := by
    have hh (i : Label n b) : (cand n b).p i = ((2:ℝ)^(b.choose 2))⁻¹ := by
      rw [cand,labels_p,(mem_powersetCard.mp i.property).2]
    simp only [hh,sum_const,nsmul_eq_mul,card_univ,size,expected,div_eq_mul_inv]
  have hx := iid_worst (cand n b) small ht hm
  rw [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← pow_succ,
    log_pow,Nat.cast_succ,he] at hx
  rw [le_div_iff₀ ht,mul_comm]
  exact hx

def cost (n b : ℕ) (t : ℝ) :=
  (((n:ℝ)+1)*log 2 + 2*expected n b*(t*b^2)^2) / t + 3*total n b*b^2

theorem finite (hb : 2 ≤ b) (hn : b ≤ n) {t W : ℝ} (ht : 0 < t) (hm : t*b^2 ≤ 1/2)
    (hw : 0 < W)
    (hd : ∀ D : ℝ, 0 ≤ D → (cand n b).price univ (fun _ _ => D) ≤
      Fintype.card (Graph n) * total n b * D / 2) :
    fraction (discrepant n b W) ≤ cost n b t / W := by
  have hh := (bound (cand n b) small).compare (fun _ _ => rfl)
  have he := hh.trans (add_le_add (mul_le_mul_of_nonneg_left (iid_graph ht hm)
    (by positivity)) (hd _ (by positivity)))
  have hu := (tail hb hn W).trans (add_le_add ((dupe_cost n b).trans (hd _ (by positivity))) he)
  rw [fraction,div_le_div_iff₀ (by positivity) hw]
  unfold cost
  exact hu.trans_eq (by ring)
end Uniform

namespace Uniform
variable {u b : ℕ → ℕ} {a q : ℝ} {w : ℕ → ℝ} (h : Peak u b a)

include h
theorem concentration (ha : 1 < a) (ha' : a ≤ 3/2)
    (hw : OrderAt u w q) (hq : (1+a)/2 < q) :
    Tendsto (fun i => fraction (discrepant (u i) (b i) (w i))) atTop (𝓝 0) := by
  let t (i : ℕ) := (u i:ℝ)^((1-a)/2)
  have hn := OrderAt.base h.large
  have ht : OrderAt u t ((1-a)/2) := by simpa only [mul_one] using hn.power ((1-a)/2)
  have hh := ht.mul (h.small.nat 2)
  have h1 := (hn.add (OrderAt.fixed h.large zero_lt_one) h.large).mul (OrderAt.fixed h.large base_pos)
  have h2 := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.amount).mul (hh.nat 2)
  have h3 := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)).mul (total_rate h ha.le)).mul (h.small.nat 2)
  have hz := ((((h1.add h2 h.large).div ht).add h3 h.large).div hw).zero h.large (by
    simp only [max_lt_iff,sub_lt_iff_lt_add]
    push_cast
    constructor
    · constructor <;> norm_num <;> linarith
    linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => by unfold fraction;positivity
  filter_upwards [h.big.eventually (eventually_ge_atTop 2),h.lt,ht.pos,hw.pos,eventual_charge h,
    hh.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2)) h.large (by push_cast;linarith)]
    with i hb hn' ht' hw' hd hm
  exact finite (by exact_mod_cast hb) hn'.le ht' hm.le hw' hd

theorem transition (hp : a = 4/3) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => fraction (discrepant (u i) (b i) ((u i:ℝ)^(7/6+ε)))) atTop (𝓝 0) := by
  apply concentration h (by linarith) (by linarith) ((OrderAt.base h.large).power (7/6+ε))
  linarith
end Uniform

#print axioms Response.Zigzag.Replica.Uniform.transition

namespace Uniform
variable {n b : ℕ}

def atypical (n b : ℕ) (W : ℝ) :=
  univ.filter (fun G : Graph n => ∃ V : Finset (Fin n), n ≤ 2*V.card ∧
    ∃ f : ℕ, f ≤ n*b ∧ W ≤ |(f:ℝ) * (holes b G ∩ inside V).card / V.card.choose 2 -
      intensity n b * f|)

theorem normalized_loss (hn : 4 ≤ n) (hb : 0 < b) (W : ℝ) :
    atypical n b (16*b*W/n) ⊆ discrepant n b W := by
  intro G hG
  obtain ⟨V,hV,f,hf,he⟩ := (mem_filter.mp hG).2
  have hh : (n:ℝ)^2 ≤ 16*(V.card.choose 2) := by
    rw [Nat.cast_choose_two]
    have h1 : (n:ℝ) ≤ 2*V.card := by exact_mod_cast hV
    have h2 : (2:ℝ) ≤ V.card := by exact_mod_cast (show 2 ≤ V.card by omega)
    nlinarith [sq_nonneg ((V.card:ℝ)-2),Nat.cast_nonneg (α := ℝ) n]
  have hx : 0 < (V.card.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ V.card)
  have hn' : 0 < (n:ℝ) := by positivity
  have hc : (f:ℝ) / V.card.choose 2 ≤ 16*b/n := by
    rw [div_le_div_iff₀ hx hn']
    have hv : (f:ℝ) ≤ n*(b:ℝ) := by exact_mod_cast hf
    nlinarith [mul_le_mul_of_nonneg_right hv hn'.le,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) b)]
  refine mem_filter.mpr ⟨mem_univ _,V,?_⟩
  by_contra! h
  have hu := mul_le_mul_of_nonneg_right hc (abs_nonneg
    (((holes b G ∩ inside V).card:ℝ) - intensity n b * V.card.choose 2))
  have hz : (f:ℝ)*(holes b G ∩ inside V).card/V.card.choose 2 - intensity n b*f =
      f/(V.card.choose 2:ℝ) * ((holes b G ∩ inside V).card - intensity n b * V.card.choose 2) := by
    field_simp
  rw [hz,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (f:ℝ)/V.card.choose 2)] at he
  rw [div_eq_mul_inv,mul_right_comm _ W,← div_eq_mul_inv] at he
  exact (not_lt.mpr (he.trans hu)) (mul_lt_mul_of_pos_left h (by positivity))

end Uniform

namespace Uniform
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

include h
theorem residual (hp : a = 4/3) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => fraction (atypical (u i) (b i) ((u i:ℝ)^(1/6+ε)))) atTop (𝓝 0) := by
  let w i := (u i:ℝ)^(7/6+ε/2)
  have hn := OrderAt.base h.large
  have hh := ((((OrderAt.fixed h.large (by norm_num : (0:ℝ)<16)).mul h.small).mul
    (hn.power (7/6+ε/2))).div hn).smaller (hn.power (1/6+ε)) h.large (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (transition h hp (by linarith : 0 < ε/2))
  · exact Eventually.of_forall fun _ => by unfold fraction;positivity
  filter_upwards [h.large.eventually (eventually_ge_atTop 4),h.small.pos,hh] with i hi hb ht
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply Subset.trans _ (normalized_loss hi (by exact_mod_cast hb : 0 < b i) (w i))
  intro G hG
  obtain ⟨V,hV,f,hf,he⟩ := (mem_filter.mp hG).2
  exact mem_filter.mpr ⟨mem_univ _,V,hV,f,hf,ht.le.trans he⟩

end Uniform
#print axioms Response.Zigzag.Replica.Uniform.residual
end Response.Zigzag.Replica
end
