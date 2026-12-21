module

public import Response.SATModel.Ports
@[expose] public section

/-!
# Two exact finite laws and a binary moment sampler

The weights below are integers summing to 10^18. The corresponding
survival values are (31/32)^i; the complement is the hit probability.
-/
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def small : Table := [(0,3153463552393032),
  (1,5177489319306036),
  (2,6458379774853962),
  (4,11928090505686574),
  (5,3831471922413512),
  (6,13443050645388700),
  (9,34030326347968648),
  (13,44967915753410928),
  (17,42408665665747640),
  (20,41418381263215320),
  (24,58448938884694120),
  (28,52083827810127912),
  (32,57842278826025640),
  (36,51443470536877608),
  (40,55790432916403760),
  (44,46214925031392312),
  (48,51782379609873776),
  (52,40075480020697728),
  (56,46704284793890448),
  (61,51729456729826656),
  (67,48686624084326136),
  (72,28695295278312164),
  (76,21398930057628952),
  (79,26069634067122580),
  (85,31406142886687388),
  (91,24952142661203724),
  (98,25052192316574772),
  (102,2872590860164890),
  (107,19661635596122080),
  (112,3750482513618294),
  (117,13636365433609668),
  (122,2532186841145540),
  (127,9268304383648948),
  (132,1873571350505656),
  (137,6226661946998949),
  (145,4303759491181622),
  (153,3388440361152287),
  (162,2507624491790492),
  (171,1523436961839595),
  (176,213840332966467),
  (180,898224885945545),
  (188,702802710389065),
  (193,61684889184979),
  (197,440622537686196),
  (205,315025222502699),
  (214,241636686907649),
  (224,151031630815325),
  (232,50262476376382),
  (236,36953467998126),
  (240,36500285025871),
  (248,42471829702225),
  (256,18217375409498),
  (260,8727055105556),
  (265,13138428555008),
  (273,10920253850334),
  (281,6360952749567),
  (289,4848816842306),
  (298,3001384562544),
  (306,1695600751875),
  (314,1213119451783),
  (322,720578033373),
  (330,509578790824),
  (338,294717236845),
  (346,216659749522),
  (354,114930853424),
  (362,95161622571),
  (370,40392966637),
  (378,44648670474),
  (386,10830941714),
  (394,22622014791),
  (409,10959869003),
  (417,314598096),
  (425,4213672718),
  (440,1743217332),
  (448,41908419),
  (456,709720490),
  (471,267306836),
  (487,126761448),
  (502,32209337),
  (518,26176683),
  (533,418017),
  (548,5825546),
  (579,625163),
  (609,203688)]

def pilot : Table := [(1,276701158290923776),
  (3,42327967918663744),
  (4,200511544925982432),
  (8,67391590333412080),
  (9,99289677137781424),
  (15,95221222873858944),
  (16,6173292043469648),
  (22,1120893402235262),
  (23,57032604622147016),
  (32,22404667646053360),
  (33,8366670078993428),
  (42,3104055838804240),
  (43,11579692712660322),
  (54,4029706683279407),
  (55,2399398610770754),
  (66,107200402299142),
  (67,2423628521487328),
  (80,464464164981310),
  (81,443491722791990),
  (95,268165363308785),
  (96,18520140247893),
  (110,24668387555809),
  (111,55402738772242),
  (126,8707500164933),
  (129,10861800576180),
  (145,610426372004),
  (147,3088296265507),
  (167,425516080062),
  (169,143364189283),
  (188,44247653768),
  (197,23290517481),
  (222,2839094687),
  (243,291829370),
  (377,2177753),
  (0,98516407864598636)]


theorem small_mass : purse small = 10^18 := by decide +kernel
theorem pilot_mass : purse pilot = 10^18 := by decide +kernel
theorem small_pos : 0 < purse small := by rw [small_mass]; positivity
theorem pilot_pos : 0 < purse pilot := by rw [pilot_mass]; positivity

noncomputable def surrogate := law small small_pos
noncomputable def trial := law pilot pilot_pos

theorem surrogate_alive : Alive surrogate := law_alive _ _
theorem trial_alive : Alive trial := law_alive _ _

abbrev Q : ℕ := 2^80
abbrev radix : ℕ := 2^610
abbrev sampleMass : ℕ := 10^36

theorem pair_small : (pair small).mass = sampleMass := by
  rw [pair_mass,small_mass];norm_num [sampleMass]

def seriesRead (a b : ℕ) : ℕ :=
  Batch.sumNat Prod.snd (fun x => Batch.sumNat Prod.snd (fun y =>
    deck Q radix (readNat Q a b (x,y)) 6) small) small

def charge (k : ℕ) := Q ^ digits 6 k * sampleMass
def amount (a b k : ℕ) := digit radix (seriesRead a b) k

theorem charge_pos (k : ℕ) : 0 < charge k := by unfold charge Q sampleMass;positivity

variable {a b : ℕ} {g : Input → Input}

theorem Ports.sampled (hg : Ports a b g) (ha : a ∈ Set.Icc 1 100) (k : ℕ) (hk : k < 64) :
    |read (independent surrogate surrogate) g k -
      (amount a b k:ℝ) / charge k| ≤ 0.000000000000000000001 := by
  have hp : 0 < Q := by decide
  have hz : (pair small).mass * Q^6 < radix := by rw [pair_small]; decide +kernel
  have hs := (pair small).estimate hp hz (hg.avoid ha hp) (show k < 2^6 from hk)
  change (amount a b k:ℝ)/(Q:ℝ)^digits 6 k ≤ _ ∧ _ ≤ (amount a b k:ℝ)/(Q:ℝ)^digits 6 k + _ at hs
  rw [pair_small] at hs
  have hpos : (0:ℝ) < sampleMass := by unfold sampleMass;positivity
  rw [surrogate,hg.price small small_pos,pair_small,charge,Nat.cast_mul,Nat.cast_pow Q,
    ←div_div,←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs.1) hpos.le)]
  apply (div_le_iff₀ hpos).mpr
  have hk' : (k:ℝ) < 64 := by exact_mod_cast hk
  have hh : 2*(k:ℝ)/Q ≤ 0.000000000000000000001 := by unfold Q;linarith
  linarith only [hs.2,mul_le_mul_of_nonneg_left hh hpos.le]

#print axioms Ports.sampled
end Response.SATModel.Field.Mesh
