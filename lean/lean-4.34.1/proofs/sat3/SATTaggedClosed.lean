module

public import SATTaggedCell
public import SATTaggedPriorBook
public import SATTaggedScalarA
public import SATTaggedScalarB
public import SATTaggedScalarC
public import SATTaggedScalarD
public import SATTaggedScalarE
public import SATTaggedScalarF
public import SATTaggedScalarG
public import SATTaggedScalarH
public import SATTaggedScalarI
public import SATTaggedScalarJ
public import SATTaggedScalarK
public import SATTaggedScalarL
public import SATTaggedScalarM
public import SATTaggedScalarN
public import SATTaggedScalarO
public import SATTaggedScalarP
public import SATTaggedScalarQ
public import SATTaggedScalarR
public import SATTaggedScalarS
@[expose] public section

namespace Response.SATSign.Tagged.Packing.Book
open Response.SAT Set
open Response.SATModel.Boundary (rate)
local notation "refPrior" => Response.SATModel.Boundary.prior
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {Γ : ChannelLaw} (hc : Calibrated refPrior Γ) (hf : Γ = transform rate Γ)
  (hm : 0.393 ≤ mixed Γ 2 0)
include hc hf hm

theorem result0 : Cell Γ 188584062500 190500000000 71437500000 74414062500 :=
  Aux.cell fx0 bx0 rx0 Profile1.accepted prior1 tick0 hc hf hm

theorem result1 : Cell Γ 189542031250 190500000000 65484375000 68460937500 :=
  Aux.cell fx1 bx1 rx1 Profile1.accepted prior1 tick1 hc hf hm

theorem result2 : Cell Γ 188584062500 190500000000 74414062500 77390625000 :=
  Aux.cell fx2 bx2 rx2 Profile1.accepted prior1 tick2 hc hf hm

theorem result3 : Cell Γ 189542031250 190500000000 63996093750 65484375000 :=
  Aux.cell fx3 bx3 rx3 Profile1.accepted prior1 tick3 hc hf hm

theorem result4 : Cell Γ 188584062500 190500000000 77390625000 80367187500 :=
  Aux.cell fx4 bx4 rx4 Profile4.accepted prior4 tick4 hc hf hm

theorem result5 : Cell Γ 188584062500 190500000000 80367187500 83343750000 :=
  Aux.cell fx5 bx5 rx5 Profile4.accepted prior4 tick5 hc hf hm

theorem result6 : Cell Γ 188584062500 190500000000 95250000000 101203125000 :=
  Aux.cell fx6 bx6 rx6 Profile5.accepted prior5 tick6 hc hf hm

theorem result7 : Cell Γ 189542031250 190500000000 68460937500 71437500000 :=
  Aux.cell fx7 bx7 rx7 Profile1.accepted prior1 tick7 hc hf hm

theorem result8 : Cell Γ 186668125000 190500000000 148828125000 154781250000 :=
  Aux.cell fx8 bx8 rx8 Profile6.accepted prior6 tick8 hc hf hm

theorem result9 : Cell Γ 189542031250 190500000000 62507812500 63996093750 :=
  Aux.cell fx9 bx9 rx9 Profile0.accepted prior0 tick9 hc hf hm

theorem result10 : Cell Γ 188584062500 190500000000 157390625000 160000000000 :=
  Aux.cell fx10 bx10 rx10 Profile6.accepted prior6 tick10 hc hf hm

theorem result11 : Cell Γ 188584062500 190500000000 92273437500 95250000000 :=
  Aux.cell fx11 bx11 rx11 Profile5.accepted prior5 tick11 hc hf hm

theorem result12 : Cell Γ 188584062500 190500000000 119062500000 122039062500 :=
  Aux.cell fx12 bx12 rx12 Profile5.accepted prior5 tick12 hc hf hm

theorem result13 : Cell Γ 189542031250 190500000000 86320312500 89296875000 :=
  Aux.cell fx13 bx13 rx13 Profile4.accepted prior4 tick13 hc hf hm

theorem result14 : Cell Γ 189542031250 190500000000 83343750000 86320312500 :=
  Aux.cell fx14 bx14 rx14 Profile4.accepted prior4 tick14 hc hf hm

theorem result15 : Cell Γ 188584062500 190500000000 154781250000 157390625000 :=
  Aux.cell fx15 bx15 rx15 Profile6.accepted prior6 tick15 hc hf hm

theorem result16 : Cell Γ 186668125000 190500000000 142875000000 148828125000 :=
  Aux.cell fx16 bx16 rx16 Profile6.accepted prior6 tick16 hc hf hm

theorem result17 : Cell Γ 189542031250 190500000000 90785156250 92273437500 :=
  Aux.cell fx17 bx17 rx17 Profile4.accepted prior4 tick17 hc hf hm

theorem result18 : Cell Γ 188584062500 190500000000 110132812500 113109375000 :=
  Aux.cell fx18 bx18 rx18 Profile5.accepted prior5 tick18 hc hf hm

theorem result19 : Cell Γ 189542031250 190500000000 89296875000 90785156250 :=
  Aux.cell fx19 bx19 rx19 Profile4.accepted prior4 tick19 hc hf hm

theorem result20 : Cell Γ 186668125000 190500000000 125015625000 130968750000 :=
  Aux.cell fx20 bx20 rx20 Profile6.accepted prior6 tick20 hc hf hm

theorem result21 : Cell Γ 188584062500 190500000000 107156250000 110132812500 :=
  Aux.cell fx21 bx21 rx21 Profile5.accepted prior5 tick21 hc hf hm

theorem result22 : Cell Γ 189542031250 190500000000 116085937500 119062500000 :=
  Aux.cell fx22 bx22 rx22 Profile5.accepted prior5 tick22 hc hf hm

theorem result23 : Cell Γ 188584062500 190500000000 104179687500 107156250000 :=
  Aux.cell fx23 bx23 rx23 Profile5.accepted prior5 tick23 hc hf hm

theorem result24 : Cell Γ 189542031250 190500000000 113109375000 116085937500 :=
  Aux.cell fx24 bx24 rx24 Profile5.accepted prior5 tick24 hc hf hm

theorem result25 : Cell Γ 186668125000 190500000000 136921875000 142875000000 :=
  Aux.cell fx25 bx25 rx25 Profile6.accepted prior6 tick25 hc hf hm

theorem result26 : Cell Γ 188584062500 190500000000 101203125000 104179687500 :=
  Aux.cell fx26 bx26 rx26 Profile5.accepted prior5 tick26 hc hf hm

theorem result27 : Cell Γ 188584062500 190500000000 122039062500 125015625000 :=
  Aux.cell fx27 bx27 rx27 Profile6.accepted prior6 tick27 hc hf hm

theorem result28 : Cell Γ 186668125000 188584062500 59531250000 65484375000 :=
  Aux.cell fx28 bx28 rx28 Profile1.accepted prior1 tick28 hc hf hm

theorem result29 : Cell Γ 186668125000 190500000000 130968750000 136921875000 :=
  Aux.cell fx29 bx29 rx29 Profile6.accepted prior6 tick29 hc hf hm

theorem result30 : Cell Γ 188584062500 189542031250 62507812500 65484375000 :=
  Aux.cell fx30 bx30 rx30 Profile1.accepted prior1 tick30 hc hf hm

theorem result31 : Cell Γ 175172500000 182836250000 47625000000 71437500000 :=
  Aux.cell fx31 bx31 rx31 Profile1.accepted prior1 tick31 hc hf hm

theorem result32 : Cell Γ 182836250000 186668125000 59531250000 71437500000 :=
  Aux.cell fx32 bx32 rx32 Profile1.accepted prior1 tick32 hc hf hm

theorem result33 : Cell Γ 188584062500 189542031250 65484375000 68460937500 :=
  Aux.cell fx33 bx33 rx33 Profile1.accepted prior1 tick33 hc hf hm

theorem result34 : Cell Γ 159845000000 175172500000 95250000000 142875000000 :=
  Aux.cell fx34 bx34 rx34 Profile1.accepted prior1 tick34 hc hf hm

theorem result35 : Cell Γ 188584062500 190500000000 59531250000 62507812500 :=
  Aux.cell fx35 bx35 rx35 Profile0.accepted prior0 tick35 hc hf hm

theorem result36 : Cell Γ 186668125000 188584062500 65484375000 71437500000 :=
  Aux.cell fx36 bx36 rx36 Profile1.accepted prior1 tick36 hc hf hm

theorem result37 : Cell Γ 188584062500 189542031250 68460937500 71437500000 :=
  Aux.cell fx37 bx37 rx37 Profile1.accepted prior1 tick37 hc hf hm

theorem result38 : Cell Γ 188584062500 189542031250 89296875000 92273437500 :=
  Aux.cell fx38 bx38 rx38 Profile4.accepted prior4 tick38 hc hf hm

theorem result39 : Cell Γ 188584062500 189542031250 86320312500 89296875000 :=
  Aux.cell fx39 bx39 rx39 Profile4.accepted prior4 tick39 hc hf hm

theorem result40 : Cell Γ 188584062500 189542031250 83343750000 86320312500 :=
  Aux.cell fx40 bx40 rx40 Profile4.accepted prior4 tick40 hc hf hm

theorem result41 : Cell Γ 186668125000 188584062500 71437500000 77390625000 :=
  Aux.cell fx41 bx41 rx41 Profile1.accepted prior1 tick41 hc hf hm

theorem result42 : Cell Γ 182836250000 190500000000 47625000000 59531250000 :=
  Aux.cell fx42 bx42 rx42 Profile0.accepted prior0 tick42 hc hf hm

theorem result43 : Cell Γ 188584062500 189542031250 116085937500 119062500000 :=
  Aux.cell fx43 bx43 rx43 Profile5.accepted prior5 tick43 hc hf hm

theorem result44 : Cell Γ 186668125000 188584062500 77390625000 83343750000 :=
  Aux.cell fx44 bx44 rx44 Profile4.accepted prior4 tick44 hc hf hm

theorem result45 : Cell Γ 188584062500 189542031250 113109375000 116085937500 :=
  Aux.cell fx45 bx45 rx45 Profile5.accepted prior5 tick45 hc hf hm

theorem result46 : Cell Γ 182836250000 186668125000 71437500000 83343750000 :=
  Aux.cell fx46 bx46 rx46 Profile1.accepted prior1 tick46 hc hf hm

theorem result47 : Cell Γ 186668125000 188584062500 83343750000 89296875000 :=
  Aux.cell fx47 bx47 rx47 Profile4.accepted prior4 tick47 hc hf hm

theorem result48 : Cell Γ 186668125000 188584062500 89296875000 95250000000 :=
  Aux.cell fx48 bx48 rx48 Profile4.accepted prior4 tick48 hc hf hm

theorem result49 : Cell Γ 175172500000 182836250000 71437500000 95250000000 :=
  Aux.cell fx49 bx49 rx49 Profile1.accepted prior1 tick49 hc hf hm

theorem result50 : Cell Γ 182836250000 186668125000 83343750000 95250000000 :=
  Aux.cell fx50 bx50 rx50 Profile4.accepted prior4 tick50 hc hf hm

theorem result51 : Cell Γ 182836250000 186668125000 95250000000 107156250000 :=
  Aux.cell fx51 bx51 rx51 Profile5.accepted prior5 tick51 hc hf hm

theorem result52 : Cell Γ 159845000000 175172500000 47625000000 95250000000 :=
  Aux.cell fx52 bx52 rx52 Profile1.accepted prior1 tick52 hc hf hm

theorem result53 : Cell Γ 186668125000 188584062500 95250000000 101203125000 :=
  Aux.cell fx53 bx53 rx53 Profile5.accepted prior5 tick53 hc hf hm

theorem result54 : Cell Γ 186668125000 188584062500 113109375000 119062500000 :=
  Aux.cell fx54 bx54 rx54 Profile5.accepted prior5 tick54 hc hf hm

theorem result55 : Cell Γ 186668125000 188584062500 107156250000 113109375000 :=
  Aux.cell fx55 bx55 rx55 Profile5.accepted prior5 tick55 hc hf hm

theorem result56 : Cell Γ 186668125000 188584062500 101203125000 107156250000 :=
  Aux.cell fx56 bx56 rx56 Profile5.accepted prior5 tick56 hc hf hm

theorem result57 : Cell Γ 186668125000 188584062500 157390625000 160000000000 :=
  Aux.cell fx57 bx57 rx57 Profile6.accepted prior6 tick57 hc hf hm

theorem result58 : Cell Γ 175172500000 182836250000 95250000000 119062500000 :=
  Aux.cell fx58 bx58 rx58 Profile1.accepted prior1 tick58 hc hf hm

theorem result59 : Cell Γ 186668125000 188584062500 119062500000 125015625000 :=
  Aux.cell fx59 bx59 rx59 Profile6.accepted prior6 tick59 hc hf hm

theorem result60 : Cell Γ 186668125000 188584062500 154781250000 157390625000 :=
  Aux.cell fx60 bx60 rx60 Profile6.accepted prior6 tick60 hc hf hm

theorem result61 : Cell Γ 182836250000 186668125000 107156250000 119062500000 :=
  Aux.cell fx61 bx61 rx61 Profile5.accepted prior5 tick61 hc hf hm

theorem result62 : Cell Γ 175172500000 182836250000 119062500000 142875000000 :=
  Aux.cell fx62 bx62 rx62 Profile5.accepted prior5 tick62 hc hf hm

theorem result63 : Cell Γ 182836250000 186668125000 119062500000 130968750000 :=
  Aux.cell fx63 bx63 rx63 Profile6.accepted prior6 tick63 hc hf hm

theorem result64 : Cell Γ 182836250000 186668125000 142875000000 154781250000 :=
  Aux.cell fx64 bx64 rx64 Profile6.accepted prior6 tick64 hc hf hm

theorem result65 : Cell Γ 182836250000 186668125000 130968750000 142875000000 :=
  Aux.cell fx65 bx65 rx65 Profile6.accepted prior6 tick65 hc hf hm

theorem result66 : Cell Γ 182836250000 186668125000 154781250000 160000000000 :=
  Aux.cell fx66 bx66 rx66 Profile6.accepted prior6 tick66 hc hf hm

theorem result67 : Cell Γ 159845000000 190500000000 0 47625000000 :=
  Aux.cell fx67 bx67 rx67 Profile0.accepted prior0 tick67 hc hf hm

theorem result68 : Cell Γ 175172500000 182836250000 142875000000 160000000000 :=
  Aux.cell fx68 bx68 rx68 Profile6.accepted prior6 tick68 hc hf hm

theorem result69 : Cell Γ 129190000000 159845000000 95250000000 159845000000 :=
  Aux.cell fx69 bx69 rx69 Profile1.accepted prior1 tick69 hc hf hm

theorem result70 : Cell Γ 159845000000 175172500000 142875000000 160000000000 :=
  Aux.cell fx70 bx70 rx70 Profile6.accepted prior6 tick70 hc hf hm

theorem result71 : Cell Γ 129190000000 159845000000 47625000000 95250000000 :=
  Aux.cell fx71 bx71 rx71 Profile1.accepted prior1 tick71 hc hf hm

theorem result72 : Cell Γ 129190000000 159845000000 0 47625000000 :=
  Aux.cell fx72 bx72 rx72 Profile0.accepted prior0 tick72 hc hf hm

theorem closed (hM : mixed Γ 2 0 ≤ 0.405) : Frame.kappa rate Γ < 0.74 :=
  high_complete hc hm hM (cover_cells
    (result0 hc hf hm)
    (result1 hc hf hm)
    (result2 hc hf hm)
    (result3 hc hf hm)
    (result4 hc hf hm)
    (result5 hc hf hm)
    (result6 hc hf hm)
    (result7 hc hf hm)
    (result8 hc hf hm)
    (result9 hc hf hm)
    (result10 hc hf hm)
    (result11 hc hf hm)
    (result12 hc hf hm)
    (result13 hc hf hm)
    (result14 hc hf hm)
    (result15 hc hf hm)
    (result16 hc hf hm)
    (result17 hc hf hm)
    (result18 hc hf hm)
    (result19 hc hf hm)
    (result20 hc hf hm)
    (result21 hc hf hm)
    (result22 hc hf hm)
    (result23 hc hf hm)
    (result24 hc hf hm)
    (result25 hc hf hm)
    (result26 hc hf hm)
    (result27 hc hf hm)
    (result28 hc hf hm)
    (result29 hc hf hm)
    (result30 hc hf hm)
    (result31 hc hf hm)
    (result32 hc hf hm)
    (result33 hc hf hm)
    (result34 hc hf hm)
    (result35 hc hf hm)
    (result36 hc hf hm)
    (result37 hc hf hm)
    (result38 hc hf hm)
    (result39 hc hf hm)
    (result40 hc hf hm)
    (result41 hc hf hm)
    (result42 hc hf hm)
    (result43 hc hf hm)
    (result44 hc hf hm)
    (result45 hc hf hm)
    (result46 hc hf hm)
    (result47 hc hf hm)
    (result48 hc hf hm)
    (result49 hc hf hm)
    (result50 hc hf hm)
    (result51 hc hf hm)
    (result52 hc hf hm)
    (result53 hc hf hm)
    (result54 hc hf hm)
    (result55 hc hf hm)
    (result56 hc hf hm)
    (result57 hc hf hm)
    (result58 hc hf hm)
    (result59 hc hf hm)
    (result60 hc hf hm)
    (result61 hc hf hm)
    (result62 hc hf hm)
    (result63 hc hf hm)
    (result64 hc hf hm)
    (result65 hc hf hm)
    (result66 hc hf hm)
    (result67 hc hf hm)
    (result68 hc hf hm)
    (result69 hc hf hm)
    (result70 hc hf hm)
    (result71 hc hf hm)
    (result72 hc hf hm))

#print axioms closed
end Response.SATSign.Tagged.Packing.Book