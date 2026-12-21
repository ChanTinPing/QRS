module

public import Mathlib.Tactic.NormNum
@[expose] public section

/-! Outward-moving Gram grid bounds, in units of 10⁻¹⁰.
The numerical inequalities below are interpreted only at their declared indices:
single, boundary up to 274; summed, double up to 73.
-/

namespace Response.SAT.Frame.Diag

def single (k : ℕ) : ℕ :=
  if k < 137 then
    if k < 68 then
      if k < 34 then
        if k < 17 then
          if k < 8 then
            if k < 4 then
              if k < 2 then if k < 1 then 20724306937 else 20701917119 else if k < 3 then 20668804134 else 20625004084
              else if k < 6 then if k < 5 then 20570573585 else 20505590167 else if k < 7 then 20430152446 else 20344380260
            else if k < 12 then
              if k < 10 then if k < 9 then 20248414649 else 20142417724 else if k < 11 then 20026572398 else 19901081982
              else if k < 14 then
                if k < 13 then 19766169663 else 19622077793
                else if k < 15 then 19469067118 else if k < 16 then 19307415888 else 19137418835
          else if k < 25 then
            if k < 21 then
              if k < 19 then if k < 18 then 18959385995 else 18773641582 else if k < 20 then 18580522692 else 18380377907
              else if k < 23 then if k < 22 then 18173565964 else 17960454347 else if k < 24 then 17741417737 else 17516836673
            else if k < 29 then
              if k < 27 then if k < 26 then 17287096004 else 17052583495 else if k < 28 then 16813688356 else 16570799887
              else if k < 31 then
                if k < 30 then 16324306115 else 16074592453
                else if k < 32 then 15822040508 else if k < 33 then 15567026867 else 15309921959
        else if k < 51 then
          if k < 42 then
            if k < 38 then
              if k < 36 then if k < 35 then 15051089031 else 14790883191 else if k < 37 then 14529650486 else 14267727092
              else if k < 40 then if k < 39 then 14005438564 else 13743099257 else if k < 41 then 13481011692 else 13219466067
            else if k < 46 then
              if k < 44 then if k < 43 then 12958739903 else 12699097657 else if k < 45 then 12440790525 else 12184056221
              else if k < 48 then
                if k < 47 then 11929118880 else 11676189030
                else if k < 49 then 11425463603 else if k < 50 then 11177126022 else 10931346340
          else if k < 59 then
            if k < 55 then
              if k < 53 then if k < 52 then 10688281427 else 10448075191 else if k < 54 then 10210858934 else 9976751547
              else if k < 57 then if k < 56 then 9745859969 else 9518279563 else if k < 58 then 9294094480 else 9073378140
            else if k < 63 then
              if k < 61 then if k < 60 then 8856193648 else 8642594302 else if k < 62 then 8432624068 else 8226318032
              else if k < 65 then
                if k < 64 then 8023702935 else 7824797671
                else if k < 66 then 7629613698 else if k < 67 then 7438155670 else 7250421765
      else if k < 102 then
        if k < 85 then
          if k < 76 then
            if k < 72 then
              if k < 70 then if k < 69 then 7066404268 else 6886089980 else if k < 71 then 6709460660 else 6536493486
              else if k < 74 then if k < 73 then 6367161466 else 6201433812 else if k < 75 then 6039276316 else 5880651766
            else if k < 80 then
              if k < 78 then if k < 77 then 5725520240 else 5573839410 else if k < 79 then 5425564905 else 5280650539
              else if k < 82 then
                if k < 81 then 5139048580 else 5000710033
                else if k < 83 then 4865584767 else if k < 84 then 4733621858 else 4604769650
          else if k < 93 then
            if k < 89 then
              if k < 87 then if k < 86 then 4478975947 else 4356188258 else if k < 88 then 4236353788 else 4119419690
              else if k < 91 then if k < 90 then 4005333089 else 3894041205 else if k < 92 then 3785491457 else 3679631522
            else if k < 97 then
              if k < 95 then if k < 94 then 3576409367 else 3475773350 else if k < 96 then 3377672262 else 3282055325
              else if k < 99 then
                if k < 98 then 3188872291 else 3098073391
                else if k < 100 then 3009609452 else if k < 101 then 2923431828 else 2839492482
        else if k < 119 then
          if k < 110 then
            if k < 106 then
              if k < 104 then if k < 103 then 2757743939 else 2678139362 else if k < 105 then 2600632502 else 2525177725
              else if k < 108 then if k < 107 then 2451730042 else 2380245067 else if k < 109 then 2310679043 else 2242988846
            else if k < 114 then
              if k < 112 then if k < 111 then 2177131968 else 2113066567 else if k < 113 then 2050751383 else 1990145814
              else if k < 116 then
                if k < 115 then 1931209866 else 1873904201
                else if k < 117 then 1818190079 else if k < 118 then 1764029412 else 1711384722
          else if k < 128 then
            if k < 123 then
              if k < 121 then if k < 120 then 1660219149 else 1610496494 else if k < 122 then 1562181133 else 1515238100
              else if k < 125 then
                if k < 124 then 1469633041 else 1425332209
                else if k < 126 then 1382302504 else if k < 127 then 1340511412 else 1299927043
            else if k < 132 then
              if k < 130 then if k < 129 then 1260518145 else 1222254031 else if k < 131 then 1185104672 else 1149040611
              else if k < 134 then
                if k < 133 then 1114033004 else 1080053600
                else if k < 135 then 1047074751 else if k < 136 then 1015069372 else 984011026
    else if k < 206 then
      if k < 171 then
        if k < 154 then
          if k < 145 then
            if k < 141 then
              if k < 139 then if k < 138 then 953873790 else 924632334 else if k < 140 then 896261935 else 868738387
              else if k < 143 then if k < 142 then 842038077 else 816137923 else if k < 144 then 791015399 else 766648506
            else if k < 149 then
              if k < 147 then if k < 146 then 743015792 else 720096315 else if k < 148 then 697869684 else 676315950
              else if k < 151 then
                if k < 150 then 655415735 else 635150107
                else if k < 152 then 615500652 else if k < 153 then 596449408 else 577978884
          else if k < 162 then
            if k < 158 then
              if k < 156 then if k < 155 then 560072059 else 542712362 else if k < 157 then 525883649 else 509570240
              else if k < 160 then if k < 159 then 493756841 else 478428590 else if k < 161 then 463571054 else 449170159
            else if k < 166 then
              if k < 164 then if k < 163 then 435212246 else 421684050 else if k < 165 then 408572642 else 395865489
              else if k < 168 then
                if k < 167 then 383550375 else 371615481
                else if k < 169 then 360049299 else if k < 170 then 348840626 else 337978648
        else if k < 188 then
          if k < 179 then
            if k < 175 then
              if k < 173 then if k < 172 then 327452796 else 317252841 else if k < 174 then 307368853 else 297791198
              else if k < 177 then if k < 176 then 288510487 else 279517676 else if k < 178 then 270803904 else 262360630
            else if k < 183 then
              if k < 181 then if k < 180 then 254179570 else 246252644 else if k < 182 then 238572047 else 231130194
              else if k < 185 then
                if k < 184 then 223919740 else 216933546
                else if k < 186 then 210164700 else if k < 187 then 203606469 else 197252393
          else if k < 197 then
            if k < 192 then
              if k < 190 then if k < 189 then 191096126 else 185131552 else if k < 191 then 179352759 else 173753967
              else if k < 194 then
                if k < 193 then 168329624 else 163074316
                else if k < 195 then 157982793 else if k < 196 then 153049986 else 148270962
            else if k < 201 then
              if k < 199 then if k < 198 then 143640952 else 139155332 else if k < 200 then 134809599 else 130599437
              else if k < 203 then
                if k < 202 then 126520592 else 122569006
                else if k < 204 then 118740708 else if k < 205 then 115031883 else 111438795
      else if k < 240 then
        if k < 223 then
          if k < 214 then
            if k < 210 then
              if k < 208 then if k < 207 then 107957841 else 104585530 else if k < 209 then 101318491 else 98153430
              else if k < 212 then if k < 211 then 95087171 else 92116655 else if k < 213 then 89238864 else 86450936
            else if k < 218 then
              if k < 216 then if k < 215 then 83750067 else 81133528 else if k < 217 then 78598698 else 76143040
              else if k < 220 then
                if k < 219 then 73764062 else 71459385
                else if k < 221 then 69226696 else if k < 222 then 67063729 else 64968335
          else if k < 231 then
            if k < 227 then
              if k < 225 then if k < 224 then 62938368 else 60971827 else if k < 226 then 59066726 else 57221129
              else if k < 229 then if k < 228 then 55433172 else 53701080 else if k < 230 then 52023108 else 50397549
            else if k < 235 then
              if k < 233 then if k < 232 then 48822759 else 47297194 else if k < 234 then 45819280 else 44387531
              else if k < 237 then
                if k < 236 then 43000535 else 41656853
                else if k < 238 then 40355156 else if k < 239 then 39094140 else 37872515
        else if k < 257 then
          if k < 248 then
            if k < 244 then
              if k < 242 then if k < 241 then 36689064 else 35542594 else if k < 243 then 34431937 else 33355984
              else if k < 246 then if k < 245 then 32313653 else 31303887 else if k < 247 then 30325683 else 29378042
            else if k < 252 then
              if k < 250 then if k < 249 then 28460004 else 27570650 else if k < 251 then 26709112 else 25874479
              else if k < 254 then
                if k < 253 then 25065916 else 24282627
                else if k < 255 then 23523812 else if k < 256 then 22788718 else 22076585
          else if k < 266 then
            if k < 261 then
              if k < 259 then if k < 258 then 21386697 else 20718385 else if k < 260 then 20070952 else 19443729
              else if k < 263 then
                if k < 262 then 18836133 else 18247511
                else if k < 264 then 17677274 else if k < 265 then 17124866 else 16589741
            else if k < 270 then
              if k < 268 then if k < 267 then 16071310 else 15569096 else if k < 269 then 15082540 else 14611239
              else if k < 272 then
                if k < 271 then 14154630 else 13712307
                else if k < 273 then 13283810 else if k < 274 then 12868697 else 12466564

def summed (k : ℕ) : ℕ :=
  if k < 37 then
    if k < 18 then
      if k < 9 then
        if k < 4 then
          if k < 2 then if k < 1 then 43844137182 else 43682317388 else if k < 3 then 43502936188 else 43306051687
          else if k < 6 then
            if k < 5 then 43091754458 else 42860169256
            else if k < 7 then 42611456168 else if k < 8 then 42345811518 else 42063468410
        else if k < 13 then
          if k < 11 then if k < 10 then 41764696954 else 41449804110 else if k < 12 then 41119133284 else 40773063577
          else if k < 15 then
            if k < 14 then 40412008714 else 40036415899
            else if k < 16 then 39646763961 else if k < 17 then 39243561946 else 38827346971
      else if k < 27 then
        if k < 22 then
          if k < 20 then if k < 19 then 38398682187 else 37958154483 else if k < 21 then 37506372122 else 37043962214
          else if k < 24 then
            if k < 23 then 36571568171 else 36089847382
            else if k < 25 then 35599468103 else if k < 26 then 35101107275 else 34595447751
        else if k < 32 then
          if k < 29 then
            if k < 28 then 34083175696 else 33564978133
            else if k < 30 then 33041540543 else if k < 31 then 32513544357 else 31981664831
          else if k < 34 then
            if k < 33 then 31446568794 else 30908912636
            else if k < 35 then 30369340398 else if k < 36 then 29828481971 else 29286951270
    else if k < 55 then
      if k < 46 then
        if k < 41 then
          if k < 39 then if k < 38 then 28745345151 else 28204241545 else if k < 40 then 27664198525 else 27125753175
          else if k < 43 then
            if k < 42 then 26589420617 else 26055693190
            else if k < 44 then 25592377675 else if k < 45 then 25192021755 else 24826509174
        else if k < 50 then
          if k < 48 then if k < 47 then 24490716956 else 24181245086 else if k < 49 then 23894787899 else 23630064953
          else if k < 52 then
            if k < 51 then 23384137828 else 23155314581
            else if k < 53 then 22942989236 else if k < 54 then 22745377143 else 22560642817
      else if k < 64 then
        if k < 59 then
          if k < 57 then if k < 56 then 22388295234 else 22228211315 else if k < 58 then 22077565169 else 21938400507
          else if k < 61 then
            if k < 60 then 21807121402 else 21685416223
            else if k < 62 then 21571344521 else if k < 63 then 21463909588 else 21365057983
        else if k < 69 then
          if k < 66 then
            if k < 65 then 21271781364 else 21183798468
            else if k < 67 then 21102965191 else if k < 68 then 21027046213 else 20955520902
          else if k < 71 then
            if k < 70 then 20888155247 else 20826077476
            else if k < 72 then 20768147346 else if k < 73 then 20713636428 else 20662354492

def double (k : ℕ) : ℕ :=
  if k < 37 then
    if k < 18 then
      if k < 9 then
        if k < 4 then
          if k < 2 then if k < 1 then 23119830245 else 22980400269 else if k < 3 then 22834132054 else 22681047603
          else if k < 6 then
            if k < 5 then 22521180873 else 22354579089
            else if k < 7 then 22181303722 else if k < 8 then 22001431258 else 21835569548
        else if k < 13 then
          if k < 11 then if k < 10 then 21685304415 else 21550587470 else if k < 12 then 21427257153 else 21316425929
          else if k < 15 then
            if k < 14 then 21213877527 else 21120489891
            else if k < 16 then 21035299614 else if k < 17 then 20956191176 else 20882669832
      else if k < 27 then
        if k < 22 then
          if k < 20 then if k < 19 then 20816139755 else 20754552145 else if k < 21 then 20697180722 else 20643707936
          else if k < 24 then
            if k < 23 then 20593844177 else 20547916984
            else if k < 25 then 20505885783 else if k < 26 then 20466635272 else 20429969055
        else if k < 32 then
          if k < 29 then
            if k < 28 then 20395706254 else 20363680064
            else if k < 30 then 20333736466 else if k < 31 then 20305733089 else 20279538183
          else if k < 34 then
            if k < 33 then 20255029719 else 20232759860
            else if k < 35 then 20211970123 else if k < 36 then 20192506464 else 20174281478
    else if k < 55 then
      if k < 46 then
        if k < 41 then
          if k < 39 then if k < 38 then 20157213874 else 20141227998 else if k < 40 then 20126253412 else 20112224491
          else if k < 43 then
            if k < 42 then 20099080078 else 20086763140
            else if k < 44 then 20075220477 else if k < 45 then 20064402451 else 20054262717
        else if k < 50 then
          if k < 48 then if k < 47 then 20044758000 else 20035847876 else if k < 49 then 20027494573 else 20019662790
          else if k < 52 then
            if k < 51 then 20012319523 else 20005433914
            else if k < 53 then 19998977094 else if k < 54 then 19992922062 else 19987243550
      else if k < 64 then
        if k < 59 then
          if k < 57 then if k < 56 then 19981917915 else 19976923025 else if k < 58 then 19972238157 else 19967843912
          else if k < 61 then
            if k < 60 then 19963722122 else 19959855772
            else if k < 62 then 19956228924 else if k < 63 then 19952826648 else 19949634957
        else if k < 69 then
          if k < 66 then
            if k < 65 then 19946640739 else 19943831714
            else if k < 67 then 19941196375 else if k < 68 then 19938723927 else 19936404261
          else if k < 71 then
            if k < 70 then 19934249290 else 19932271302
            else if k < 72 then 19930415433 else if k < 73 then 19928674121 else 19927040272

def boundary (k : ℕ) : ℕ :=
  if k < 137 then
    if k < 68 then
      if k < 34 then
        if k < 17 then
          if k < 8 then
            if k < 4 then
              if k < 2 then if k < 1 then 23119830245 else 22980400269 else if k < 3 then 22834132054 else 22681047603
              else if k < 6 then if k < 5 then 22521180873 else 22354579089 else if k < 7 then 22181303722 else 22001431258
            else if k < 12 then
              if k < 10 then if k < 9 then 21815053761 else 21622279230 else if k < 11 then 21423231712 else 21218051302
              else if k < 14 then
                if k < 13 then 21006893914 else 20789930921
                else if k < 15 then 20567348781 else if k < 16 then 20339348073 else 20106143111
          else if k < 25 then
            if k < 21 then
              if k < 19 then if k < 18 then 19867960976 else 19625040605 else if k < 20 then 19377631791 else 19125994215
              else if k < 23 then if k < 22 then 18870396250 else 18611113824 else if k < 24 then 18348429645 else 18082631430
            else if k < 29 then
              if k < 27 then if k < 26 then 17814011271 else 17542864256 else if k < 28 then 17269487340 else 16994178246
              else if k < 31 then
                if k < 30 then 16717234428 else 16438951904
                else if k < 32 then 16159624323 else if k < 33 then 15879541927 else 15598990677
        else if k < 51 then
          if k < 42 then
            if k < 38 then
              if k < 36 then if k < 35 then 15318251367 else 15037598780 else if k < 37 then 14757300784 else 14477618059
              else if k < 40 then if k < 39 then 14198802981 else 13921099268 else if k < 41 then 13644741483 else 13369954550
            else if k < 46 then
              if k < 44 then if k < 43 then 13096953287 else 12825942278 else if k < 45 then 12557115395 else 12290655809
              else if k < 48 then
                if k < 47 then 12026735685 else 11765516127
                else if k < 49 then 11507147272 else if k < 50 then 11251768226 else 10999507080
          else if k < 59 then
            if k < 55 then
              if k < 53 then if k < 52 then 10750481155 else 10504797122 else if k < 54 then 10262551115 else 10023829162
              else if k < 57 then if k < 56 then 9788707206 else 9557251667 else if k < 58 then 9329519560 else 9105558930
            else if k < 63 then
              if k < 61 then if k < 60 then 8885409384 else 8669102020 else if k < 62 then 8456660425 else 8248100546
              else if k < 65 then
                if k < 64 then 8043431409 else 7842655508
                else if k < 66 then 7645769146 else if k < 67 then 7452762752 else 7263621661
      else if k < 102 then
        if k < 85 then
          if k < 76 then
            if k < 72 then
              if k < 70 then if k < 69 then 7078325988 else 6896851459 else if k < 71 then 6719169695 else 6545248400
              else if k < 74 then if k < 73 then 6375051976 else 6208541592 else if k < 75 then 6045675819 else 5886410727
            else if k < 80 then
              if k < 78 then if k < 77 then 5730700208 else 5578496339 else if k < 79 then 5429749629 else 5284409143
              else if k < 82 then
                if k < 81 then 5142422939 else 5003737980
                else if k < 83 then 4868300706 else if k < 84 then 4736056830 else 4606951702
          else if k < 93 then
            if k < 89 then
              if k < 87 then if k < 86 then 4480930552 else 4357938335 else if k < 88 then 4237920093 else 4120820975
              else if k < 91 then if k < 90 then 4006586163 else 3895161331 else if k < 92 then 3786492327 else 3680525481
            else if k < 97 then
              if k < 95 then if k < 94 then 3577207493 else 3476485677 else if k < 96 then 3378307767 else 3282622074
              else if k < 99 then
                if k < 98 then 3189377537 else 3098523674
                else if k < 100 then 3010010548 else if k < 101 then 2923789040 else 2839810495
        else if k < 119 then
          if k < 110 then
            if k < 106 then
              if k < 104 then if k < 103 then 2758026957 else 2678391141 else if k < 105 then 2600856390 else 2525376846
              else if k < 108 then if k < 107 then 2451907003 else 2380402287 else if k < 109 then 2310818695 else 2243112870
            else if k < 114 then
              if k < 112 then if k < 111 then 2177242093 else 2113164305 else if k < 113 then 2050838102 else 1990222734
              else if k < 116 then
                if k < 115 then 1931278105 else 1873964738
                else if k < 117 then 1818243779 else if k < 118 then 1764076997 else 1711426890
          else if k < 128 then
            if k < 123 then
              if k < 121 then if k < 120 then 1660256523 else 1610529627 else if k < 122 then 1562210481 else 1515264118
              else if k < 125 then
                if k < 124 then 1469656100 else 1425352588
                else if k < 126 then 1382320564 else if k < 127 then 1340527408 else 1299941223
            else if k < 132 then
              if k < 130 then if k < 129 then 1260530688 else 1222265168 else if k < 131 then 1185114539 else 1149049361
              else if k < 134 then
                if k < 133 then 1114040739 else 1080060458
                else if k < 135 then 1047080854 else if k < 136 then 1015074775 else 984015818
    else if k < 206 then
      if k < 171 then
        if k < 154 then
          if k < 145 then
            if k < 141 then
              if k < 139 then if k < 138 then 953878060 else 924636096 else if k < 140 then 896265276 else 868741380
              else if k < 143 then if k < 142 then 842040703 else 816140300 else if k < 144 then 791017501 else 766650408
            else if k < 149 then
              if k < 147 then if k < 146 then 743017469 else 720097845 else if k < 148 then 697871026 else 676317172
              else if k < 151 then
                if k < 150 then 655416799 else 635151130
                else if k < 152 then 615501581 else if k < 153 then 596450245 else 577979652
          else if k < 162 then
            if k < 158 then
              if k < 156 then if k < 155 then 560072765 else 542713014 else if k < 157 then 525884265 else 509570796
              else if k < 160 then if k < 159 then 493757348 else 478429086 else if k < 161 then 463571496 else 449170608
            else if k < 166 then
              if k < 164 then if k < 163 then 435212697 else 421684464 else if k < 165 then 408573051 else 395865846
              else if k < 168 then
                if k < 167 then 383550735 else 371615849
                else if k < 169 then 360049619 else if k < 170 then 348840973 else 337978960
        else if k < 188 then
          if k < 179 then
            if k < 175 then
              if k < 173 then if k < 172 then 327453134 else 317253180 else if k < 174 then 307369191 else 297791530
              else if k < 177 then if k < 176 then 288510836 else 279517984 else if k < 178 then 270804212 else 262360953
            else if k < 183 then
              if k < 181 then if k < 180 then 254179853 else 246252963 else if k < 182 then 238572366 else 231130518
              else if k < 185 then
                if k < 184 then 223920049 else 216933863
                else if k < 186 then 210164985 else if k < 187 then 203606772 else 197252698
          else if k < 197 then
            if k < 192 then
              if k < 190 then if k < 189 then 191096415 else 185131852 else if k < 191 then 179353038 else 173754285
              else if k < 194 then
                if k < 193 then 168329889 else 163074613
                else if k < 195 then 157983082 else if k < 196 then 153050261 else 148271272
            else if k < 201 then
              if k < 199 then if k < 198 then 143641279 else 139155657 else if k < 200 then 134809903 else 130599733
              else if k < 203 then
                if k < 202 then 126520881 else 122569337
                else if k < 204 then 118741016 else if k < 205 then 115032188 else 111439126
      else if k < 240 then
        if k < 223 then
          if k < 214 then
            if k < 210 then
              if k < 208 then if k < 207 then 107958163 else 104585862 else if k < 209 then 101318812 else 98153724
              else if k < 212 then if k < 211 then 95087450 else 92116951 else if k < 213 then 89239166 else 86451228
            else if k < 218 then
              if k < 216 then if k < 215 then 83750385 else 81133822 else if k < 217 then 78599004 else 76143314
              else if k < 220 then
                if k < 219 then 73764368 else 71459700
                else if k < 221 then 69226970 else if k < 222 then 67064032 else 64968613
          else if k < 231 then
            if k < 227 then
              if k < 225 then if k < 224 then 62938675 else 60972140 else if k < 226 then 59067034 else 57221452
              else if k < 229 then if k < 228 then 55433461 else 53701407 else if k < 230 then 52023413 else 50397858
            else if k < 235 then
              if k < 233 then if k < 232 then 48823052 else 47297514 else if k < 234 then 45819586 else 44387833
              else if k < 237 then
                if k < 236 then 43000879 else 41657166
                else if k < 238 then 40355450 else if k < 239 then 39094446 else 37872826
        else if k < 257 then
          if k < 248 then
            if k < 244 then
              if k < 242 then if k < 241 then 36689359 else 35542851 else if k < 243 then 34432281 else 33356252
              else if k < 246 then if k < 245 then 32313958 else 31304171 else if k < 247 then 30326000 else 29378355
            else if k < 252 then
              if k < 250 then if k < 249 then 28460303 else 27570967 else if k < 251 then 26709425 else 25874836
              else if k < 254 then
                if k < 253 then 25066196 else 24282913
                else if k < 255 then 23524140 else if k < 256 then 22789033 else 22076913
          else if k < 266 then
            if k < 261 then
              if k < 259 then if k < 258 then 21386970 else 20718725 else if k < 260 then 20071249 else 19444041
              else if k < 263 then
                if k < 262 then 18836429 else 18247774
                else if k < 264 then 17677596 else if k < 265 then 17125177 else 16590022
            else if k < 270 then
              if k < 268 then if k < 267 then 16071609 else 15569409 else if k < 269 then 15082827 else 14611559
              else if k < 272 then
                if k < 271 then 14155000 else 13712594
                else if k < 273 then 13284125 else if k < 274 then 12869009 else 12466884

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem floor_nat (j : Fin 74) :
    3000000000 ≤ summed j ∧ 3000000000 ≤ double j := by
  exact (by decide +kernel : ∀ k : Fin 74,
    3000000000 ≤ summed k ∧ 3000000000 ≤ double k) j

end Response.SAT.Frame.Diag
