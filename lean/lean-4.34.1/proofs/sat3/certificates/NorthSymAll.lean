module

public import NorthSymmetry
public import NorthAllProducts
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 24000
namespace NorthCert
open _root_.NorthCert.Sym
def rows78 : List (List ℕ) := []
theorem okS78 : syms 78 rows78 := by rfl
def rows77 : List (List ℕ) := Block77.rows :: rows78
theorem row77 : against Block77.rows 77 77 rows77 := by decide +kernel
theorem okS77 : syms 77 rows77 := by
  rw [rows77,syms,Bool.and_eq_true]; exact ⟨row77,okS78⟩
def rows76 : List (List ℕ) := Block76.rows :: rows77
theorem row76 : against Block76.rows 76 76 rows76 := by decide +kernel
theorem okS76 : syms 76 rows76 := by
  rw [rows76,syms,Bool.and_eq_true]; exact ⟨row76,okS77⟩
def rows75 : List (List ℕ) := Block75.rows :: rows76
theorem row75 : against Block75.rows 75 75 rows75 := by decide +kernel
theorem okS75 : syms 75 rows75 := by
  rw [rows75,syms,Bool.and_eq_true]; exact ⟨row75,okS76⟩
def rows74 : List (List ℕ) := Block74.rows :: rows75
theorem row74 : against Block74.rows 74 74 rows74 := by decide +kernel
theorem okS74 : syms 74 rows74 := by
  rw [rows74,syms,Bool.and_eq_true]; exact ⟨row74,okS75⟩
def rows73 : List (List ℕ) := Block73.rows :: rows74
theorem row73 : against Block73.rows 73 73 rows73 := by decide +kernel
theorem okS73 : syms 73 rows73 := by
  rw [rows73,syms,Bool.and_eq_true]; exact ⟨row73,okS74⟩
def rows72 : List (List ℕ) := Block72.rows :: rows73
theorem row72 : against Block72.rows 72 72 rows72 := by decide +kernel
theorem okS72 : syms 72 rows72 := by
  rw [rows72,syms,Bool.and_eq_true]; exact ⟨row72,okS73⟩
def rows71 : List (List ℕ) := Block71.rows :: rows72
theorem row71 : against Block71.rows 71 71 rows71 := by decide +kernel
theorem okS71 : syms 71 rows71 := by
  rw [rows71,syms,Bool.and_eq_true]; exact ⟨row71,okS72⟩
def rows70 : List (List ℕ) := Block70.rows :: rows71
theorem row70 : against Block70.rows 70 70 rows70 := by decide +kernel
theorem okS70 : syms 70 rows70 := by
  rw [rows70,syms,Bool.and_eq_true]; exact ⟨row70,okS71⟩
def rows69 : List (List ℕ) := Block69.rows :: rows70
theorem row69 : against Block69.rows 69 69 rows69 := by decide +kernel
theorem okS69 : syms 69 rows69 := by
  rw [rows69,syms,Bool.and_eq_true]; exact ⟨row69,okS70⟩
def rows68 : List (List ℕ) := Block68.rows :: rows69
theorem row68 : against Block68.rows 68 68 rows68 := by decide +kernel
theorem okS68 : syms 68 rows68 := by
  rw [rows68,syms,Bool.and_eq_true]; exact ⟨row68,okS69⟩
def rows67 : List (List ℕ) := Block67.rows :: rows68
theorem row67 : against Block67.rows 67 67 rows67 := by decide +kernel
theorem okS67 : syms 67 rows67 := by
  rw [rows67,syms,Bool.and_eq_true]; exact ⟨row67,okS68⟩
def rows66 : List (List ℕ) := Block66.rows :: rows67
theorem row66 : against Block66.rows 66 66 rows66 := by decide +kernel
theorem okS66 : syms 66 rows66 := by
  rw [rows66,syms,Bool.and_eq_true]; exact ⟨row66,okS67⟩
def rows65 : List (List ℕ) := Block65.rows :: rows66
theorem row65 : against Block65.rows 65 65 rows65 := by decide +kernel
theorem okS65 : syms 65 rows65 := by
  rw [rows65,syms,Bool.and_eq_true]; exact ⟨row65,okS66⟩
def rows64 : List (List ℕ) := Block64.rows :: rows65
theorem row64 : against Block64.rows 64 64 rows64 := by decide +kernel
theorem okS64 : syms 64 rows64 := by
  rw [rows64,syms,Bool.and_eq_true]; exact ⟨row64,okS65⟩
def rows63 : List (List ℕ) := Block63.rows :: rows64
theorem row63 : against Block63.rows 63 63 rows63 := by decide +kernel
theorem okS63 : syms 63 rows63 := by
  rw [rows63,syms,Bool.and_eq_true]; exact ⟨row63,okS64⟩
def rows62 : List (List ℕ) := Block62.rows :: rows63
theorem row62 : against Block62.rows 62 62 rows62 := by decide +kernel
theorem okS62 : syms 62 rows62 := by
  rw [rows62,syms,Bool.and_eq_true]; exact ⟨row62,okS63⟩
def rows61 : List (List ℕ) := Block61.rows :: rows62
theorem row61 : against Block61.rows 61 61 rows61 := by decide +kernel
theorem okS61 : syms 61 rows61 := by
  rw [rows61,syms,Bool.and_eq_true]; exact ⟨row61,okS62⟩
def rows60 : List (List ℕ) := Block60.rows :: rows61
theorem row60 : against Block60.rows 60 60 rows60 := by decide +kernel
theorem okS60 : syms 60 rows60 := by
  rw [rows60,syms,Bool.and_eq_true]; exact ⟨row60,okS61⟩
def rows59 : List (List ℕ) := Block59.rows :: rows60
theorem row59 : against Block59.rows 59 59 rows59 := by decide +kernel
theorem okS59 : syms 59 rows59 := by
  rw [rows59,syms,Bool.and_eq_true]; exact ⟨row59,okS60⟩
def rows58 : List (List ℕ) := Block58.rows :: rows59
theorem row58 : against Block58.rows 58 58 rows58 := by decide +kernel
theorem okS58 : syms 58 rows58 := by
  rw [rows58,syms,Bool.and_eq_true]; exact ⟨row58,okS59⟩
def rows57 : List (List ℕ) := Block57.rows :: rows58
theorem row57 : against Block57.rows 57 57 rows57 := by decide +kernel
theorem okS57 : syms 57 rows57 := by
  rw [rows57,syms,Bool.and_eq_true]; exact ⟨row57,okS58⟩
def rows56 : List (List ℕ) := Block56.rows :: rows57
theorem row56 : against Block56.rows 56 56 rows56 := by decide +kernel
theorem okS56 : syms 56 rows56 := by
  rw [rows56,syms,Bool.and_eq_true]; exact ⟨row56,okS57⟩
def rows55 : List (List ℕ) := Block55.rows :: rows56
theorem row55 : against Block55.rows 55 55 rows55 := by decide +kernel
theorem okS55 : syms 55 rows55 := by
  rw [rows55,syms,Bool.and_eq_true]; exact ⟨row55,okS56⟩
def rows54 : List (List ℕ) := Block54.rows :: rows55
theorem row54 : against Block54.rows 54 54 rows54 := by decide +kernel
theorem okS54 : syms 54 rows54 := by
  rw [rows54,syms,Bool.and_eq_true]; exact ⟨row54,okS55⟩
def rows53 : List (List ℕ) := Block53.rows :: rows54
theorem row53 : against Block53.rows 53 53 rows53 := by decide +kernel
theorem okS53 : syms 53 rows53 := by
  rw [rows53,syms,Bool.and_eq_true]; exact ⟨row53,okS54⟩
def rows52 : List (List ℕ) := Block52.rows :: rows53
theorem row52 : against Block52.rows 52 52 rows52 := by decide +kernel
theorem okS52 : syms 52 rows52 := by
  rw [rows52,syms,Bool.and_eq_true]; exact ⟨row52,okS53⟩
def rows51 : List (List ℕ) := Block51.rows :: rows52
theorem row51 : against Block51.rows 51 51 rows51 := by decide +kernel
theorem okS51 : syms 51 rows51 := by
  rw [rows51,syms,Bool.and_eq_true]; exact ⟨row51,okS52⟩
def rows50 : List (List ℕ) := Block50.rows :: rows51
theorem row50 : against Block50.rows 50 50 rows50 := by decide +kernel
theorem okS50 : syms 50 rows50 := by
  rw [rows50,syms,Bool.and_eq_true]; exact ⟨row50,okS51⟩
def rows49 : List (List ℕ) := Block49.rows :: rows50
theorem row49 : against Block49.rows 49 49 rows49 := by decide +kernel
theorem okS49 : syms 49 rows49 := by
  rw [rows49,syms,Bool.and_eq_true]; exact ⟨row49,okS50⟩
def rows48 : List (List ℕ) := Block48.rows :: rows49
theorem row48 : against Block48.rows 48 48 rows48 := by decide +kernel
theorem okS48 : syms 48 rows48 := by
  rw [rows48,syms,Bool.and_eq_true]; exact ⟨row48,okS49⟩
def rows47 : List (List ℕ) := Block47.rows :: rows48
theorem row47 : against Block47.rows 47 47 rows47 := by decide +kernel
theorem okS47 : syms 47 rows47 := by
  rw [rows47,syms,Bool.and_eq_true]; exact ⟨row47,okS48⟩
def rows46 : List (List ℕ) := Block46.rows :: rows47
theorem row46 : against Block46.rows 46 46 rows46 := by decide +kernel
theorem okS46 : syms 46 rows46 := by
  rw [rows46,syms,Bool.and_eq_true]; exact ⟨row46,okS47⟩
def rows45 : List (List ℕ) := Block45.rows :: rows46
theorem row45 : against Block45.rows 45 45 rows45 := by decide +kernel
theorem okS45 : syms 45 rows45 := by
  rw [rows45,syms,Bool.and_eq_true]; exact ⟨row45,okS46⟩
def rows44 : List (List ℕ) := Block44.rows :: rows45
theorem row44 : against Block44.rows 44 44 rows44 := by decide +kernel
theorem okS44 : syms 44 rows44 := by
  rw [rows44,syms,Bool.and_eq_true]; exact ⟨row44,okS45⟩
def rows43 : List (List ℕ) := Block43.rows :: rows44
theorem row43 : against Block43.rows 43 43 rows43 := by decide +kernel
theorem okS43 : syms 43 rows43 := by
  rw [rows43,syms,Bool.and_eq_true]; exact ⟨row43,okS44⟩
def rows42 : List (List ℕ) := Block42.rows :: rows43
theorem row42 : against Block42.rows 42 42 rows42 := by decide +kernel
theorem okS42 : syms 42 rows42 := by
  rw [rows42,syms,Bool.and_eq_true]; exact ⟨row42,okS43⟩
def rows41 : List (List ℕ) := Block41.rows :: rows42
theorem row41 : against Block41.rows 41 41 rows41 := by decide +kernel
theorem okS41 : syms 41 rows41 := by
  rw [rows41,syms,Bool.and_eq_true]; exact ⟨row41,okS42⟩
def rows40 : List (List ℕ) := Block40.rows :: rows41
theorem row40 : against Block40.rows 40 40 rows40 := by decide +kernel
theorem okS40 : syms 40 rows40 := by
  rw [rows40,syms,Bool.and_eq_true]; exact ⟨row40,okS41⟩
def rows39 : List (List ℕ) := Block39.rows :: rows40
theorem row39 : against Block39.rows 39 39 rows39 := by decide +kernel
theorem okS39 : syms 39 rows39 := by
  rw [rows39,syms,Bool.and_eq_true]; exact ⟨row39,okS40⟩
def rows38 : List (List ℕ) := Block38.rows :: rows39
theorem row38 : against Block38.rows 38 38 rows38 := by decide +kernel
theorem okS38 : syms 38 rows38 := by
  rw [rows38,syms,Bool.and_eq_true]; exact ⟨row38,okS39⟩
def rows37 : List (List ℕ) := Block37.rows :: rows38
theorem row37 : against Block37.rows 37 37 rows37 := by decide +kernel
theorem okS37 : syms 37 rows37 := by
  rw [rows37,syms,Bool.and_eq_true]; exact ⟨row37,okS38⟩
def rows36 : List (List ℕ) := Block36.rows :: rows37
theorem row36 : against Block36.rows 36 36 rows36 := by decide +kernel
theorem okS36 : syms 36 rows36 := by
  rw [rows36,syms,Bool.and_eq_true]; exact ⟨row36,okS37⟩
def rows35 : List (List ℕ) := Block35.rows :: rows36
theorem row35 : against Block35.rows 35 35 rows35 := by decide +kernel
theorem okS35 : syms 35 rows35 := by
  rw [rows35,syms,Bool.and_eq_true]; exact ⟨row35,okS36⟩
def rows34 : List (List ℕ) := Block34.rows :: rows35
theorem row34 : against Block34.rows 34 34 rows34 := by decide +kernel
theorem okS34 : syms 34 rows34 := by
  rw [rows34,syms,Bool.and_eq_true]; exact ⟨row34,okS35⟩
def rows33 : List (List ℕ) := Block33.rows :: rows34
theorem row33 : against Block33.rows 33 33 rows33 := by decide +kernel
theorem okS33 : syms 33 rows33 := by
  rw [rows33,syms,Bool.and_eq_true]; exact ⟨row33,okS34⟩
def rows32 : List (List ℕ) := Block32.rows :: rows33
theorem row32 : against Block32.rows 32 32 rows32 := by decide +kernel
theorem okS32 : syms 32 rows32 := by
  rw [rows32,syms,Bool.and_eq_true]; exact ⟨row32,okS33⟩
def rows31 : List (List ℕ) := Block31.rows :: rows32
theorem row31 : against Block31.rows 31 31 rows31 := by decide +kernel
theorem okS31 : syms 31 rows31 := by
  rw [rows31,syms,Bool.and_eq_true]; exact ⟨row31,okS32⟩
def rows30 : List (List ℕ) := Block30.rows :: rows31
theorem row30 : against Block30.rows 30 30 rows30 := by decide +kernel
theorem okS30 : syms 30 rows30 := by
  rw [rows30,syms,Bool.and_eq_true]; exact ⟨row30,okS31⟩
def rows29 : List (List ℕ) := Block29.rows :: rows30
theorem row29 : against Block29.rows 29 29 rows29 := by decide +kernel
theorem okS29 : syms 29 rows29 := by
  rw [rows29,syms,Bool.and_eq_true]; exact ⟨row29,okS30⟩
def rows28 : List (List ℕ) := Block28.rows :: rows29
theorem row28 : against Block28.rows 28 28 rows28 := by decide +kernel
theorem okS28 : syms 28 rows28 := by
  rw [rows28,syms,Bool.and_eq_true]; exact ⟨row28,okS29⟩
def rows27 : List (List ℕ) := Block27.rows :: rows28
theorem row27 : against Block27.rows 27 27 rows27 := by decide +kernel
theorem okS27 : syms 27 rows27 := by
  rw [rows27,syms,Bool.and_eq_true]; exact ⟨row27,okS28⟩
def rows26 : List (List ℕ) := Block26.rows :: rows27
theorem row26 : against Block26.rows 26 26 rows26 := by decide +kernel
theorem okS26 : syms 26 rows26 := by
  rw [rows26,syms,Bool.and_eq_true]; exact ⟨row26,okS27⟩
def rows25 : List (List ℕ) := Block25.rows :: rows26
theorem row25 : against Block25.rows 25 25 rows25 := by decide +kernel
theorem okS25 : syms 25 rows25 := by
  rw [rows25,syms,Bool.and_eq_true]; exact ⟨row25,okS26⟩
def rows24 : List (List ℕ) := Block24.rows :: rows25
theorem row24 : against Block24.rows 24 24 rows24 := by decide +kernel
theorem okS24 : syms 24 rows24 := by
  rw [rows24,syms,Bool.and_eq_true]; exact ⟨row24,okS25⟩
def rows23 : List (List ℕ) := Block23.rows :: rows24
theorem row23 : against Block23.rows 23 23 rows23 := by decide +kernel
theorem okS23 : syms 23 rows23 := by
  rw [rows23,syms,Bool.and_eq_true]; exact ⟨row23,okS24⟩
def rows22 : List (List ℕ) := Block22.rows :: rows23
theorem row22 : against Block22.rows 22 22 rows22 := by decide +kernel
theorem okS22 : syms 22 rows22 := by
  rw [rows22,syms,Bool.and_eq_true]; exact ⟨row22,okS23⟩
def rows21 : List (List ℕ) := Block21.rows :: rows22
theorem row21 : against Block21.rows 21 21 rows21 := by decide +kernel
theorem okS21 : syms 21 rows21 := by
  rw [rows21,syms,Bool.and_eq_true]; exact ⟨row21,okS22⟩
def rows20 : List (List ℕ) := Block20.rows :: rows21
theorem row20 : against Block20.rows 20 20 rows20 := by decide +kernel
theorem okS20 : syms 20 rows20 := by
  rw [rows20,syms,Bool.and_eq_true]; exact ⟨row20,okS21⟩
def rows19 : List (List ℕ) := Block19.rows :: rows20
theorem row19 : against Block19.rows 19 19 rows19 := by decide +kernel
theorem okS19 : syms 19 rows19 := by
  rw [rows19,syms,Bool.and_eq_true]; exact ⟨row19,okS20⟩
def rows18 : List (List ℕ) := Block18.rows :: rows19
theorem row18 : against Block18.rows 18 18 rows18 := by decide +kernel
theorem okS18 : syms 18 rows18 := by
  rw [rows18,syms,Bool.and_eq_true]; exact ⟨row18,okS19⟩
def rows17 : List (List ℕ) := Block17.rows :: rows18
theorem row17 : against Block17.rows 17 17 rows17 := by decide +kernel
theorem okS17 : syms 17 rows17 := by
  rw [rows17,syms,Bool.and_eq_true]; exact ⟨row17,okS18⟩
def rows16 : List (List ℕ) := Block16.rows :: rows17
theorem row16 : against Block16.rows 16 16 rows16 := by decide +kernel
theorem okS16 : syms 16 rows16 := by
  rw [rows16,syms,Bool.and_eq_true]; exact ⟨row16,okS17⟩
def rows15 : List (List ℕ) := Block15.rows :: rows16
theorem row15 : against Block15.rows 15 15 rows15 := by decide +kernel
theorem okS15 : syms 15 rows15 := by
  rw [rows15,syms,Bool.and_eq_true]; exact ⟨row15,okS16⟩
def rows14 : List (List ℕ) := Block14.rows :: rows15
theorem row14 : against Block14.rows 14 14 rows14 := by decide +kernel
theorem okS14 : syms 14 rows14 := by
  rw [rows14,syms,Bool.and_eq_true]; exact ⟨row14,okS15⟩
def rows13 : List (List ℕ) := Block13.rows :: rows14
theorem row13 : against Block13.rows 13 13 rows13 := by decide +kernel
theorem okS13 : syms 13 rows13 := by
  rw [rows13,syms,Bool.and_eq_true]; exact ⟨row13,okS14⟩
def rows12 : List (List ℕ) := Block12.rows :: rows13
theorem row12 : against Block12.rows 12 12 rows12 := by decide +kernel
theorem okS12 : syms 12 rows12 := by
  rw [rows12,syms,Bool.and_eq_true]; exact ⟨row12,okS13⟩
def rows11 : List (List ℕ) := Block11.rows :: rows12
theorem row11 : against Block11.rows 11 11 rows11 := by decide +kernel
theorem okS11 : syms 11 rows11 := by
  rw [rows11,syms,Bool.and_eq_true]; exact ⟨row11,okS12⟩
def rows10 : List (List ℕ) := Block10.rows :: rows11
theorem row10 : against Block10.rows 10 10 rows10 := by decide +kernel
theorem okS10 : syms 10 rows10 := by
  rw [rows10,syms,Bool.and_eq_true]; exact ⟨row10,okS11⟩
def rows9 : List (List ℕ) := Block9.rows :: rows10
theorem row9 : against Block9.rows 9 9 rows9 := by decide +kernel
theorem okS9 : syms 9 rows9 := by
  rw [rows9,syms,Bool.and_eq_true]; exact ⟨row9,okS10⟩
def rows8 : List (List ℕ) := Block8.rows :: rows9
theorem row8 : against Block8.rows 8 8 rows8 := by decide +kernel
theorem okS8 : syms 8 rows8 := by
  rw [rows8,syms,Bool.and_eq_true]; exact ⟨row8,okS9⟩
def rows7 : List (List ℕ) := Block7.rows :: rows8
theorem row7 : against Block7.rows 7 7 rows7 := by decide +kernel
theorem okS7 : syms 7 rows7 := by
  rw [rows7,syms,Bool.and_eq_true]; exact ⟨row7,okS8⟩
def rows6 : List (List ℕ) := Block6.rows :: rows7
theorem row6 : against Block6.rows 6 6 rows6 := by decide +kernel
theorem okS6 : syms 6 rows6 := by
  rw [rows6,syms,Bool.and_eq_true]; exact ⟨row6,okS7⟩
def rows5 : List (List ℕ) := Block5.rows :: rows6
theorem row5 : against Block5.rows 5 5 rows5 := by decide +kernel
theorem okS5 : syms 5 rows5 := by
  rw [rows5,syms,Bool.and_eq_true]; exact ⟨row5,okS6⟩
def rows4 : List (List ℕ) := Block4.rows :: rows5
theorem row4 : against Block4.rows 4 4 rows4 := by decide +kernel
theorem okS4 : syms 4 rows4 := by
  rw [rows4,syms,Bool.and_eq_true]; exact ⟨row4,okS5⟩
def rows3 : List (List ℕ) := Block3.rows :: rows4
theorem row3 : against Block3.rows 3 3 rows3 := by decide +kernel
theorem okS3 : syms 3 rows3 := by
  rw [rows3,syms,Bool.and_eq_true]; exact ⟨row3,okS4⟩
def rows2 : List (List ℕ) := Block2.rows :: rows3
theorem row2 : against Block2.rows 2 2 rows2 := by decide +kernel
theorem okS2 : syms 2 rows2 := by
  rw [rows2,syms,Bool.and_eq_true]; exact ⟨row2,okS3⟩
def rows1 : List (List ℕ) := Block1.rows :: rows2
theorem row1 : against Block1.rows 1 1 rows1 := by decide +kernel
theorem okS1 : syms 1 rows1 := by
  rw [rows1,syms,Bool.and_eq_true]; exact ⟨row1,okS2⟩
def rows0 : List (List ℕ) := Block0.rows :: rows1
theorem row0 : against Block0.rows 0 0 rows0 := by decide +kernel
theorem okS0 : syms 0 rows0 := by
  rw [rows0,syms,Bool.and_eq_true]; exact ⟨row0,okS1⟩
theorem hrows : rows0.all (fun xs=>decide (xs.length=32)) := by decide +kernel
theorem hcount : rows0.length = 78 := by decide +kernel
theorem flat : rows0.flatten=xs0 := by
  have eq78 : rows78.flatten=xs78 := rfl
  have eq77 : rows77.flatten=xs77 := by rw [rows77,List.flatten_cons,eq78,xs77]
  have eq76 : rows76.flatten=xs76 := by rw [rows76,List.flatten_cons,eq77,xs76]
  have eq75 : rows75.flatten=xs75 := by rw [rows75,List.flatten_cons,eq76,xs75]
  have eq74 : rows74.flatten=xs74 := by rw [rows74,List.flatten_cons,eq75,xs74]
  have eq73 : rows73.flatten=xs73 := by rw [rows73,List.flatten_cons,eq74,xs73]
  have eq72 : rows72.flatten=xs72 := by rw [rows72,List.flatten_cons,eq73,xs72]
  have eq71 : rows71.flatten=xs71 := by rw [rows71,List.flatten_cons,eq72,xs71]
  have eq70 : rows70.flatten=xs70 := by rw [rows70,List.flatten_cons,eq71,xs70]
  have eq69 : rows69.flatten=xs69 := by rw [rows69,List.flatten_cons,eq70,xs69]
  have eq68 : rows68.flatten=xs68 := by rw [rows68,List.flatten_cons,eq69,xs68]
  have eq67 : rows67.flatten=xs67 := by rw [rows67,List.flatten_cons,eq68,xs67]
  have eq66 : rows66.flatten=xs66 := by rw [rows66,List.flatten_cons,eq67,xs66]
  have eq65 : rows65.flatten=xs65 := by rw [rows65,List.flatten_cons,eq66,xs65]
  have eq64 : rows64.flatten=xs64 := by rw [rows64,List.flatten_cons,eq65,xs64]
  have eq63 : rows63.flatten=xs63 := by rw [rows63,List.flatten_cons,eq64,xs63]
  have eq62 : rows62.flatten=xs62 := by rw [rows62,List.flatten_cons,eq63,xs62]
  have eq61 : rows61.flatten=xs61 := by rw [rows61,List.flatten_cons,eq62,xs61]
  have eq60 : rows60.flatten=xs60 := by rw [rows60,List.flatten_cons,eq61,xs60]
  have eq59 : rows59.flatten=xs59 := by rw [rows59,List.flatten_cons,eq60,xs59]
  have eq58 : rows58.flatten=xs58 := by rw [rows58,List.flatten_cons,eq59,xs58]
  have eq57 : rows57.flatten=xs57 := by rw [rows57,List.flatten_cons,eq58,xs57]
  have eq56 : rows56.flatten=xs56 := by rw [rows56,List.flatten_cons,eq57,xs56]
  have eq55 : rows55.flatten=xs55 := by rw [rows55,List.flatten_cons,eq56,xs55]
  have eq54 : rows54.flatten=xs54 := by rw [rows54,List.flatten_cons,eq55,xs54]
  have eq53 : rows53.flatten=xs53 := by rw [rows53,List.flatten_cons,eq54,xs53]
  have eq52 : rows52.flatten=xs52 := by rw [rows52,List.flatten_cons,eq53,xs52]
  have eq51 : rows51.flatten=xs51 := by rw [rows51,List.flatten_cons,eq52,xs51]
  have eq50 : rows50.flatten=xs50 := by rw [rows50,List.flatten_cons,eq51,xs50]
  have eq49 : rows49.flatten=xs49 := by rw [rows49,List.flatten_cons,eq50,xs49]
  have eq48 : rows48.flatten=xs48 := by rw [rows48,List.flatten_cons,eq49,xs48]
  have eq47 : rows47.flatten=xs47 := by rw [rows47,List.flatten_cons,eq48,xs47]
  have eq46 : rows46.flatten=xs46 := by rw [rows46,List.flatten_cons,eq47,xs46]
  have eq45 : rows45.flatten=xs45 := by rw [rows45,List.flatten_cons,eq46,xs45]
  have eq44 : rows44.flatten=xs44 := by rw [rows44,List.flatten_cons,eq45,xs44]
  have eq43 : rows43.flatten=xs43 := by rw [rows43,List.flatten_cons,eq44,xs43]
  have eq42 : rows42.flatten=xs42 := by rw [rows42,List.flatten_cons,eq43,xs42]
  have eq41 : rows41.flatten=xs41 := by rw [rows41,List.flatten_cons,eq42,xs41]
  have eq40 : rows40.flatten=xs40 := by rw [rows40,List.flatten_cons,eq41,xs40]
  have eq39 : rows39.flatten=xs39 := by rw [rows39,List.flatten_cons,eq40,xs39]
  have eq38 : rows38.flatten=xs38 := by rw [rows38,List.flatten_cons,eq39,xs38]
  have eq37 : rows37.flatten=xs37 := by rw [rows37,List.flatten_cons,eq38,xs37]
  have eq36 : rows36.flatten=xs36 := by rw [rows36,List.flatten_cons,eq37,xs36]
  have eq35 : rows35.flatten=xs35 := by rw [rows35,List.flatten_cons,eq36,xs35]
  have eq34 : rows34.flatten=xs34 := by rw [rows34,List.flatten_cons,eq35,xs34]
  have eq33 : rows33.flatten=xs33 := by rw [rows33,List.flatten_cons,eq34,xs33]
  have eq32 : rows32.flatten=xs32 := by rw [rows32,List.flatten_cons,eq33,xs32]
  have eq31 : rows31.flatten=xs31 := by rw [rows31,List.flatten_cons,eq32,xs31]
  have eq30 : rows30.flatten=xs30 := by rw [rows30,List.flatten_cons,eq31,xs30]
  have eq29 : rows29.flatten=xs29 := by rw [rows29,List.flatten_cons,eq30,xs29]
  have eq28 : rows28.flatten=xs28 := by rw [rows28,List.flatten_cons,eq29,xs28]
  have eq27 : rows27.flatten=xs27 := by rw [rows27,List.flatten_cons,eq28,xs27]
  have eq26 : rows26.flatten=xs26 := by rw [rows26,List.flatten_cons,eq27,xs26]
  have eq25 : rows25.flatten=xs25 := by rw [rows25,List.flatten_cons,eq26,xs25]
  have eq24 : rows24.flatten=xs24 := by rw [rows24,List.flatten_cons,eq25,xs24]
  have eq23 : rows23.flatten=xs23 := by rw [rows23,List.flatten_cons,eq24,xs23]
  have eq22 : rows22.flatten=xs22 := by rw [rows22,List.flatten_cons,eq23,xs22]
  have eq21 : rows21.flatten=xs21 := by rw [rows21,List.flatten_cons,eq22,xs21]
  have eq20 : rows20.flatten=xs20 := by rw [rows20,List.flatten_cons,eq21,xs20]
  have eq19 : rows19.flatten=xs19 := by rw [rows19,List.flatten_cons,eq20,xs19]
  have eq18 : rows18.flatten=xs18 := by rw [rows18,List.flatten_cons,eq19,xs18]
  have eq17 : rows17.flatten=xs17 := by rw [rows17,List.flatten_cons,eq18,xs17]
  have eq16 : rows16.flatten=xs16 := by rw [rows16,List.flatten_cons,eq17,xs16]
  have eq15 : rows15.flatten=xs15 := by rw [rows15,List.flatten_cons,eq16,xs15]
  have eq14 : rows14.flatten=xs14 := by rw [rows14,List.flatten_cons,eq15,xs14]
  have eq13 : rows13.flatten=xs13 := by rw [rows13,List.flatten_cons,eq14,xs13]
  have eq12 : rows12.flatten=xs12 := by rw [rows12,List.flatten_cons,eq13,xs12]
  have eq11 : rows11.flatten=xs11 := by rw [rows11,List.flatten_cons,eq12,xs11]
  have eq10 : rows10.flatten=xs10 := by rw [rows10,List.flatten_cons,eq11,xs10]
  have eq9 : rows9.flatten=xs9 := by rw [rows9,List.flatten_cons,eq10,xs9]
  have eq8 : rows8.flatten=xs8 := by rw [rows8,List.flatten_cons,eq9,xs8]
  have eq7 : rows7.flatten=xs7 := by rw [rows7,List.flatten_cons,eq8,xs7]
  have eq6 : rows6.flatten=xs6 := by rw [rows6,List.flatten_cons,eq7,xs6]
  have eq5 : rows5.flatten=xs5 := by rw [rows5,List.flatten_cons,eq6,xs5]
  have eq4 : rows4.flatten=xs4 := by rw [rows4,List.flatten_cons,eq5,xs4]
  have eq3 : rows3.flatten=xs3 := by rw [rows3,List.flatten_cons,eq4,xs3]
  have eq2 : rows2.flatten=xs2 := by rw [rows2,List.flatten_cons,eq3,xs2]
  have eq1 : rows1.flatten=xs1 := by rw [rows1,List.flatten_cons,eq2,xs1]
  have eq0 : rows0.flatten=xs0 := by rw [rows0,List.flatten_cons,eq1,xs0]
  exact eq0
theorem A_symmetric (i j : Fin 2496) : A i j = A j i := by
  have hh := matrix_symm hrows hcount okS0 i j
  rw [flat] at hh
  exact hh
#print axioms A_symmetric
end NorthCert
