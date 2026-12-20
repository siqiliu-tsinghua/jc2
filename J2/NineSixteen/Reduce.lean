module

public import J2.NineSixteen.Code

/-! # 按两种正权先后缩放，保留上下两组的非零系数 -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)
open Check
variable {t : Jet K} {σ : ℕ → K}

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def faceVars : List ℕ := [163,173,181,193,877,883,907,919,937,947,967]
def laterVars : List ℕ := [211,227,233,241,977,991,1009,1019,1031,1039,1051,1063,263,271,281,293,1087,1093,1103,1117,1129,1153,1171,1187,313,331,347,353,1217,1229,1237,1259,1279,1289,1297,79,383,397,409,1319,1327,1367,1381,1409,1427,1433,439,449,461,1471,1483,1489,1499,1523,1543,89,503,521,1579,1597,1607,1613,1621,1637,571,587,1723,1741,1753,1777,101,641,1847,1867,1873,1879,1901,1993,1999,2011,2027,107,2099,2113,2131,2141,2251,2269,2281,113,2371,2381,2389,2521,2539,2659,2671,2767]

def height : ℕ → ℕ
  | 79 => 4
  | 89 => 7
  | 101 => 10
  | 107 => 13
  | 113 => 16
  | 163 => 1
  | 173 => 2
  | 181 => 3
  | 193 => 4
  | 211 => 2
  | 227 => 3
  | 233 => 4
  | 241 => 5
  | 263 => 3
  | 271 => 4
  | 281 => 5
  | 293 => 6
  | 313 => 4
  | 331 => 5
  | 347 => 6
  | 353 => 7
  | 383 => 6
  | 397 => 7
  | 409 => 8
  | 439 => 7
  | 449 => 8
  | 461 => 9
  | 503 => 9
  | 521 => 10
  | 571 => 10
  | 587 => 11
  | 641 => 12
  | 877 => 1
  | 883 => 2
  | 907 => 3
  | 919 => 4
  | 937 => 5
  | 947 => 6
  | 967 => 7
  | 977 => 1
  | 991 => 2
  | 1009 => 3
  | 1019 => 4
  | 1031 => 5
  | 1039 => 6
  | 1051 => 7
  | 1063 => 8
  | 1087 => 2
  | 1093 => 3
  | 1103 => 4
  | 1117 => 5
  | 1129 => 6
  | 1153 => 7
  | 1171 => 8
  | 1187 => 9
  | 1217 => 4
  | 1229 => 5
  | 1237 => 6
  | 1259 => 7
  | 1279 => 8
  | 1289 => 9
  | 1297 => 10
  | 1319 => 5
  | 1327 => 6
  | 1367 => 7
  | 1381 => 8
  | 1409 => 9
  | 1427 => 10
  | 1433 => 11
  | 1471 => 7
  | 1483 => 8
  | 1489 => 9
  | 1499 => 10
  | 1523 => 11
  | 1543 => 12
  | 1579 => 8
  | 1597 => 9
  | 1607 => 10
  | 1613 => 11
  | 1621 => 12
  | 1637 => 13
  | 1723 => 11
  | 1741 => 12
  | 1753 => 13
  | 1777 => 14
  | 1847 => 11
  | 1867 => 12
  | 1873 => 13
  | 1879 => 14
  | 1901 => 15
  | 1993 => 13
  | 1999 => 14
  | 2011 => 15
  | 2027 => 16
  | 2099 => 14
  | 2113 => 15
  | 2131 => 16
  | 2141 => 17
  | 2251 => 16
  | 2269 => 17
  | 2281 => 18
  | 2371 => 17
  | 2381 => 18
  | 2389 => 19
  | 2521 => 19
  | 2539 => 20
  | 2659 => 20
  | 2671 => 21
  | 2767 => 22
  | _ => 0

def layer : ℕ → ℕ
  | 79 => 3
  | 89 => 5
  | 101 => 7
  | 107 => 9
  | 113 => 11
  | 211 => 1
  | 227 => 1
  | 233 => 1
  | 241 => 1
  | 263 => 2
  | 271 => 2
  | 281 => 2
  | 293 => 2
  | 313 => 3
  | 331 => 3
  | 347 => 3
  | 353 => 3
  | 383 => 4
  | 397 => 4
  | 409 => 4
  | 439 => 5
  | 449 => 5
  | 461 => 5
  | 503 => 6
  | 521 => 6
  | 571 => 7
  | 587 => 7
  | 641 => 8
  | 977 => 1
  | 991 => 1
  | 1009 => 1
  | 1019 => 1
  | 1031 => 1
  | 1039 => 1
  | 1051 => 1
  | 1063 => 1
  | 1087 => 2
  | 1093 => 2
  | 1103 => 2
  | 1117 => 2
  | 1129 => 2
  | 1153 => 2
  | 1171 => 2
  | 1187 => 2
  | 1217 => 3
  | 1229 => 3
  | 1237 => 3
  | 1259 => 3
  | 1279 => 3
  | 1289 => 3
  | 1297 => 3
  | 1319 => 4
  | 1327 => 4
  | 1367 => 4
  | 1381 => 4
  | 1409 => 4
  | 1427 => 4
  | 1433 => 4
  | 1471 => 5
  | 1483 => 5
  | 1489 => 5
  | 1499 => 5
  | 1523 => 5
  | 1543 => 5
  | 1579 => 6
  | 1597 => 6
  | 1607 => 6
  | 1613 => 6
  | 1621 => 6
  | 1637 => 6
  | 1723 => 7
  | 1741 => 7
  | 1753 => 7
  | 1777 => 7
  | 1847 => 8
  | 1867 => 8
  | 1873 => 8
  | 1879 => 8
  | 1901 => 8
  | 1993 => 9
  | 1999 => 9
  | 2011 => 9
  | 2027 => 9
  | 2099 => 10
  | 2113 => 10
  | 2131 => 10
  | 2141 => 10
  | 2251 => 11
  | 2269 => 11
  | 2281 => 11
  | 2371 => 12
  | 2381 => 12
  | 2389 => 12
  | 2521 => 13
  | 2539 => 13
  | 2659 => 14
  | 2671 => 14
  | 2767 => 15
  | _ => 0

def system : List Row := (List.range 16).flatMap rows
def equations := system.map (expand [] 1)

def normal (n : ℕ) := (rows n).map (expand [] 1)
def fits (l : List Check.Sum) : Bool :=
  l.all (sameWeight (faceVars++laterVars) height 2) &&
    l.all (sameWeight (faceVars++laterVars) layer 2)

theorem scale_vars : bigraded faceVars laterVars height layer 2 [] = true := by
  have hp : ∀ i ∈ faceVars ++ laterVars, i.Prime := by
    let vs : List ℕ := [19,21,23,25,132,134,136,138,140,142,144,28,30,32,34,146,148,150,152,154,156,158,160,37,39,41,43,162,164,166,168,170,172,174,176,46,48,50,52,180,182,184,186,188,190,192,3,57,59,61,196,198,200,202,204,206,208,66,68,70,214,216,218,220,222,224,5,77,79,230,232,234,236,238,240,86,88,250,252,254,256,7,97,264,266,268,270,272,282,284,286,288,9,298,300,302,304,316,318,320,11,332,334,336,350,352,366,368,384]
    have he : faceVars ++ laterVars = vs.map label := by unfold vs; decide +kernel
    have hl : vs.all (fun i => i < 512) = true := by unfold vs; decide +kernel
    rw [he]
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (labels_ok _ (lt_trans (of_decide_eq_true (List.all_eq_true.mp hl _ hj))
      (by decide : 512 < 1536))).1
  have hw : (faceVars ++ laterVars).all (fun i => 0 < height i) = true := by decide +kernel
  simp only [bigraded,graded,Bool.and_eq_true,List.all_nil,and_true]
  refine ⟨⟨List.all_eq_true.mpr ?_,by decide +kernel⟩,by decide +kernel⟩
  intro i hi
  exact decide_eq_true ⟨hp i hi,of_decide_eq_true (List.all_eq_true.mp hw i hi)⟩

theorem fit0 : fits (normal 0) = true := by decide +kernel
theorem fit1 : fits (normal 1) = true := by decide +kernel
theorem fit2 : fits (normal 2) = true := by decide +kernel
theorem fit3 : fits (normal 3) = true := by decide +kernel
theorem fit4 : fits (normal 4) = true := by decide +kernel
theorem fit5 : fits (normal 5) = true := by decide +kernel
theorem fit6 : fits (normal 6) = true := by decide +kernel
theorem fit7 : fits (normal 7) = true := by decide +kernel
theorem fit8 : fits (normal 8) = true := by decide +kernel
theorem fit9 : fits (normal 9) = true := by decide +kernel
theorem fit10 : fits (normal 10) = true := by decide +kernel
theorem fit11 : fits (normal 11) = true := by decide +kernel
theorem fit12 : fits (normal 12) = true := by decide +kernel
theorem fit13 : fits (normal 13) = true := by decide +kernel
theorem fit14 : fits (normal 14) = true := by decide +kernel
theorem fit15 : fits (normal 15) = true := by decide +kernel
theorem scales : bigraded faceVars laterVars height layer 2 equations = true := by
  have h := scale_vars
  simp only [bigraded,graded,Bool.and_eq_true,List.all_nil,and_true] at h
  have he : ∀ n < 16, fits (normal n) = true := by
    intro n hn
    interval_cases n
    · exact fit0
    · exact fit1
    · exact fit2
    · exact fit3
    · exact fit4
    · exact fit5
    · exact fit6
    · exact fit7
    · exact fit8
    · exact fit9
    · exact fit10
    · exact fit11
    · exact fit12
    · exact fit13
    · exact fit14
    · exact fit15
  have ha : ∀ f ∈ equations, ∃ n < 16, f ∈ normal n := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    obtain ⟨n,hn,hm⟩ := List.mem_flatMap.mp hr
    exact ⟨n,List.mem_range.mp hn,List.mem_map_of_mem hm⟩
  simp only [fits,Bool.and_eq_true,List.all_eq_true] at he
  simp only [bigraded,graded,Bool.and_eq_true]
  refine ⟨⟨⟨⟨h.1.1, List.all_eq_true.mpr ?_⟩,h.1.2⟩,h.2⟩, List.all_eq_true.mpr ?_⟩
  · intro f hf
    obtain ⟨n,hn,hm⟩ := ha f hf
    exact (he n hn).1 f hm
  intro f hf
  obtain ⟨n,hn,hm⟩ := ha f hf
  exact (he n hn).2 f hm

theorem Model.equations (h : Model P Q t) :
    Zeroes (assign P Q t) NineSixteen.equations := by
  intro f hf
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  rw [(start _).expand,h.rows i r hi,mul_zero]

theorem read_rows (h : Zeroes σ equations) (hn : n < 16) :
    Satisfies σ (rows n) := by
  intro r hr
  have hm : r ∈ system := List.mem_flatMap.mpr ⟨n,List.mem_range.mpr hn,hr⟩
  have he := h _ (List.mem_map_of_mem (f := expand [] 1) hm)
  rwa [(start σ).expand,Nat.cast_one,one_mul] at he

open IsLocalRing

theorem Model.reduce [CharZero K] [IsAlgClosed K] (h : Model P Q t) :
    ∃ (O : ValuationSubring K) (_ : CharP (ResidueField O) 107)
      (ρ : ℕ → ResidueField O), Zeroes ρ NineSixteen.equations ∧
      (∃ i ∈ faceVars, value ρ i ≠ 0) ∧ ∃ i ∈ laterVars, value ρ i ≠ 0 := by
  apply h.equations.biproject (by decide) scales
  · refine ⟨tag 9 0 9,by decide +kernel,?_⟩
    rw [at_tag _ _ _ (by decide) (.inl rfl)]
    exact h.left.lead
  refine ⟨label 11,by decide +kernel,?_⟩
  unfold assign
  rw [value_label _ (by decide)]
  exact h.last

end J2.NineSixteen
