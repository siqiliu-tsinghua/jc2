module

public import J2.ThreeNinetyOne.Eleven.ShortEdgeRead

/-! # Reading the four coefficient tables on the actual fourth root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}

namespace Edge
open Tangent Check.Packed

variable {x : ℕ → ResidueField O}

variable [CharP (ResidueField O) 7] {b : Bound O r d x}

omit [CharP (ResidueField O) 7] in
theorem adjust {s : Tangent.Layer} (hh : Tangent.Tracks b.frame s a)
    (hr : Red O (a-c) 0) (ht : Red O (d*(a-c)) 0) : Tangent.Tracks b.frame s c := by
  obtain ⟨hu,y,hy,hv⟩ := hh
  exact ⟨by simpa using hu.sub hr,_,hy,by simpa [← mul_sub] using hv.sub ht⟩

theorem root (hs : Split O f r t) (b : Bound O r d x)
    (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r) :
    Match (Tangent.Tracks b.frame) 49 seed l.coeff := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i; rw [hl]
      simpa [trial,live,lift] using predict hs b 0
    let e := trial r i-l.coeff i
    let g := l+X^i*C e
    have hh : Match (Tangent.Tracks b.frame) (i+1) seed g.coeff := by
      intro j hj
      by_cases he : j = i
      · rw [he]
        have ht : g.coeff i = trial r i := by
          rw [show g = l+X^i*C e from rfl,coeff_add,coeff_X_pow_mul',ite_eq_left le_rfl,
            Nat.sub_self,coeff_C_zero]
          unfold e; ring
        rw [ht]; exact predict hs b i
      simpa [g,he] using ih j (by omega) (by omega)
    have hu := b.frame.rules.fourth hh i (Nat.lt_succ_self _)
    rw [pow4_eq] at hu
    obtain ⟨ha,hb⟩ := vanish (b:=b) (hu.sub (bounded hs b i)) (correct ⟨i,hi⟩)
    have hx : (g^4).coeff i-r.coeff i = 4*e := by
      unfold g
      rw [Joint.shift_four hl _ (by omega),
        he.coeff (show i < 55 by omega)]
      ring
    rw [hx] at ha hb
    rw [mul_left_comm] at hb
    have ht := Red.ofNat O 4
    exact adjust (b:=b) (predict hs b i) (ha.solve ht (char_ne 4 (by decide)) rfl (mul_zero _))
      (hb.solve ht (char_ne 4 (by decide)) rfl (mul_zero _))

theorem chosen (b : Bound O r d x) (hs : Split O f r t) (i j : ℕ) (hi : i < 7) :
    Tangent.Tracks b.frame (single i j) ((j:K)*data r i) := by
  have ha : array x (if i = 0 then 0 else i+3) = x i := by
    by_cases hz : i = 0
    · simp [hz,array]
    simp [hz,array,show ¬ i+3 ≤ 3 by omega]
  refine ⟨by simpa [single] using (Red.nat O j).mul (small hs hi),_,
    (Packs.axis _ (by split <;> omega : (if i = 0 then 0 else i+3) < 10)).scale j,?_⟩
  simp only [single,Tangent.Layer.ref,Int.cast_zero,zero_mul,add_zero,sub_zero,ha,Int.cast_natCast,
    mul_left_comm d]
  exact (Red.nat O j).mul (b.scaled i hi)

theorem read {s : Tangent.Layer} {p : ℕ → ℕ × ℕ}
    (hs : Split O f r t) (hh : Tangent.Tracks b.frame s a)
    (hz : zero (s - measure p i)) (hi : (p i).1 < 7) : Red O (d*a) (value x p i) := by
  have ht := (vanish (b:=b) (hh.sub (chosen b hs _ (p i).2 hi)) hz).2
  convert ht.add ((Red.nat O (p i).2).mul (b.scaled _ hi)) using 1
  · ring
  rw [zero_add,value]

structure Rows (O : ValuationSubring K) (l : K[X]) (d : K) (x : ℕ → ResidueField O) : Prop where
  up₂ : ∀ i < 10, Red O (d*high2 l.coeff i) (value x y₂ i)
  up₃ : ∀ i < 9, Red O (d*high3 l.coeff i) (value x y₃ i)
  low₂ : ∀ i < 10, Red O (d*(6*low2 l.coeff 1 0 0 (2+i))) (value x a₂ i)
  low₃ : ∀ i < 9, Red O (d*(2*low3 l.coeff 1 0 0 (3+i))) (value x a₃ i)

theorem rows (hs : Split O f r t) (b : Bound O r d x)
    (hl : l.coeff 0 = 1) (he : Agree 55 (l^4) r) : Rows O l d x := by
  have hh := root hs b hl he
  have hr := b.frame.rules
  constructor
  · exact fun i hi => read (b:=b) (i:=i) hs (hr.far2 hh i hi) (check_y₂ ⟨i,hi⟩)
      (by interval_cases i <;> decide)
  · exact fun i hi => read (b:=b) (i:=i) hs (hr.far3 hh i hi) (check_y₃ ⟨i,hi⟩)
      (by interval_cases i <;> decide)
  · intro i hi
    have hu := hr.mul (hr.num 6) (hr.second (by decide) hh (hr.num 1) (hr.num 0) (hr.num 0)
      (2+i) (by omega))
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using read (b:=b) (i:=i) hs hu (check_a₂ ⟨i,hi⟩)
      (by interval_cases i <;> decide)
  intro i hi
  have hu := hr.mul (hr.num 2) (hr.third (by decide) hh (hr.num 1) (hr.num 0) (hr.num 0)
    (3+i) (by omega))
  simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using read (b:=b) (i:=i) hs hu (check_a₃ ⟨i,hi⟩)
    (by interval_cases i <;> decide)

end Edge

end Short

end J2.ThreeNinetyOne.Eleven
