module

public import J2.ThreeNinetyOne.Eleven.ShortEdge

/-! # Lifting the first variation of the degree seven factor -/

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

def data (r : K[X]) (i : ℕ) := if i = 0 then (7:K) else r.coeff i/4

def array (x : ℕ → K) (i : ℕ) := if i = 0 then x 0 else if i ≤ 3 then 0 else x (i-3)

def value (x : ℕ → K) (f : ℕ → ℕ × ℕ) (i : ℕ) := (f i).2*x (f i).1

structure Bound (O : ValuationSubring K) (r : K[X]) (d : K) (x : ℕ → ResidueField O) : Prop where
  scaled : ∀ i < 7, Red O (d*data r i) (x i)

theorem Bound.frame (b : Bound O r d x) : Tangent.Frame O 0 0 d 10 (array x) := by
  refine ⟨by decide,Red.zero O,Red.zero O,b.scaled 0 (by decide),?_,?_,?_⟩ <;>
    simpa [array] using Red.zero O

variable [CharP (ResidueField O) 7]

theorem small (hs : Split O f r t) (hi : i < 7) : Red O (data r i) 0 := by
  by_cases hz : i = 0
  · subst i; simpa [data,show (7:ResidueField O) = 0 from CharP.cast_eq_zero _ 7] using Red.ofNat O 7
  have hr := hs.small.coeff i
  rw [Good.linear,map_one,one_mul,add_pow_char _ _ 7,one_pow,coeff_add,coeff_one,coeff_X_pow,
    ite_eq_right (by omega),ite_eq_right (by omega),zero_add] at hr
  rw [data,ite_eq_right hz,div_eq_mul_inv]
  simpa using hr.mul ((Red.ofNat O 4).inv (char_ne 4 (by decide)))

variable {s : Tangent.Layer} {b : Bound O r d x}

theorem vanish (hr : Tangent.Tracks b.frame s a) (hz : zero s) :
    Red O a 0 ∧ Red O (d*a) 0 := by
  obtain ⟨h,y,hy,ht⟩ := hr
  have h₀ : (s.c:ResidueField O) = 0 :=
    (CharP.intCast_eq_zero_iff _ 7 _).mpr hz.1.1
  refine ⟨h₀ ▸ h,?_⟩
  have hu := hy.add ((Packs.axis (array x) (by decide : 0 < 10)).scale (s.c/7))
  have he : y+((s.c/7:ℤ):ResidueField O)*array x 0 = 0 := by
    rw [← hu.read hz.1.2.2.2.2]
    apply Finset.sum_eq_zero
    intro j hj
    have hv : (digit s.finalRow j:ResidueField O) = 0 :=
      (CharP.cast_eq_zero_iff _ 7 _).mpr (Nat.dvd_of_mod_eq_zero (hz.2 ⟨j,Finset.mem_range.mp hj⟩))
    exact mul_eq_zero_of_left hv _
  have hm := ht.add (b.frame.tail hz.1)
  rwa [he,← mul_add,sub_add_cancel] at hm

theorem bounded (hs : Split O f r t) (b : Bound O r d x) (i : ℕ) :
    Tangent.Tracks b.frame (target i) (r.coeff i) := by
  rw [target]
  split
  next h =>
    rcases h with rfl|rfl
    · rw [hs.one]; simpa using b.frame.num 1
    rw [hs.top]; simpa using b.frame.num 1
  next h =>
    split
    next hi =>
      have hr := small hs hi
      have ht := b.scaled i hi
      rw [data,ite_eq_right (by omega)] at hr ht
      have hn := (Red.ofNat O 4).ne (char_ne 4 (by decide))
      refine ⟨?_,_,(Packs.axis (array x) (by omega : i+3 < 10)).scale 4,?_⟩
      · simpa only [mul_div_cancel₀ _ hn,mul_zero,Int.cast_zero] using (Red.ofNat O 4).mul hr
      have hl := (Red.ofNat O 4).mul ht
      simp only [Tangent.Layer.ref,Int.cast_zero,zero_mul,add_zero,sub_zero,array,
        Nat.add_sub_cancel,ite_eq_right (show ¬ i+3 = 0 by omega),
        ite_eq_right (show ¬ i+3 ≤ 3 by omega),Int.cast_ofNat]
      rwa [mul_left_comm,mul_div_cancel₀ _ hn] at hl
    next hi =>
      rw [coeff_eq_zero_of_natDegree_lt (hs.degree.trans_lt (by omega))]
      simpa using b.frame.num 0

def trial (r : K[X]) (i : ℕ) := (lift i:K)+(if live i then data r (i%7) else 0)

theorem predict (hs : Split O f r t) (b : Bound O r d x) (i : ℕ) :
    Tangent.Tracks b.frame (seed i) (trial r i) := by
  have hi := Nat.mod_lt i (by decide : 0 < 7)
  have hr := small hs hi
  have ht := b.scaled _ hi
  rw [trial,seed]
  split
  next hh =>
    refine ⟨by simpa using (Red.nat O (lift i)).add hr,_,Packs.axis _ (by omega : i%7+3 < 10),?_⟩
    simpa [Tangent.Layer.ref,array,show ¬ i%7+3 ≤ 3 from by unfold live at hh; omega] using ht
  refine ⟨by simpa using Red.nat O (lift i),_,Packs.zero _ _,?_⟩
  simpa [Tangent.Layer.ref] using Red.zero O

end Edge

end Short

end J2.ThreeNinetyOne.Eleven
