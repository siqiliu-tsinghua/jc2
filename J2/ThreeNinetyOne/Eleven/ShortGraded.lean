module

public import J2.ThreeNinetyOne.Eleven.ShortZoom

/-! # Homogeneous dilation of the low columns and the missing mean -/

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
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

/-- Dilation acts on entry i by the i-th power of the scale. -/
def Weight (O : ValuationSubring K) (ε : K) (i : ℕ) (a : K) (A : ResidueField O) :=
  Red O (ε^i*a) A

def Graded (O : ValuationSubring K) (ε : K) (n : ℕ)
    (ρ : ℕ → K) (σ : ℕ → ResidueField O) :=
  ∀ i < n, Weight O ε i (ρ i) (σ i)

variable {ρ τ : ℕ → K} {σ φ : ℕ → ResidueField O}

namespace Weight

theorem red (h : Weight O ε i a A) : Red O (ε^i*a) A := h

theorem plain (ha : Red O a A) : Weight O ε 0 a A := by
  simpa [Weight] using ha

theorem nat (i : ℕ) : Weight O ε 0 i i := plain (Red.nat O i)

theorem zero (O : ValuationSubring K) (ε : K) (i : ℕ) :
    Weight O ε i ((0:ℕ):K) ((0:ℕ):ResidueField O) := by
  simpa [Weight] using Red.zero O

theorem add (ha : Weight O ε i a A) (hb : Weight O ε i b B) : Weight O ε i (a+b) (A+B) := by
  rw [Weight,mul_add]
  exact ha.red.add hb.red

theorem sub (ha : Weight O ε i a A) (hb : Weight O ε i b B) : Weight O ε i (a-b) (A-B) := by
  rw [Weight,mul_sub]
  exact ha.red.sub hb.red

theorem times (ha : Weight O ε i a A) (hb : Weight O ε j b B) (he : i+j=k) :
    Weight O ε k (a*b) (A*B) := by
  rw [Weight,← he,pow_add,mul_mul_mul_comm]
  exact ha.red.mul hb.red

theorem mul (ha : Weight O ε 0 a A) (hb : Weight O ε i b B) : Weight O ε i (a*b) (A*B) :=
  ha.times hb (zero_add _)

theorem carry (ha : Weight O ε j a A) (hr : Graded O ε n ρ σ) (hi : i < n) :
    Weight O ε i (a*back j ρ i) (A*back j σ i) := by
  unfold back
  split
  · exact ha.times (hr _ (by omega)) (by omega)
  simpa [Weight] using Red.zero O

theorem sum (h : ∀ j < n, Weight O ε i (ρ j) (σ j)) :
    Weight O ε i (acc ρ n) (acc σ n) := by
  induction n with
  | zero => exact zero O ε i
  | succ n ih => exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

end Weight

namespace Graded
open Weight

theorem root (hw : RedPoly O (Good.dilate ε w) W) : Graded O ε n w.coeff W.coeff := by
  intro i _
  simpa only [Weight,coeff_dilate,mul_comm] using hw.coeff i

theorem times (hr : Graded O ε n ρ σ) (ht : Graded O ε n τ φ) :
    Graded O ε n (conv ρ τ) (conv σ φ) := by
  intro i hi
  apply Weight.sum
  intro j hj
  simp only [atIndex_eq]
  exact (hr j (by omega)).times (ht (i-j) (by omega)) (by omega)

theorem shift (hr : Graded O ε n ρ σ) (k : ℕ) (hv : Weight O ε 1 v V) :
    Graded O ε n (move k 1 v ρ) (move k 1 V σ) := by
  intro i hi
  exact ((((nat _).sub (nat 48)).mul (plain (Red.one O))).mul (hr i hi)).add
    ((((nat _).sub (nat 56)).mul hv).carry hr hi)

theorem cut (hr : Graded O ε n ρ σ) (ht : Graded O ε n τ φ)
    (m k : ℕ) (hj : j < n) : Graded O ε n (peel ρ m k j τ) (peel σ m k j φ) := by
  intro i hi
  exact ((nat _).mul (ht i hi)).sub
    (((ht j hj).times ((nat _).sub (nat _)) (add_zero _)).carry hr hi)

theorem second (hr : Graded O ε n ρ σ) (hn : 1 < n)
    (hv : Weight O ε 1 v V) (hz : Weight O ε 2 z Z) :
    Graded O ε n (low2 ρ 1 v z) (low2 σ 1 V Z) := by
  apply hr.cut _ 7 37 hn
  apply hr.cut _ 7 37 (by omega : 0 < n)
  intro i hi
  exact ((((nat 2).mul hz).times ((nat i).sub (nat 7)) (add_zero _)).carry hr hi).sub
    (((hr.shift 1 hv).shift 0 hv) i hi)

theorem third (hr : Graded O ε n ρ σ) (hn : 2 < n)
    (hv : Weight O ε 1 v V) (hz : Weight O ε 2 z Z) :
    Graded O ε n (low3 ρ 1 v z) (low3 σ 1 V Z) := by
  apply hr.cut _ 6 31 hn
  apply hr.cut _ 6 31 (by omega : 1 < n)
  apply hr.cut _ 6 31 (by omega : 0 < n)
  have ht := (hr.shift 1 hv).shift 0 hv
  intro i hi
  exact (nat 6).mul (((((ht.shift 0 hv i hi).sub
    (((nat 5).mul (plain (Red.one O))).mul (ht i hi))).sub
    (((nat 4).mul hv).carry ht hi)).sub
    ((((nat 12).mul (plain (Red.one O))).mul hz).carry hr hi)).sub
    (((((nat 24).mul hv).times hz (show 1+2=3 by decide)).times
      ((nat _).sub (nat _)) (add_zero _)).carry hr hi))

theorem recursion (hr : Graded O ε n ρ σ) (hv : Weight O ε 1 v V) (k : ℕ) :
    Graded O ε n (meanAux ρ 1 v k) (meanAux σ 1 V k) := by
  induction k with
  | zero => exact fun i _ => Weight.zero O ε i
  | succ k ih =>
    intro i hi
    rw [meanAux,meanAux]
    refine ((Weight.zero O ε i).sub (hr.shift 1 hv i hi)).sub (Weight.sum ?_)
    intro j hj
    simp only [atIndex_eq]
    exact (hr (i-j) (by omega)).times (ih j (by omega)) (by omega)

theorem mean (hr : Graded O ε 6 ρ σ) (hv : Weight O ε 1 v V) (hz : Weight O ε 2 z Z) :
    Weight O ε 5 (meanSlot ρ 1 v z) (meanSlot σ 1 V Z) := by
  have ht := hr.recursion hv 6
  have hf : Graded O ε 6
      (fun i => conv (meanAux ρ 1 v 6) (meanAux ρ 1 v 6) i - (if i = 2 then z else ((0:ℕ):K)))
      (fun i => conv (meanAux σ 1 V 6) (meanAux σ 1 V 6) i -
        (if i = 2 then Z else ((0:ℕ):ResidueField O))) := by
    intro i hi
    refine (ht.times ht i hi).sub ?_
    split
    · subst i
      exact hz
    exact Weight.zero _ _ _
  unfold meanSlot
  apply (ht.times ((hf.times hf).times hf)).times _ 5 (by decide)
  exact fun i hi => (hf i hi).sub ((nat i).mul (hf i hi))

end Graded

end Short

end J2.ThreeNinetyOne.Eleven
