module

public import J2.Check.HornerPair
public import J2.Good.Horner

/-! # Univariate substitutions and lifting equality at a simple root -/

@[expose] public section
noncomputable section
namespace J2.Check.Horner
open Good IsLocalRing

variable {K : Type*} [Field K] {x y : K} {p : ℕ} {f g u v : List ℤ}

def compose (g : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a::l => plus [a] (product g (compose g l))

theorem val_compose (x : K) (g f : List ℤ) :
    val x (compose g f) = val (val x g) f := by
  induction f with
  | nil => rfl
  | cons a l ih => simp only [compose,val_plus,val_product,ih,val,mul_zero,add_zero]

def power (f : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => product f (power f n)

theorem val_power (x : K) (f : List ℤ) (n : ℕ) :
    val x (power f n) = val x f ^ n := by
  induction n with
  | zero => simp [power,val]
  | succ n ih => rw [power,val_product,ih,pow_succ']

def congruent (p : ℕ) (f g u v : List ℤ) : Bool :=
  (plus (plus f (g.map (-1*·))) (product u v)).all fun z => z % (p:ℤ) == 0

theorem equal_at_root [CharP K p] (he : congruent p f g u v = true) (hu : val x u = 0) :
    val x f = val x g := by
  have hh := val_zero (p := p) x he
  rw [val_plus,val_plus,val_scale,val_product,hu] at hh
  norm_num at hh
  linear_combination hh

def alternating : List ℤ → List ℤ
  | [] => []
  | a::l => a::(alternating l).map (-1*·)

theorem val_alternating (x : K) (f : List ℤ) :
    val x (alternating f) = val (-x) f := by
  induction f with
  | nil => rfl
  | cons a l ih =>
    rw [alternating,val,val_scale,ih,val]
    push_cast
    ring

def differential : List ℤ → List ℤ
  | [] => []
  | _::l => plus l (0::differential l)

def slope (x y : K) : List ℤ → K
  | [] => 0
  | _::l => val x l + y*slope x y l

theorem slope_eq (x y : K) (f : List ℤ) :
    (x-y)*slope x y f = val x f - val y f := by
  induction f with
  | nil => simp [slope,val]
  | cons a l ih =>
    rw [slope,val,val]
    linear_combination y*ih

theorem slope_red {A : ValuationSubring K} {z : ResidueField A}
    (hx : Red A x z) (hy : Red A y z) (f : List ℤ) :
    Red A (slope x y f) (val z (differential f)) := by
  induction f with
  | nil => exact Red.zero A
  | cons a l ih =>
    rw [slope,differential,val_plus,val,Int.cast_zero,zero_add]
    exact (red hx l).add (hy.mul ih)

theorem lift_simple {A : ValuationSubring K} {z : ResidueField A}
    (hx : Red A x z) (hy : Red A y z) (hf : val x f = 0) (hg : val y f = 0)
    (hn : val z (differential f) ≠ 0) : x = y := by
  have he := slope_eq x y f
  rw [hf,hg,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ((slope_red hx hy f).ne hn))

end J2.Check.Horner
