module

public import J2.Check.Horner

/-! # Dense univariate Bézout certificates in positive characteristic -/

@[expose] public section
noncomputable section
namespace J2.Check.Horner

def plus : List ℤ → List ℤ → List ℤ
  | [], g => g
  | a::f, [] => a::f
  | a::f, b::g => (a+b)::plus f g

def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::f, g => plus (g.map (a*·)) (0::product f g)

/-- Verify a pair of Bézout multipliers for two univariate polynomials.
All coefficients are listed in increasing order of degree. -/
def unitPair (p : ℕ) (f g u v : List ℤ) : Bool :=
  (plus [-1] (plus (product f u) (product g v))).all fun z => z % (p:ℤ) == 0

variable {K : Type*} [Field K] {x : K} {p : ℕ} {f g u v : List ℤ}

theorem val_plus (x : K) (f g : List ℤ) :
    val x (plus f g) = val x f+val x g := by
  induction f generalizing g with
  | nil => rw [plus,val,zero_add]
  | cons a f ih =>
    cases g with
    | nil => simp [plus,val]
    | cons b g => simp only [plus,val,Int.cast_add,ih]; ring

theorem val_scale (x : K) (a : ℤ) (g : List ℤ) :
    val x (g.map (a*·)) = a*val x g := by
  induction g with
  | nil => simp [val]
  | cons b g ih => simp only [List.map_cons,val,Int.cast_mul,ih]; ring

theorem val_product (x : K) (f g : List ℤ) :
    val x (product f g) = val x f*val x g := by
  induction f with
  | nil => rw [product,val,zero_mul]
  | cons a f ih => simp only [product,val_plus,val_scale,val,Int.cast_zero,ih]; ring

theorem val_zero [CharP K p] (x : K) (h : (f.all fun z => z % (p:ℤ) == 0) = true) :
    val x f = 0 := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨b,rfl⟩ := Int.dvd_of_emod_eq_zero h.1
    rw [val,Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero _ p,ih h.2,
      zero_mul,mul_zero,add_zero]

theorem exclude [CharP K p] (h : unitPair p f g u v = true)
    (hf : val x f = 0) (hg : val x g = 0) : False := by
  have he := val_zero (p := p) x h
  rw [val_plus,val_plus,val_product,val_product,hf,hg] at he
  simp [val] at he

end J2.Check.Horner
