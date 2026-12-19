module

public import J2.ThreeEightyFour.TwelveNormalize

/-! # Remainders of degree at most two modulo a monic cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

structure Trio (S : Type*) where
  lo : S
  mid : S
  hi : S

namespace Trio

section
variable {S : Type*} [Add S] [Sub S] [Mul S]

def plus (p q : Trio S) : Trio S := ⟨p.lo+q.lo,p.mid+q.mid,p.hi+q.hi⟩
def minus (p q : Trio S) : Trio S := ⟨p.lo-q.lo,p.mid-q.mid,p.hi-q.hi⟩
def scale (x : S) (p : Trio S) : Trio S := ⟨x*p.lo,x*p.mid,x*p.hi⟩

def prod (a b d : S) (p q : Trio S) : Trio S :=
  let c₃ := p.hi*q.mid+p.mid*q.hi
  let c₄ := p.hi*q.hi
  ⟨p.lo*q.lo-d*c₃+a*d*c₄,
   p.lo*q.mid+p.mid*q.lo-b*c₃+(a*b-d)*c₄,
   p.lo*q.hi+p.mid*q.mid+p.hi*q.lo-a*c₃+(a*a-b)*c₄⟩

def det (p q r : Trio S) : S :=
  p.lo*(q.mid*r.hi-q.hi*r.mid)-p.mid*(q.lo*r.hi-q.hi*r.lo)+p.hi*(q.lo*r.mid-q.mid*r.lo)

end

variable {p q r : Trio K}

def poly (p : Trio K) : K[X] := C p.hi*X^2+C p.mid*X+C p.lo

def Active (p : Trio K) := p.lo ≠ 0 ∨ p.mid ≠ 0 ∨ p.hi ≠ 0

theorem obtain_trio (hd : B.natDegree ≤ 2) (hn : B ≠ 0) :
    ∃ p : Trio K, B = p.poly ∧ p.Active := by
  let p : Trio K := ⟨B.coeff 0,B.coeff 1,B.coeff 2⟩
  have he : B = p.poly := by
    conv_lhs => rw [B.as_sum_range_C_mul_X_pow' (by omega : B.natDegree < 3)]
    simp [Finset.sum_range_succ,p,poly]
    ring
  refine ⟨p,he,?_⟩
  unfold Active
  by_contra! hz
  exact hn (he.trans (by simp [poly,hz.1,hz.2.1,hz.2.2]))

theorem poly_plus (p q : Trio K) : (plus p q).poly = p.poly + q.poly := by
  simp only [poly,plus,map_add]
  ring

theorem poly_minus (p q : Trio K) : (minus p q).poly = p.poly - q.poly := by
  simp only [poly,minus,map_sub]
  ring

theorem poly_scale (x : K) (p : Trio K) : (scale x p).poly = C x*p.poly := by
  simp only [poly,scale,map_mul]
  ring

theorem prod_dvd (a b d : K) (p q : Trio K) :
    cubic a b d ∣ p.poly*q.poly-(prod a b d p q).poly := by
  refine ⟨C (p.hi*q.hi)*X+C (p.hi*q.mid+p.mid*q.hi-a*p.hi*q.hi),?_⟩
  simp only [poly,cubic,prod,map_add,map_mul,map_sub]
  ring

def Red (a b d : K) (F : K[X]) (p : Trio K) := cubic a b d ∣ F-p.poly

variable {F G : K[X]}

theorem exact_red (a b d : K) (he : F = p.poly) : Red a b d F p := by
  rw [Red,he,sub_self]
  exact dvd_zero _

theorem Red.plus (h : Red a b d F p) (k : Red a b d G q) :
    Red a b d (F+G) (p.plus q) := by
  rw [Red,poly_plus,add_sub_add_comm]
  exact dvd_add h k

theorem Red.minus (h : Red a b d F p) (k : Red a b d G q) :
    Red a b d (F-G) (p.minus q) := by
  rw [Red,poly_minus,sub_sub_sub_comm]
  exact dvd_sub h k

theorem Red.scale (h : Red a b d F p) (x : K) :
    Red a b d (C x*F) (p.scale x) := by
  rw [Red,poly_scale,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem Red.mul (h : Red a b d F p) (k : Red a b d G q) :
    Red a b d (F*G) (prod a b d p q) := by
  unfold Red
  rw [show F*G-(prod a b d p q).poly =
    (F-p.poly)*G+p.poly*(G-q.poly)+(p.poly*q.poly-(prod a b d p q).poly) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _))
    (prod_dvd a b d p q)

theorem Red.zero (h : Red a b d F p) (hd : cubic a b d ∣ F) :
    p.lo = 0 ∧ p.mid = 0 ∧ p.hi = 0 := by
  have hp : cubic a b d ∣ p.poly := by simpa using dvd_sub hd h
  have hz : p.poly = 0 := by
    by_contra hn
    have hdeg := natDegree_le_of_dvd hp hn
    have hc : (cubic a b d).coeff 3 = 1 := by
      simp [cubic,coeff_C_mul,coeff_X_pow]
    have hl : 3 ≤ (cubic a b d).natDegree := le_natDegree_of_ne_zero (hc ▸ one_ne_zero)
    have hu : p.poly.natDegree ≤ 2 := by
      unfold poly
      compute_degree
    omega
  have h₀ := congrArg (fun p => coeff p 0) hz
  have h₁ := congrArg (fun p => coeff p 1) hz
  have h₂ := congrArg (fun p => coeff p 2) hz
  simpa [poly,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] using And.intro h₀ (And.intro h₁ h₂)

def action (p q r t : Trio K) := ((p.scale t.lo).plus (q.scale t.mid)).plus (r.scale t.hi)

theorem action_det {t : Trio K} (ht : t.Active)
    (hz : (action p q r t).lo = 0 ∧ (action p q r t).mid = 0 ∧ (action p q r t).hi = 0) :
    det p q r = 0 := by
  simp only [action,plus,scale] at hz
  obtain ⟨h₀,h₁,h₂⟩ := hz
  unfold det
  rcases ht with h|h|h
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (q.mid*r.hi-q.hi*r.mid)*h₀ +
      (q.hi*r.lo-q.lo*r.hi)*h₁ +
      (q.lo*r.mid-q.mid*r.lo)*h₂
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (r.mid*p.hi-r.hi*p.mid)*h₀ +
      (r.hi*p.lo-r.lo*p.hi)*h₁ +
      (r.lo*p.mid-r.mid*p.lo)*h₂
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (p.mid*q.hi-p.hi*q.mid)*h₀ +
      (p.hi*q.lo-p.lo*q.hi)*h₁ +
      (p.lo*q.mid-p.mid*q.lo)*h₂

end Trio

end J2.ThreeEightyFour.Twelve
