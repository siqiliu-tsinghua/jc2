module

public import J2.Twelve375.Edges

/-! # Outer amplitude and the two edge angles -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable [CharZero K] {t : Jet K} {d p q r : K}

theorem outer_angle
    (h₁ : -15*a+25*p = 0)
    (h₂ : -30*b+10*p*a+50*q = 0)
    (h₃ : -45*c-5*p*b+35*q*a = 0)
    (h₄ : -20*p*c+20*q*b = 0) (h₅ : -J+5*q*c = 0) :
    a = 5*p/3 ∧ b = (5*p^2+15*q)/9 ∧ c = (90*p*q-5*p^3)/81 ∧
    27*q^2-9*p^2*q+p^4 = 0 ∧ 243*J = 25*p^3*(15*q-2*p^2) := by
  have ha : a = 5*p/3 := by linear_combination -h₁/15
  rw [ha] at h₂ h₃
  have hb : b = (5*p^2+15*q)/9 := by linear_combination -h₂/30
  rw [hb] at h₃ h₄
  have hc : c = (90*p*q-5*p^3)/81 := by linear_combination -h₃/45
  rw [hc] at h₄ h₅
  have hv : 27*q^2-9*p^2*q+p^4 = 0 := by linear_combination 81*h₄/100
  exact ⟨ha,hb,hc,hv,by linear_combination 50*p*hv - 243*h₅⟩

theorem Scene.main_ne (h : Scene P Q t d J) : entry P 2 3 ≠ 0 := by
  obtain ⟨_,_,_,_,he⟩ := outer_angle h.outer1 h.outer2 h.outer3 h.outer4 h.outer5
  intro hz
  simp [hz,h.nz] at he

theorem normalize [IsAlgClosed K] (h : Input P Q f J z) :
    ∃ U V t, ∃ d J : K, Tidy U V t d J := by
  obtain ⟨u,g⟩ := h.family
  obtain ⟨_,_,_,_,ht,hm⟩ := g 1 one_ne_zero
  have hn : u ≠ 0 := by simpa [hm] using ht.main_ne
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by decide : 0 < 2)
  obtain ⟨_,_,_,_,hv,he⟩ := g a (by intro he; simp [he] at ha; exact hn ha.symm)
  rw [ha,inv_mul_cancel₀ hn] at he
  obtain ⟨_,_,_,hh⟩ := hv.tidy he
  exact ⟨_,_,_,_,_,hh⟩

theorem Tidy.outer (h : Tidy P Q t d J) :
    let v := entry P 4 0
    entry Q 2 7 = 5/3 ∧ entry Q 4 4 = (5+15*v)/9 ∧ entry Q 6 1 = (90*v-5)/81 ∧
      27*v^2-9*v+1 = 0 ∧ 243*J = 25*(15*v-2) := by
  simpa [h.main] using outer_angle h.outer1 h.outer2 h.outer3 h.outer4 h.outer5

theorem inner_angle {e u v w h g : K}
    (h₁ : 3*u-5*b = 0)
    (h₂ : 6*v-2*b*u-10*c = 0)
    (h₃ : 9*w+b*v-7*c*u-15*e = 0)
    (h₄ : 12*h+4*b*w-4*c*v-12*e*u = 0)
    (h₅ : 15*g-J+7*b*h-c*w-9*e*v = 0)
    (h₆ : 2*a*J+10*b*g+2*c*h-6*e*w = 0)
    (h₇ : a^3+b*a^2+c*a+e = 0)
    (h₈ : a^5+u*a^4+v*a^3+w*a^2+h*a+g = 0) :
    let s := -b-3*a
    let y := c+2*a*b+3*a^2
    243*J = -5*s*(7*s^4-60*s^2*y+135*y^2) ∧ y*(s^4-9*s^2*y+27*y^2) = 0 := by
  have hu : u = 5*b/3 := by linear_combination h₁/3
  have hv : v = (2*b*u+10*c)/6 := by linear_combination h₂/6
  have hw : w = (-b*v+7*c*u+15*e)/9 := by linear_combination h₃/9
  have hh : h = (-4*b*w+4*c*v+12*e*u)/12 := by linear_combination h₄/12
  have he : e = -(a^3+b*a^2+c*a) := by linear_combination h₇
  have hg : g = -(a^5+u*a^4+v*a^3+w*a^2+h*a) := by linear_combination h₈
  rw [hg,hh,hw,hv,hu,he] at h₅ h₆
  intro s y
  constructor
  · dsimp [s,y]
    linear_combination -243*h₅
  dsimp [s,y]
  linear_combination 243*(h₆+2*a*h₅)/10

theorem Scene.inner (h : Scene P Q t d J) :
    ∃ q r : K,
      entry P 2 5 = -r-3*t.a ∧ entry P 4 4 = q*r^2+2*t.a*r+3*t.a^2 ∧
      entry P 6 3 = -(t.a^3+r*t.a^2+q*r^2*t.a) ∧ q*(27*q^2-9*q+1) = 0 ∧
      243*J = -5*r^5*(7-60*q+135*q^2) := by
  let r := -entry P 2 5-3*t.a
  let y := entry P 4 4+2*t.a*entry P 2 5+3*t.a^2
  have hh := h.left.cubic
  obtain ⟨hj,hy⟩ := inner_angle h.inner1 h.inner2 h.inner3 h.inner4 h.inner5 h.inner6
    hh h.right.quintic
  change 243*J = -5*r*(7*r^4-60*r^2*y+135*y^2) at hj
  change y*(r^4-9*r^2*y+27*y^2) = 0 at hy
  have hn : r ≠ 0 := by intro hz; simp [hz,h.nz] at hj
  let q := y/r^2
  have he : y = q*r^2 := (div_mul_cancel₀ y (pow_ne_zero _ hn)).symm
  rw [he] at hj hy
  refine ⟨q,r,by dsimp [r];ring,?_,?_,?_,?_⟩
  · rw [← he]; dsimp [y,r]; ring
  · rw [← he]; dsimp [y,r]; linear_combination hh
  · apply mul_left_cancel₀ (pow_ne_zero 6 hn)
    linear_combination hy
  linear_combination hj

end J2.Twelve375
