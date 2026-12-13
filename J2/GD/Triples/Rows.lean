module

public import J2.GD.Triples.Law

/-! # Seven coefficient equations for a clock with three triple roots -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

variable {K : Type*} [Field K]
  {a b c h i j u v w r : K} {A : Polynomial K}

def cubic (a b c : K) : Polynomial K := X^3 + C a*X^2 + C b*X + C c

theorem as_cubic (ha : A.Monic) (hd : A.natDegree = 3) :
    ∃ a b c, A = cubic a b c := by
  refine ⟨A.coeff 2,A.coeff 1,A.coeff 0,?_⟩
  have h₃ := ha.coeff_natDegree
  rw [hd] at h₃
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow]
  rw [hd]
  simp only [cubic,Finset.sum_range_succ,Finset.sum_range_zero,h₃,map_one]
  ring

theorem cubic_coeff (a b c : K) (n : ℕ) :
    (cubic a b c).coeff n = (if n = 3 then 1 else 0) +
      (if n = 2 then a else 0) + (if n = 1 then b else 0) + (if n = 0 then c else 0) := by
  simp [cubic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,eq_comm]

set_option maxHeartbeats 3000000 in
theorem rows (hr : Relation (cubic u v w) (cubic h i j) (cubic a b c) r) :
    -5*u+h+4*a = 0 ∧
    -10*v-4*u*h-u*a+2*i+5*h*a+8*b = 0 ∧
    -15*w-9*v*h-6*v*a-3*u*i+3*u*b+3*j+6*i*a+9*h*b+12*c = 0 ∧
    -14*w*h-11*w*a-8*v*i-5*v*h*a-2*v*b-2*u*j+u*i*a+4*u*h*b+7*u*c+7*j*a+10*i*b+13*h*c = 0 ∧
    -13*w*i-10*w*h*a-7*w*b-7*v*j-4*v*i*a-v*h*b+2*v*c+2*u*j*a+5*u*i*b+8*u*h*c+11*j*b+14*i*c = 0 ∧
    -12*w*j-9*w*i*a-6*w*h*b-3*w*c-3*v*j*a+3*v*h*c+6*u*j*b+9*u*i*c+15*j*c = 0 ∧
    -8*w*j*a-5*w*i*b-2*w*h*c+v*j*b+4*v*i*c+10*u*j*c = 0 := by
  have he : 5 * (derivative (cubic u v w) * cubic h i j * cubic a b c) -
      cubic u v w * derivative (cubic h i j) * cubic a b c -
      4 * (cubic u v w * cubic h i j * derivative (cubic a b c)) = C r := by
    unfold Relation at hr
    linear_combination hr
  have h7 := congrArg (fun f => coeff f 7) he
  have h6 := congrArg (fun f => coeff f 6) he
  have h5 := congrArg (fun f => coeff f 5) he
  have h4 := congrArg (fun f => coeff f 4) he
  have h3 := congrArg (fun f => coeff f 3) he
  have h2 := congrArg (fun f => coeff f 2) he
  have h1 := congrArg (fun f => coeff f 1) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_product,coeff_derivative,coeff_C,cubic_coeff,
    Finset.sum_range_succ,Finset.sum_range_zero] at h7 h6 h5 h4 h3 h2 h1
  norm_num at h7 h6 h5 h4 h3 h2 h1
  exact ⟨by linear_combination h7,
    by linear_combination h6,
    by linear_combination h5,
    by linear_combination h4,
    by linear_combination h3,
    by linear_combination h2,
    by linear_combination h1⟩

variable [CharZero K] {d : K}

theorem different (hr : Relation (cubic u v w) (cubic h i j) (cubic a b c) r)
    (hn : r ≠ 0) : u ≠ a := by
  rintro rfl
  obtain ⟨h7,h6,h5,h4,_,h2,_⟩ := rows hr
  have : h = u := by linear_combination h7
  subst h
  have : i = 5*v-4*b := by linear_combination h6/2
  subst i
  have : j = 5*w-4*c := by linear_combination h5/3
  subst j
  have : v = b := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    (show (v-b)^2 = 0 by linear_combination -h4/40))
  subst v
  have : w = c := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    (show (w-c)^2 = 0 by linear_combination -h2/60))
  subst w
  rw [show 5*b-4*b = b by ring,show 5*c-4*c = c by ring] at hr
  exact hn (C_injective (by rw [map_zero]; unfold Relation at hr; linear_combination -hr))

structure Shape (a b c d : K) : Prop where
  quartic : 320*a^4 + 320*a^3 + 160*a^2 + 64*a + 11 = 0
  second : 2*b = 14*a^2 + 4*a - 1
  third : 10*c = 70*a^3 + 60*a^2 + 25*a + 4
  offset : 2*d = 6*a^2 - 1

set_option maxHeartbeats 800000 in
theorem shape (hr : Relation (cubic (a-1) b (c-d)) (cubic h i j) (cubic a b c) r) :
    Shape a b c d := by
  obtain ⟨h7,h6,h5,h4,h3,h2,h1⟩ := rows hr
  have : h = a-5 := by linear_combination h7
  subst h
  have : i = b+10 := by linear_combination h6/2
  subst i
  have : j = c-5*d-10*a-10 := by linear_combination h5/3
  subst j
  have hb : b = (2*a^2+4*a+4*d+1)/2 := by linear_combination h4/40
  have hc : c = (10*a^3+30*a^2+20*a*d+35*a+10*d+9)/10 := by
    rw [hb] at h3
    linear_combination h3/50
  rw [hb,hc] at h2 h1
  have hd : d = (6*a^2-1)/2 := by linear_combination ((4*a-8)*h2/6-h1)/42
  rw [hd] at h2
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -h2/3
  · linear_combination 2*hb+4*hd
  · linear_combination 10*hc+(20*a+10)*hd
  · linear_combination 2*hd

end J2.GD.Triples
