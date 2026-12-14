module

public import J2.TwoFiftyFive.Nine.Crossover
public import J2.TwoFiftyFive.Nine.Focus

/-! # Transforming both Euler derivatives on the heavy half-slope -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)
variable {r s : ℤ} {B : K}

theorem focus_mul (hp : Bound cornerWt P r) (hq : Bound cornerWt Q s) :
    focus (r+s) (P*Q) = focus r P*focus s Q := hp.reindex_mul hq 0

theorem focus_pow (hp : Bound cornerWt P r) (n : ℕ) :
    focus (↑n*r) (P^n) = focus r P^n := hp.reindex_pow 0 n

theorem focus_radial (hp : Bound cornerWt P r) (n : ℤ) :
    focus r (radial n P) = side n (focus r P) := retaining hp n

theorem focus_y : focus 0 (y K) = x K := by
  rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],focus,reindex_term]
  norm_num [cornerWt,wt_inward]

theorem focus_x : focus (-2) (x K) = y K := by
  rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],focus,reindex_term]
  norm_num [cornerWt,wt_inward]

theorem focus_C (a : K) : focus 0 (C a) = C a := by
  rw [focus,reindex_C]; simp

theorem focus_euler (hp : Bound cornerWt P r) :
    focus r (y K*pderiv 1 P) = 2*side 0 (focus r P)-radial r (focus r P) := by
  have he : y K*pderiv 1 P = ((2:ℤ) : Plane K)*radial 0 P-weightedEuler cornerWt P := by
    norm_num [weightedEuler,cornerWt,radial]
  rw [he,map_sub,focus,reindex_int_mul,retaining hp,← hp.reindex_radial]
  norm_num [focus]

def press (n r : ℤ) (B : K) (P : Plane K) :=
  x K*((n:Plane K)*P)-(x K+C B)*(2*side 0 P-radial r P)

theorem press_law (hp : Bound cornerWt P r) (n : ℤ) (B : K) :
    Bound cornerWt (y K*shifted n B P) r ∧
      focus r (y K*shifted n B P) = press n r B (focus r P) := by
  have he : y K*shifted n B P = y K*((n:Plane K)*P)-(y K+C B)*(y K*pderiv 1 P) := by
    unfold shifted; ring
  have hy : Bound cornerWt (y K) 0 := (bound_y _ _).mono (by decide)
  have ht : Bound cornerWt ((n:Plane K)*P) r := by rw [← map_intCast (C : K →+* Plane K)]; exact hp.C_mul _
  have hu := (bound_y K cornerWt).mul (hp.partial 1)
  rw [add_sub_cancel] at hu
  have hh := focus_mul hy ht
  have hj := focus_mul (near B) hu
  rw [zero_add,focus_y] at hh
  rw [zero_add,map_add,focus_y,focus_C,focus_euler hp] at hj
  rw [he]
  refine ⟨((hy.mul ht).sub ((near B).mul hu)).mono (by omega),?_⟩
  rw [map_sub,hh,hj,press,focus,reindex_int_mul]

theorem pressure (hp : Bound cornerWt P (-18)) (hq : Bound cornerWt Q (-27)) (B : K) :
    focus (-45) (y K*(shifted 4 B P*radial 15 Q-radial 10 P*shifted 6 B Q)) =
      press 4 (-18) B (focus (-18) P)*side 15 (focus (-27) Q)-
      side 10 (focus (-18) P)*press 6 (-27) B (focus (-27) Q) := by
  obtain ⟨ha,hb⟩ := press_law hp 4 B
  obtain ⟨hc,hd⟩ := press_law hq 6 B
  rw [mul_sub,← mul_assoc,mul_left_comm (y K) (radial _ _),map_sub,show (-45:ℤ) = -18+ -27 by decide,
    focus_mul ha (hq.radial _),focus_mul (hp.radial _) hc,hb,hd,focus_radial hp,focus_radial hq]

theorem focus_delta (D : Polynomial K) :
    Bound cornerWt (delta D) 0 ∧ x K^2 ∣ focus 0 (delta D)-1 := by
  have h := secondary D
  constructor
  · rw [← sub_add_cancel (delta D) 1]
    exact (h.mono (by decide)).add (TwoTen.Ten.unit_bound _ _)
  have he := h.reindex_raise (i := 0) (by decide : (-2:ℤ) ≤ 0)
  rw [map_sub,← map_one (C : K →+* Plane K),reindex_C] at he
  simp only [map_one,Int.toNat_zero,pow_zero,mul_one] at he
  exact ⟨_,he⟩

theorem focus_rhs (D : Polynomial K) (B J : K) :
    focus (-45) (y K*(C J*(y K+C B)^9*(x K^22*delta D))) =
      C J*(x K+C B)^9*(y K^22*focus 0 (delta D)) := by
  have hx : Bound cornerWt (x K) (-2) := bound_x _ _
  have hy : Bound cornerWt (y K) (-1) := bound_y _ _
  have hd := (focus_delta D).1
  have hh := focus_mul hy ((((near B).pow 9).C_mul J).mul ((hx.pow 22).mul hd))
  rw [focus_mul (((near B).pow 9).C_mul J) ((hx.pow 22).mul hd),
    focus_mul (hx.pow 22) hd,focus_pow hx,focus_x] at hh
  have ht : focus (-1) (y K) = 1 := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],focus,reindex_term]
    norm_num [cornerWt,wt_inward]
  have hl : focus (↑(9:ℕ)*0) (C J*(y K+C B)^9) = C J*(x K+C B)^9 := by
    have hu := focus_pow (near B) 9
    rw [map_add,focus_y,focus_C] at hu
    rw [← hu,focus,reindex_C_mul]
  rw [hl,ht,one_mul] at hh
  exact hh

def wr (P Q : Plane K) := 2*P*pderiv 1 Q-3*pderiv 1 P*Q

def correction (P Q : Plane K) := side 10 P*pderiv 0 Q-pderiv 0 P*side 15 Q

def output (B : K) (P Q : Plane K) :=
  -(C B+3*x K)*y K*wr P Q+(C B+x K)*x K*correction P Q

theorem press_eq (B : K) (P Q : Plane K) :
    press 4 (-18) B P*side 15 Q-side 10 P*press 6 (-27) B Q = output B P Q := by
  norm_num [press,output,wr,correction,side,radial]
  ring

def layer (e : ℕ) (B : K) (T : Plane K) :=
  focus (-↑(9*e:ℕ)) (center B (cross (↑(5*e:ℕ)) T))

theorem source [CharZero K] (ht : ExchangeData 2 P T a D) (hu : ExchangeData 3 Q U a D)
    (hj : localJac 4 6 T U = C J*x K^9*vertical D) :
    output (a^2) (layer 2 (a^2) T) (layer 3 (a^2) U) =
      C J*(x K+C (a^2))^9*(y K^22*focus 0 (delta D)) := by
  have he := pressure ht.reflected hu.reflected (a^2)
  have hh := crossover ht.box.right hu.box.right ht.dm ht.dd hj (a^2)
  dsimp only at hh
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at he
  rw [hh,focus_rhs,press_eq] at he
  exact he.symm

end J2.TwoFiftyFive.Nine
