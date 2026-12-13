module

public import J2.TwoHundred.Seven.Orbit
public import J2.Exchange.Strips

/-! # Three highest rows of the cubic source after the first exchange -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open MvPolynomial Exchange

variable {K : Type*} [Field K] {g : Polynomial K} {a J κ : K} {P Q : Plane K}

def source (κ : K) : Plane K :=
  x K^0 * vertical (Polynomial.C κ*Polynomial.X^16) +
    x K^2 * vertical (Polynomial.C (3*κ)*Polynomial.X^15)

theorem leading_cubic (hm : g.Monic) (hd : g.natDegree = 3) :
    Bound outer (move (vertical g)) 9 ∧
      ∃ W : Plane K, angle 9 (move (vertical g)) = (x K^2+y K)^3+x K^3*W := by
  let H := C (g.coeff 2)*(y K+x K)^2+C (g.coeff 1)*(y K+x K)+C (g.eval 0)
  have he : move (vertical g) = (y K+x K)^3+H := by
    conv_lhs => rw [cubic_form hm hd]
    simp only [cubic,map_add,map_mul,map_pow,vertical_C,vertical_X,move,subst_C,subst_y,H,add_assoc]
  have hx : Bound outer (x K) 3 := bound_x _ _
  have hy : Bound outer (y K) 1 := bound_y _ _
  have hs : Bound outer (y K+x K) 3 := (hy.mono (by decide)).add hx
  have hH : Bound outer H 6 :=
    (((hs.pow 2).C_mul _).add ((hs.C_mul _).mono (by decide))).add
      ((bound_C _ _).mono (by decide))
  rw [he]
  refine ⟨(hs.pow 3).add (hH.mono (by decide)),angle 6 H,?_⟩
  have hp : angle 9 ((y K+x K)^3) = (x K^2+y K)^3 := by
    have ht : angle 3 (y K+x K) = x K^2+y K := (map_add _ _ _).trans
      (congrArg₂ (· + ·) (angle_y K) (angle_x K))
    rw [← ht]
    exact hs.reindex_pow 0 3
  change reindex outer 9 0 _ = _
  rw [map_add,hH.reindex_raise (show (6:ℤ) ≤ 9 by decide)]
  exact congrArg (· + x K^3*angle 6 H) hp

theorem source_jet (hm : g.Monic) (hd : g.natDegree = 3) (a J : K) :
    x K^3 ∣ angle 49 (y K*(C (J/2)*x K^13*move (vertical (factor a g)))) -
      source (J/2*(a^2)⁻¹) := by
  let κ := J/2*(a^2)⁻¹
  obtain ⟨hg,W,hw⟩ := leading_cubic hm hd
  have he : y K*(C (J/2)*x K^13*move (vertical (factor a g))) =
      C κ*((x K^13*y K)*move (vertical g)) := by
    rw [factor,map_mul,vertical_C,move,map_mul,subst_C,move]
    unfold κ
    rw [map_mul]
    ring
  have hxy : Bound outer (x K^13*y K) 40 := ((bound_x _ _).pow 13).mul (bound_y _ _)
  have hm' : reindex outer 40 0 (x K^13*y K) = y K^13 := by
    rw [show x K^13*y K = monomial (idx 13 1) 1 by simp [monomial_pair],reindex_term]
    norm_num [outer,wt_dir]
  rw [he,angle,reindex_C_mul,show (49:ℤ) = 40+9 by decide,hxy.reindex_mul hg,hm']
  unfold angle at hw
  rw [hw,source]
  simp only [map_mul (vertical (K := K)),map_pow (vertical (K := K)),vertical_C,vertical_X,
    map_mul (C : K →+* Plane K) 3,map_ofNat]
  refine ⟨C κ*y K^13*(x K^3+3*x K*y K+W),?_⟩
  unfold κ
  ring

theorem angular_source (hp : Bound outer P 21) (hq : Bound outer Q 28)
    (hm : g.Monic) (hd : g.natDegree = 3)
    (he : localJac 6 8 P Q = C (J/2)*x K^13*move (vertical (factor a g))) :
    x K^3 ∣ cross 6 8 3 4 (angle 21 P) (angle 28 Q)-source (J/2*(a^2)⁻¹) := by
  have ht := angle_bracket hp hq 6 8
  norm_num only [show (-3*6+21:ℤ) = 3 by decide,show (-3*8+28:ℤ) = 4 by decide] at ht
  rw [← ht,he]
  exact source_jet hm hd _ _

section
open Polynomial
variable {f g p q t u : Polynomial K}

def linear (n : ℕ) (f g p q : Polynomial K) : Polynomial K :=
  (n:Polynomial K)*(8*p*g-6*f*q) + Polynomial.X*(
    (3-(n:Polynomial K))*p*derivative g-4*derivative p*g +
    3*f*derivative q-(4-(n:Polynomial K))*derivative f*q)

def interaction (p q : Polynomial K) : Polynomial K :=
  2*p*q+Polynomial.X*(2*p*derivative q-3*derivative p*q)

structure Layers (f g p q t u : Polynomial K) (κ : K) : Prop where
  corner : 3*f*derivative g-4*derivative f*g = Polynomial.C κ*Polynomial.X^15
  first : linear 1 f g p q = 0
  second : linear 2 f g t u+interaction p q = 3*Polynomial.C κ*Polynomial.X^15

theorem read (h : x K^3 ∣ cross 6 8 3 4 P Q-source κ) :
    Layers (border P) (border Q) (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2) κ := by
  have h₀ := coeffX_eq h (by decide : 0 < 3)
  have h₁ := coeffX_eq h (by decide : 1 < 3)
  have h₂ := coeffX_eq h (by decide : 2 < 3)
  simp only [source,coeffX_add,coeffX_x_vertical] at h₀ h₁ h₂
  simp only [cross,coeffX_sub,coeffX_mul,
    Finset.sum_range_succ,Finset.sum_range_zero,coeffX_radial,coeffX_lateral] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  constructor
  · apply mul_left_cancel₀ (show (Polynomial.X : Polynomial K) ≠ 0 from Polynomial.X_ne_zero)
    linear_combination h₀
  · unfold linear
    push_cast
    linear_combination h₁
  · rw [map_ofNat] at h₂
    unfold linear interaction
    push_cast
    linear_combination h₂

theorem Layers.degrees (h : Layers f g p q t u κ) (hn : κ ≠ 0)
    (hf : f.natDegree ≤ 7) (hg : g.natDegree ≤ 9) :
    f.natDegree = 7 ∧ g.natDegree = 9 := by
  have he : GD.theta 3 4 g f = Polynomial.C κ*Polynomial.X^16 := by
    rw [GD.theta_eq]
    push_cast
    linear_combination Polynomial.X*h.corner
  have hd := GD.theta_le 3 4 g f
  rw [he,natDegree_C_mul hn,natDegree_X_pow] at hd
  omega

end

end J2.TwoHundred.Seven
