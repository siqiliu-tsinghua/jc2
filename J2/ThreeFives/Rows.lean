module

public import J2.ThreeFives.Unbend

/-! # The three reflected rows of the spectral equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {e r s i j n m k : ℕ}
    {L b d a c J : K} {f g F G H I : Polynomial K}
local notation "D" => GD.radial

def term (r s i j : ℕ) (f g : Polynomial K) :=
  (((r:Polynomial K)-i)*f)*D g-D f*(((s:Polynomial K)-j)*g)

def pair (r s i j : ℕ) (f g : Polynomial K) :=
  ((r:Polynomial K)-i)*f*(3*(s:Polynomial K)*g-D g) -
    ((s:Polynomial K)-j)*(3*(r:Polynomial K)*f-D f)*g

def linear (r s k : ℕ) (f g F G : Polynomial K) :=
  pair r s k 0 F g + pair r s 0 k f G

theorem pair_self (r s : ℕ) (f g : Polynomial K) :
    pair r s 0 0 f g = GD.theta s r f g := by
  simp only [pair,GD.theta,Nat.cast_zero]; ring

theorem reflect_term (hf : f.natDegree ≤ r*3) (hg : g.natDegree ≤ s*3) (i j : ℕ) :
    reflect (r*3+s*3) (term r s i j f g) =
      pair r s i j (reflect (r*3) f) (reflect (s*3) g) := by
  have hm {p : Polynomial K} {m : ℕ} (h : p.natDegree ≤ m) (a : K) :
      (C a*p).natDegree ≤ m := (natDegree_C_mul_le ..).trans h
  rw [term,← map_natCast C,← map_natCast C,← map_natCast C,← map_natCast C,
    ← map_sub,← map_sub,reflect_sub,
    reflect_mul _ _ (hm hf _) ((GD.radial_le g).trans hg),
    reflect_mul _ _ ((GD.radial_le f).trans hf) (hm hg _),
    reflect_C_mul,reflect_C_mul,GD.reflect_radial hf,GD.reflect_radial hg]
  simp only [pair,map_sub,map_natCast,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem raw (P Q : Plane K) (r s : ℕ) (k : ℕ) :
    X*coeffX (localJac r s P Q) k =
      ∑ i ∈ Finset.range (k+1), term r s i (k-i) (coeffX P i) (coeffX Q (k-i)) := by
  rw [localJac,coeffX_sub,coeffX_mul,coeffX_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeffX_radial,coeffX_radial,coeffX_dy,coeffX_dy,Int.cast_natCast,Int.cast_natCast]
  unfold term GD.radial
  ring

theorem start_rows (a c : K) (i : ℕ) :
    coeffX (start a c) i = (if i = 0 then C a*X else 0) +
      (if i = 2 then C c else 0)+(if i = 3 then 1 else 0) := by
  have he : start a c = x K^0*vertical (C a*X)+x K^2*vertical (C c)+x K^3*vertical 1 := by
    simp [start]; ring
  rw [he,coeffX_add,coeffX_add,coeffX_x_vertical,coeffX_x_vertical,coeffX_x_vertical]

theorem density_rows (a c d J : K) :
    X*coeffX (MvPolynomial.C J*density a c d) 0 = C (J*a^2)*X^4 ∧
    X*coeffX (MvPolynomial.C J*density a c d) 1 = 0 ∧
    X*coeffX (MvPolynomial.C J*density a c d) 2 = C (2*J*a*c)*X^3 := by
  have he : density a c d = start a c*(start a c*(x K^0*vertical X)+x K^4*vertical (C d)) := by
    simp [density,mul_comm]
  simp only [he,scale_coeff,coeffX_mul (start a c),coeffX_add,coeffX_x_vertical,start_rows,
    Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [map_ofNat]
  constructor <;> ring

structure Rows (r s : ℕ) (J u : K) (f g F G H I : Polynomial K) : Prop where
  pure : GD.theta s r f g = C J*X^17
  first : linear r s 1 f g F G = 0
  second : linear r s 2 f g H I+pair r s 1 1 F G = C u*X*(C J*X^17)

theorem Model.rows (h : Model P Q r s a c L d J) (hrs : r+s = 7) :
    Rows r s (J*a^2) (2*c/a) (revLayer P r 0) (revLayer Q s 0) (revLayer P r 1)
      (revLayer Q s 1) (revLayer P r 2) (revLayer Q s 2) := by
  obtain ⟨h₀,h₁,h₂⟩ := density_rows a c d J
  rw [← h.source,raw] at h₀ h₁ h₂
  have hd : r*3+s*3 = 21 := by omega
  have h₀' := congrArg (reflect (r*3+s*3)) h₀
  have h₁' := congrArg (reflect (r*3+s*3)) h₁
  have h₂' := congrArg (reflect (r*3+s*3)) h₂
  have hh (i j : ℕ) := reflect_term (component_bound h.left.width i)
    (component_bound h.right.width j) i j
  simp only [hd] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,Nat.sub_self,zero_add,reflect_add,hh,reflect_zero,
    reflect_C_mul_X_pow,hd,show revAt 21 4 = 17 by decide,show revAt 21 3 = 18 by decide,
    pair_self] at h₀' h₁' h₂'
  refine ⟨h₀',?_,?_⟩
  · rw [linear,add_comm]
    exact h₁'
  rw [linear,add_comm (pair r s 2 0 _ _),add_right_comm]
  rw [show C (2*c/a)*X*(C (J*a^2)*X^17) =
      C (2*J*a*c)*X^18 by
    rw [mul_mul_mul_comm,← map_mul,show 2*c/a*(J*a^2) = 2*J*a*c by have := h.an; field_simp]
    ring]
  exact h₂'

theorem Rect.bound (h : Rect P e d) (i : ℕ) :
    2*(revLayer P e i).natDegree ≤ 5*e+i := by
  by_cases hz : revLayer P e i = 0
  · rw [hz,natDegree_zero]; omega
  have hu : (revLayer P e i).natDegree ≤ e*3 :=
    natDegree_reflect_le.trans (max_le le_rfl (component_bound h.width i))
  have hn := leadingCoeff_ne_zero.mpr hz
  rw [← coeff_natDegree] at hn
  generalize he : (revLayer P e i).natDegree = n at *
  rw [revLayer,coeff_reflect,revAt_le hu,coeffX_coeff] at hn
  have hl := h.low _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hl
  omega

theorem Rect.nonzero (h : Rect P e d) : (revLayer P e 0).coeff 0 ≠ 0 := by
  rw [revLayer,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeffX_coeff]
  exact MvPolynomial.mem_support_iff.mp h.edge

end J2.ThreeFives
