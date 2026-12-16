module

public import J2.SevenTen.Grid
public import J2.Check.Local

/-! # The local area equation in the two row coordinates -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial

variable {K : Type*} [Field K] {P Q R A B : Plane K} {m l i j n t r s : ℕ}

def axisX (a : ℤ) (t : ℕ) (p : K[X]) :=
  ((a:K[X])+31*t)*p - 2*GD.radial p

def axisY (d : ℕ) (p : K[X]) := (d:K[X])*p - 7*GD.radial p

def vertical (P : Plane K) := y K*MvPolynomial.pderiv 1 P

theorem Fits.vert (h : Fits P m) : Fits (vertical P) m :=
  ((bound_y K _).mul (h.partial 1)).mono (by omega)

theorem Fits.line_ext (h : Fits P m) (hq : Fits Q m) (g : ℕ → K[X]) (t : ℕ)
    (hzero : ∀ i, (line m t P).coeff i = 0 → (g t).coeff i = 0)
    (hc : ∀ i j n : ℕ, i+31*t = 2*n → j+7*n = m+109*t →
      entry Q i j = (g t).coeff n) :
    line m t Q = g t := by
  ext n
  by_cases hs : 31*t ≤ 2*n ∧ 7*n ≤ m+109*t
  · have hi : 2*n-31*t + 31*t = 2*n := by omega
    have hj : m+109*t-7*n + 7*n = m+109*t := by omega
    exact (hq.read hi hj).trans (hc _ _ _ hi hj)
  exact (not_not.mp (mt hq.support hs)).trans (hzero _ (not_not.mp (mt h.support hs))).symm

theorem Fits.horiz (h : Fits P m) (a : ℤ) (t : ℕ) :
    line m t (radial a P) = axisX a t (line m t P) := by
  refine h.line_ext (h.radial a) (fun i => axisX a i (line m i P)) t ?_ ?_
  · intro n hn
    rw [axisX,add_mul,coeff_sub,coeff_add,coeff_intCast_mul,mul_assoc,
      coeff_ofNat_mul,coeff_natCast_mul,coeff_ofNat_mul,GD.radial_coeff,hn]
    ring
  intro i j n hi hj
  rw [Check.entry_radial,axisX,add_mul,coeff_sub,coeff_add,coeff_intCast_mul,
    mul_assoc,coeff_ofNat_mul,coeff_natCast_mul,coeff_ofNat_mul,GD.radial_coeff,h.read hi hj]
  have he : (i:K)+31*t = 2*n := by simpa using congrArg (Nat.cast : ℕ → K) hi
  linear_combination -entry P i j*he

theorem Fits.vertical (h : Fits P m) (t : ℕ) :
    line m t (Grid.vertical P) = axisY (m+109*t) (line m t P) := by
  refine h.line_ext h.vert (fun i => axisY (m+109*i) (line m i P)) t ?_ ?_
  · intro n hn
    rw [axisY,coeff_sub,coeff_natCast_mul,coeff_ofNat_mul,GD.radial_coeff,hn]
    ring
  intro i j n hi hj
  rw [Grid.vertical,Check.entry_euler,idx_right,axisY,coeff_sub,coeff_natCast_mul,
    coeff_ofNat_mul,GD.radial_coeff,h.read hi hj]
  have he : (j:K)+7*n = ↑(m+109*t) := by simpa using congrArg (Nat.cast : ℕ → K) hj
  linear_combination entry P i j*he

/-- A single term of the area equation. The powers of W on rows i and j
are 50+109i and 70+109j, respectively. -/
def term (i j : ℕ) (p q : K[X]) :=
  (5-(i:K[X]))*p*axisY (70+109*j) q - (7-(j:K[X]))*axisY (50+109*i) p*q

theorem term_eq (i j : ℕ) (p q : K[X]) :
    term i j p q = 7*(axisX 15 i p * axisY (70+109*j) q -
      axisY (50+109*i) p * axisX 21 j q) := by
  unfold term axisY axisX
  push_cast
  ring

variable {J : K}

theorem jacobian (hp : Fits P 50) (hq : Fits Q 70)
    (he : localJac 15 21 P Q = MvPolynomial.C J*x K^34) (t : ℕ) :
    (∑ i ∈ Finset.range (t+1), term i (t-i) (line 50 i P) (line 70 (t-i) Q)) =
      7*(if 0 = t then C J*X^17 else 0) := by
  have hs : radial 15 P*vertical Q - vertical P*radial 21 Q =
      MvPolynomial.C J*(x K^34*y K^1) := by
    rw [show radial 15 P*vertical Q - vertical P*radial 21 Q = y K*localJac 15 21 P Q by
      unfold vertical localJac
      ring,he]
    ring
  have ht := congrArg (line (50+70) t) hs
  rw [line_mono (n := 17) (t := 0) J (by decide) (by decide),
      show line (50+70) t (radial 15 P*vertical Q - vertical P*radial 21 Q) =
        line (50+70) t (radial 15 P*vertical Q) - line (50+70) t (vertical P*radial 21 Q)
        by rw [line,line,line,map_sub,coeffX_sub]] at ht
  rw [Fits.lines (hp.radial 15) hq.vert,Fits.lines hp.vert (hq.radial 21),
    ← Finset.sum_sub_distrib] at ht
  rw [← ht,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term_eq,hp.horiz,hq.horiz,hp.vertical,hq.vertical]

theorem scale_term (i j : ℕ) (a b : K) (p q : K[X]) :
    term i j (C a*p) (C b*q) = C (a*b)*term i j p q := by
  simp only [term,axisY,GD.radial,derivative_C_mul,map_mul]
  ring

theorem initial (p q : K[X]) : term 0 0 p q = 7*GD.theta 7 5 p q := by
  unfold term axisY GD.theta
  push_cast
  ring

variable {u v : K} {p q e b d w : K[X]}

/-- Source and the two subsequent area equations in the same normalization. -/
structure Area (p q e b d w : K[X]) (J : K) : Prop where
  head : GD.theta 7 5 p q = C J*X^17
  linear : term 0 1 p b + term 1 0 e q = 0
  quadratic : term 0 2 p w + term 1 1 e b + term 2 0 d q = 0

theorem area [CharZero K] (hp : Fits P 50) (hq : Fits Q 70)
    (he : localJac 15 21 P Q = MvPolynomial.C J*x K^34) (u v : K) :
    Area (C u*line 50 0 P) (C v*line 70 0 Q)
      (C u*line 50 1 P) (C v*line 70 1 Q) (C u*line 50 2 P) (C v*line 70 2 Q) (u*v*J) := by
  have h := jacobian hp hq he 0
  have h₁ := jacobian hp hq he 1
  have h₂ := jacobian hp hq he 2
  norm_num [Finset.sum_range_succ] at h h₁ h₂
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (7:K[X]) ≠ 0)
    rw [← initial,scale_term,h]
    simp only [map_mul]
    ring
  · rw [scale_term,scale_term,← mul_add,h₁,mul_zero]
  · rw [scale_term,scale_term,scale_term,← mul_add,← mul_add,h₂,mul_zero]

end J2.SevenTen.Grid
