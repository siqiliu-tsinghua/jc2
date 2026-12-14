module

public import J2.UnitGap.Delay
public import J2.UnitGap.Pair
public import J2.Residue.TripleProbe

/-! # A quadratic test cancels the two integral coefficients of the outer center -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable {p q : ℕ}

def line (z a : K) := y K - MvPolynomial.C z - MvPolynomial.C a*x K

def quad (z a b : K) := y K * line z a - MvPolynomial.C (z*b)*x K^2

theorem line_level (z a : K) : Bound (dir 1 1) (line z a) 1 :=
  ((bound_y K _).sub ((bound_C _ z).mono (by decide))).sub ((bound_x K _).C_mul a)

theorem quad_level (z a b : K) : Bound (dir 1 1) (quad z a b) 2 :=
  ((bound_y K _).mul (line_level z a)).sub (((bound_x K _).pow 2).C_mul _)

theorem line_delay (T : Plane K) (hp : 2*q < p) :
    x K^(2*q) ∣ test p q z a (MvPolynomial.C b+x K^q*T) (line z a) := by
  obtain ⟨u,hu⟩ := pow_dvd_pow (x K) hp.le
  refine ⟨u*y K+MvPolynomial.C b+x K^q*T,?_⟩
  simp only [test,line,map_sub,subst_y,subst_C,map_mul,subst_x,hu]
  ring

theorem quad_delay (T : Plane K) (hp : 2*q < p) (hq : p < 3*q) :
    x K^p ∣ test p q z a (MvPolynomial.C b+x K^q*T) (quad z a b) := by
  let D := x K^p*y K+MvPolynomial.C a*x K^q+x K^(2*q)*(MvPolynomial.C b+x K^q*T)
  have hx : x K^q ∣ D := by
    have hw : q ≤ p := by omega
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hw) _) (dvd_mul_left _ _))
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (show q ≤ 2*q by omega)) _)
  have hl : x K^(2*q) ∣ x K^p*y K+x K^(2*q)*(MvPolynomial.C b+x K^q*T) :=
    dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hp.le) _) (dvd_mul_right _ _)
  have hh : x K^p ∣ D*(x K^p*y K+x K^(2*q)*(MvPolynomial.C b+x K^q*T)) :=
    (pow_dvd_pow _ (show p ≤ q+2*q by omega)).trans (by
      rw [pow_add]; exact mul_dvd_mul hx hl)
  have he : test p q z a (MvPolynomial.C b+x K^q*T) (quad z a b) =
      D*(x K^p*y K+x K^(2*q)*(MvPolynomial.C b+x K^q*T)) +
      (x K^p*(MvPolynomial.C z*y K)+x K^(3*q)*(MvPolynomial.C z*T)) := by
    simp only [test,quad,line,map_sub,subst_y,subst_C,map_mul,subst_x,map_pow,D,
      show 3*q = 2*q+q by omega,pow_add,← pow_mul,mul_comm q 2]
    ring
  rw [he]
  exact dvd_add hh (dvd_add (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hq.le) _))

theorem Pair.read (h : Pair z f J P Q) (hp : Level (dir 1 1) P 30)
    (hq : Level (dir 1 1) Q 45) (hg : Level (dir 1 1) G d)
    (hi : 16+d < i) (hn : i < 512)
    (hs : Silent P (G*Q) 2 5 512 i z)
    (hz : zoom 1 1 G = x K^j*R) (ht : l+j+11 = i) (hj : j ≤ 4)
    (hb : border R = C a*X^j) (ha : a ≠ 0) :
    Test (focus 1 1 20 P) (focus 1 1 30 Q) 20 128 l j := by
  obtain ⟨v,hv,hw⟩ := h.cancel hp hq hg hi hn
  rw [neg_eq_zero.mp (hs _ hw)] at hv
  have he : zoom 1 1 (G*Q) = x K^(j+30)*(R*focus 1 1 30 Q) := by
    rw [map_mul,hz,unit_zoom (k := 30) h.right,pow_add]; ring
  have hu := hv.zoom_to (a := 1) (b := 1) (by decide) (by decide) (by decide) h.left he (j := l)
    (M := 128) (by omega) (by omega)
  refine ⟨MvPolynomial.C a⁻¹*R,0,?_,fun _ => rfl,?_⟩
  · rw [map_mul,border_C,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul,
      map_zero,zero_mul,sub_zero]
  simpa only [map_one,one_mul,mul_assoc] using hu.scale_zero one_ne_zero a⁻¹

variable [CharZero K] [IsAlgClosed K]

theorem Pair.single (h : Pair z f J P Q) (hp : Level (dir 1 1) P 30)
    (hq : Level (dir 1 1) Q 45) :
    Test (focus 1 1 20 P) (focus 1 1 30 Q) 20 128 6 0 := by
  obtain ⟨a,b,hs⟩ := UnitGap.side h.side
  have ht : Level (dir 1 1) (1 : Plane K) 0 := by
    simpa [Level] using (bound_y K (dir 1 1)).pow 0
  refine h.read hp hq ht (i := 17) (by decide) (by decide)
    (hs _ _ ?_) (R := 1) (by simp) rfl (by decide) (a := 1) (by simp) one_ne_zero
  intro p q T hp hq
  exact ⟨0,by omega,by omega,by simp⟩

theorem Pair.three (h : Pair z f J P Q) (hp : Level (dir 1 1) P 30)
    (hq : Level (dir 1 1) Q 45) (hj : j < 3) :
    Test (focus 1 1 20 P) (focus 1 1 30 Q) 20 128 7 j := by
  obtain ⟨a,b,hs⟩ := UnitGap.side h.side
  cases j with
  | zero =>
    refine h.read hp hq (d := 1) (line_level z a) (i := 18) (by decide) (by decide)
      (hs _ _ ?_) (R := zoom 1 1 (line z a)) (by simp) rfl (by decide)
      (a := -z) ?_ (neg_ne_zero.mpr h.nz)
    · intro p q T hp hq
      exact ⟨2*q,by omega,by omega,line_delay T hp⟩
    simp [line,zoom]
  | succ j =>
    have hg : Level (dir 1 1) (y K^j * quad z a b) (j+2) := by
      simpa [Level] using ((bound_y K (dir 1 1)).pow j).mul (quad_level z a b)
    let R := y K^j*(y K*zoom 1 1 (line z a)-MvPolynomial.C (z*b)*x K)
    refine h.read hp hq hg (i := j+19) (by omega) (by omega) (hs _ _ ?_)
      (R := R) ?_ (by omega) (by omega) (a := -z) ?_ (neg_ne_zero.mpr h.nz)
    · intro p q T hp hq
      refine ⟨p,by omega,?_,?_⟩
      · have := Nat.mul_le_mul_left q (show j+19 ≤ 20 by omega)
        omega
      rw [map_mul]
      exact dvd_mul_of_dvd_right (quad_delay T hp hq) _
    · simp only [quad,R,zoom,map_mul,subst_y,subst_x,map_sub,map_pow,subst_C,
        mul_pow,pow_succ]
      ring
    simp [R,line,zoom,pow_succ]
    ring

end J2.UnitGap
