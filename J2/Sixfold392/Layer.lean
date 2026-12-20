module

public import J2.Sixfold392.Cubic

/-! # Orders in the first nonzero layer at both points -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open Polynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

def south (d : K) := subst (x K) (y K-MvPolynomial.C d*x K^3)

structure Wedge (P : Plane K) (e : ℕ) (d a b c w : K) : Prop where
  left : Bound (inward 19 5) (south d P) (-((19:ℤ)*e))
  right : Bound (inward 19 6) (stem a b c w P) (-((19:ℤ)*e))

theorem Wedge.sub (h : Wedge P e d a b c w) (g : Wedge Q e d a b c w) :
    Wedge (P-Q) e d a b c w :=
  ⟨by rw [map_sub]; exact h.left.sub g.left,
   by rw [stem,map_sub,map_sub]; exact h.right.sub g.right⟩

theorem Wedge.scale (h : Wedge P e d a b c w) (z : K) :
    Wedge (MvPolynomial.C z*P) e d a b c w :=
  ⟨by simp only [south,map_mul,subst_C]; exact h.left.C_mul z,
   by simp only [stem,bend,center,map_mul,subst_C]; exact h.right.C_mul z⟩

theorem Wedge.pow (h : Wedge P 1 d a b c w) (e : ℕ) :
    Wedge (P^e) e d a b c w := by
  constructor
  · rw [map_pow]
    exact (h.left.pow e).mono (by simp; omega)
  · rw [stem,map_pow,map_pow]
    exact (h.right.pow e).mono (by simp; omega)

theorem lip {k : ℕ} (h : Bound (dir 1 k) (x K^i*T) (↑(k*(2*e):ℕ)))
    (ht : border T ≠ 0) :
    i + k*(border T).natDegree ≤ k*(2*e) := by
  have he := (entry_row T i (border T).natDegree).trans_ne (coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr ht))
  have hh := h _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right] at hh
  rw [mul_one,mul_comm _ (↑k:ℤ)] at hh
  exact_mod_cast hh

theorem Wedge.layers (h : Wedge (x K^i*T) e d a b c w) (ha : a ≠ 0) (ht : border T ≠ 0)
    (hl : 19*l ≤ 19*e+18-5*i) (hr : 19*r ≤ 19*e+18-6*i) :
    ∃ f : K[X], border T = X^l*(X-C a)^r*f ∧ (border T).natDegree = l+r+f.natDegree := by
  have ho : l ≤ (border T).rootMultiplicity 0 := by
    have hs := h.left
    simp only [south,map_mul,map_pow,subst_x] at hs
    have hb : border (south d T) = border T := by simp [south,border_subst]
    have he := Bound.order_row (a := 19) (b := 5) (k := e) hs (hb.trans_ne ht)
    change 19*e ≤ 5*i+19*(border (south d T)).natTrailingDegree at he
    rw [hb,← row_order_zero] at he
    omega
  have ho' : r ≤ (border T).rootMultiplicity a := by
    have hs := h.right
    simp only [stem,bend,center,map_mul,map_pow,subst_x] at hs
    have hb : border (stem a b c w T) = (border T).comp (X+C a) := by
      simp [stem,bend,border_subst,border_center]
    have he := Bound.order_row (a := 19) (b := 6) (k := e) hs
      (hb.trans_ne (mt comp_X_add_C_eq_zero_iff.mp ht))
    change 19*e ≤ 6*i+19*(border (stem a b c w T)).natTrailingDegree at he
    rw [hb,← rootMultiplicity_eq_natTrailingDegree] at he
    omega
  have h₀ := dvd_trans (pow_dvd_pow _ ho) (pow_rootMultiplicity_dvd (border T) 0)
  have h₁ := dvd_trans (pow_dvd_pow _ ho') (pow_rootMultiplicity_dvd (border T) a)
  have hc := isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ha)))
  have hd := hc.pow.mul_dvd h₀ h₁
  rw [map_zero,sub_zero] at hd
  obtain ⟨f,hf⟩ := hd
  have hn := hf ▸ ht
  refine ⟨f,hf,?_⟩
  rw [hf,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_mul (by simp) (pow_ne_zero _ (X_sub_C_ne_zero _)),natDegree_X_pow,
    natDegree_pow,natDegree_X_sub_C,mul_one]


theorem Wedge.start (h : Wedge P e d a b c w) (ha : a ≠ 0)
    (hh : Bound (dir 1 3) P (↑(3*(2*e):ℕ))) (hz : border P = 0) :
    x K^4 ∣ P := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨i,T,he,ht⟩ := first_nonzero_row hp
  subst P
  have hi : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp [ht] at hz)
  by_cases hu : i < 4
  · obtain ⟨f,_,hf⟩ := h.layers ha ht (l := e) (r := e) (by omega) (by omega)
    have hl := lip (k := 3) (e := e) hh ht
    omega
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem Wedge.next (h : Wedge P e d a b c w) (he : 4 ≤ e) (ha : a ≠ 0)
    (hh : Bound (dir 1 2) P (↑(2*(2*e):ℕ))) (hz : x K^4 ∣ P) :
    ∃ T : Plane K, ∃ z : K, P = x K^4*T ∧ border T = C z*(X*(X-C a))^(e-1) := by
  obtain ⟨T,rfl⟩ := hz
  by_cases ht : border T = 0
  · exact ⟨T,0,rfl,by simp [ht]⟩
  obtain ⟨f,hf,hd⟩ := h.layers ha ht (l := e-1) (r := e-1) (by omega) (by omega)
  have hl := lip (k := 2) (e := e) hh ht
  refine ⟨T,f.coeff 0,rfl,?_⟩
  rw [hf,mul_pow,mul_comm _ f,eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)]
  simp

end J2.Sixfold392
