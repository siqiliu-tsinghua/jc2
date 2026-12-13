module

public import J2.GD.Flux.First
public import J2.GD.Flux.Simple
public import J2.Double.Focus

/-! # A primitive criterion with only one multiple root -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J : K}
  {k r s a b D l : ℕ}

theorem order_one (hb : b < 2*a)
    (h : Bound (inward a b) P (-((a:ℤ)*k))) :
    X^k ∣ X*coeffX P 1 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeffX_coeff]
    by_contra hn
    have hh := h _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right,Nat.cast_one,mul_one,neg_le_neg_iff] at hh
    have hh' : a*k ≤ b+a*i := by exact_mod_cast hh
    have := Nat.mul_le_mul_left a (show i+2 ≤ k by omega)
    rw [mul_add] at this
    omega

theorem center_first (P : Plane K) (z : K) :
    coeffX (center z P) 1 = (coeffX P 1).comp (X+C z) := by
  rw [← border_dx,← border_dx,center,pderiv_subst]
  simp [J2.x,J2.y,border_subst]

variable [CharZero K] [IsAlgClosed K]

theorem light_order (hf : f ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) (hd : 2 ≤ D) (hl : (r+s)*D = l+2)
    (hp : border P = f^r) (hq : border Q = f^s)
    (hj : J ≠ 0) (he : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^l)
    {z : K} (hz : f.rootMultiplicity z = 1) :
    (X-C z)^r ∣ (X-C z)*coeffX P 1 := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hf
  have ht : (f.comp (X+C z)).rootMultiplicity 0 = 1 := by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,
      ← rootMultiplicity_eq_natTrailingDegree,hz]
  have h₁ : Starts (center z P) r := by
    simpa using Double.Column.starts (P := center z P) (n := r)
      (by rw [border_center,hp,pow_comp]) hn ht
  have h₂ : Starts (center z Q) s := by
    simpa using Double.Column.starts (P := center z Q) (n := s)
      (by rw [border_center,hq,pow_comp]) hn ht
  have hh := (simple_root h₁ h₂ hr hs hc hd hl hj (by
    rw [center,localJac_subst_y,he]; simp [J2.y])).1
  obtain ⟨R,hR⟩ := order_one (by decide : 1 < 2*1) (by simpa using hh :
    Bound (inward 1 1) (center z P) (-((1:ℤ)*r)))
  refine ⟨R.comp (X-C z),?_⟩
  have hw := congrArg (fun g : Polynomial K => g.comp (X-C z)) hR
  rw [center_first,mul_comp,X_comp,comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,
    comp_X,mul_comp,pow_comp,X_comp] at hw
  exact hw

theorem single_primitive (hf : f ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hc : r.Coprime s) (hd : 2 ≤ D) (hl : (r+s)*D = l+2)
    (hp : border P = f^r) (hq : border Q = f^s)
    (hj : J ≠ 0) (he : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) P Q = MvPolynomial.C J*x K^l)
    (h₀ : f.rootMultiplicity 0 = k) (h₁ : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (hb : b < 2*a) (h : Bound (inward a b) P (-((a:ℤ)*(r*k:ℕ)))) :
    ∃ U : Polynomial K, coeffX P 1 = correction r D f U := by
  have hh : 1 < r*D := hd.trans (Nat.le_mul_of_pos_left D hr)
  apply first_primitive hf hr hh rfl (by rw [add_mul] at hl; omega) hp _ hj he
  intro z
  by_cases hz : z = 0
  · rw [hz,h₀,map_zero,sub_zero]
    exact order_one hb h
  rcases (h₁ z hz).eq_or_lt with hh|hh
  · rw [hh,mul_one]; exact light_order hf hr hs hc hd hl hp hq hj he hh
  simp [show f.rootMultiplicity z = 0 by omega]

end J2.GD
