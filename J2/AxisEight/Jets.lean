module

public import J2.AxisEight.Layers
public import J2.GD.Flux.Transport

/-! # Coefficients at a pole after centering both outputs -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

def jet (z : K) (f : K[X]) (i : ℕ) := (taylor z f).coeff i

theorem jet_zero (z : K) (f : K[X]) : jet z f 0 = f.eval z := taylor_coeff_zero z f

theorem jet_dvd (h : (X-C z)^n ∣ f) (hi : i < n) : jet z f i = 0 := by
  obtain ⟨g,hg⟩ := h
  rw [jet,hg,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ hi

theorem jet_lead (hf : f ≠ 0) (z : K) : jet z f (f.rootMultiplicity z) ≠ 0 := by
  obtain ⟨g,hg,hg'⟩ := order_factor hf z
  have he := congrArg (taylor z) hg
  rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right] at he
  rw [jet,he,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
  exact hg'

theorem jet_deriv (z : K) (f : K[X]) (i : ℕ) :
    jet z (derivative f) i = jet z f (i+1)*((i:K)+1) := by
  have ht : taylor z (derivative f) = derivative (taylor z f) := by
    simp [taylor_apply,derivative_comp]
  rw [jet,ht,coeff_derivative,jet]

theorem jet_scale (z : K) (f : K[X]) (c : K) (i : ℕ) :
    jet z (C c*f) i = c*jet z f i := by rw [jet,taylor_mul,taylor_C,coeff_C_mul,jet]

theorem Principal.jet_eq (h : Principal d f z c) (hi : i+1 ≤ d.rootMultiplicity z) :
    jet z f i = c*jet z d (i+1) := by
  have ht := jet_dvd h (show i+1 < d.rootMultiplicity z+1 by omega)
  rw [jet,map_sub,taylor_mul,map_sub,taylor_X,taylor_C,add_sub_cancel_right,
    taylor_mul,taylor_C,coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at ht
  exact ht

def site (P : Plane K) (z : K) := center z P - MvPolynomial.C ((border P).eval z)

theorem site_source (hj : jac P Q = MvPolynomial.C J*x K^6) (z : K) :
    jac (site P z) (site Q z) = MvPolynomial.C J*x K^6 := by
  rw [site,site,jac_sub_left,jac_C_left,sub_zero,jac_sub_right,jac_C_right,sub_zero,
    center,jac_subst,hj,map_mul,map_pow,subst_C,subst_x,jac_x]
  simp [y]

theorem site_bound (hp : Bound (axis 0) P 4) (z : K) :
    Bound (axis 0) (site P z) 4 :=
  (hp.subst (bound_x _ _) (bound_center (by decide) z)).sub ((bound_C _ _).mono (by decide))

theorem site_coeff {j : ℕ} (P : Plane K) (z : K) (h : 0 < i+j) :
    (coeffX (site P z) i).coeff j = jet z (coeffX P i) j := by
  rw [site,coeffX_sub,coeffX_center,← vertical_C,coeffX_vertical,coeff_sub,jet,taylor_apply]
  split
  · rename_i hi
    rw [coeff_C,ite_eq_right (by omega),sub_zero]
  rw [coeff_zero,sub_zero]

theorem site_constant (P : Plane K) (z : K) : (coeffX (site P z) 0).coeff 0 = 0 := by
  rw [coeffX_zero,site,map_sub,border_C,border_center,coeff_sub,
    ← taylor_apply,taylor_coeff_zero,coeff_C_zero,sub_self]

/-- Local data of one output, measured up to a common lower bound m
on the two derivative orders. -/
structure Point (P : Plane K) (z k c : K) (m : ℕ) : Prop where
  mn : m ≤ (speed P).rootMultiplicity z
  hi : m ≤ 3
  third : m = 3 → (coeffX P 3).eval z = 0
  linear : coeffX P 1 = C k*speed P
  principal : Principal (speed P) (offset P k) z c

theorem Point.second (h : Point P z k c m) (hi : i+1 ≤ m) :
    jet z (coeffX P 2) i = (c+k^2/2*((i:K)+1))*jet z (speed P) (i+1) := by
  have he := h.principal.jet_eq (hi.trans h.mn)
  rw [offset,jet,map_sub,coeff_sub,taylor_mul,taylor_C,coeff_C_mul] at he
  change jet z (coeffX P 2) i - k^2/2*jet z (derivative (speed P)) i = _ at he
  rw [jet_deriv] at he
  linear_combination he

theorem Point.low (h : Point P z k c m) (hi : i < m) : jet z (speed P) i = 0 :=
  jet_dvd (pow_rootMultiplicity_dvd _ _) (hi.trans_le h.mn)

variable [CharZero K]

theorem Point.floor (h : Point P z k c m) : Floor (site P z) (m+1) := by
  apply floor_of
  intro i j hij
  have hm := h.hi
  match i,j with
  | 0,0 => exact site_constant P z
  | 0,j+1 =>
    have ht := h.low (show j < m by omega)
    rw [speed,jet_deriv] at ht
    rw [site_coeff P z (by omega),coeffX_zero]
    exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Nat.succ_ne_zero j)
  | 1,j =>
    rw [site_coeff P z (by omega),h.linear,jet_scale,h.low (by omega),mul_zero]
  | 2,j =>
    rw [site_coeff P z (by omega),h.second (by omega),h.low (by omega),mul_zero]
  | 3,j =>
    rw [site_coeff P z (by omega),show j = 0 by omega,jet_zero,h.third (by omega)]
  | _+4,_ => omega

omit [CharZero K] in
theorem top_jet (P : Plane K) (z : K) (m : ℕ) :
    jet z (speed P) m = (form (site P z) (m+1)).coeff (m+1)*((m:K)+1) := by
  rw [form_coeff _ (show 0+(m+1) = m+1 by omega),site_coeff _ _ (by omega),
    coeffX_zero,speed,jet_deriv]

omit [CharZero K] in
theorem form_top (hs : speed P ≠ 0) (he : (speed P).rootMultiplicity z = m) :
    (form (site P z) (m+1)).coeff (m+1) ≠ 0 := by
  have ht := jet_lead hs z
  rw [he,top_jet] at ht
  exact left_ne_zero_of_mul ht

omit [CharZero K] in
theorem Point.first (h : Point P z k c m) :
    (form (site P z) (m+1)).coeff m = k*((form (site P z) (m+1)).coeff (m+1)*((m:K)+1)) := by
  rw [form_coeff _ (show 1+m = m+1 by omega),site_coeff _ _ (by omega),h.linear,
    jet_scale,top_jet]

theorem Point.next (h : Point P z k c (m+1)) :
    (form (site P z) (m+1+1)).coeff m =
      (c+k^2/2*((m:K)+1))*((form (site P z) (m+1+1)).coeff (m+1+1)*((m:K)+2)) := by
  rw [form_coeff _ (show 2+m = m+1+1 by omega),site_coeff _ _ (by omega),h.second le_rfl,
    top_jet,Nat.cast_succ]
  ring

end J2.AxisEight
