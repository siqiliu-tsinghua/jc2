module

public import J2.CommonRow.First
public import J2.Coefficients.Cone
public import J2.Residue.Terminal

/-! # An exact leading differential after clearing powers of the first input -/

@[expose] public section
noncomputable section
namespace J2.Differential
open Polynomial Residue CommonRow

variable {K : Type*} [Field K] {P T U : Plane K} {p g h : K[X]} {E F n l d k : ℕ}
    {a b z : K}

/-- Subtracting the full common power and multiplying once more by the
second input keeps the new leading bracket a multiple of a power of `p`. -/
def cancel (E F : ℕ) (a : K) (P T : Plane K) :=
  (T^E-MvPolynomial.C a*P^F)*T

theorem cancel_bound (hp : Bound (dir 1 l) P E) (ht : Bound (dir 1 l) T F) (a : K) :
    Bound (dir 1 l) (cancel E F a P T) ↑(E*F+F:ℕ) := by
  rw [Nat.cast_add,Nat.cast_mul]
  have hh := (hp.pow F).C_mul a
  rw [mul_comm (F:ℤ)] at hh
  exact ((ht.pow E).sub hh).mul ht

theorem cancel_border (ha : border T^E = C a*border P^F) :
    border (cancel E F a P T) = 0 := by
  rw [cancel,map_mul,map_sub,map_mul,border_C,map_pow,map_pow,ha,sub_self,zero_mul]

variable [CharZero K]

theorem cancel_first (hs : First (localJac E F P T) n h)
    (he : 0 < E) (hp : border P ≠ 0) (ha : border T^E = C a*border P^F) (hn : a ≠ 0) :
    First (localJac E ↑(E*F+F:ℕ) P (cancel E F a P T)) n
      (C ((E:K)*a)*border P^F*h) := by
  have hz : localJac (E:ℤ) (E*F:ℤ) P (P^F) = 0 := by
    rw [mul_comm,localJac_pow,show localJac E E P P = 0 by unfold localJac; ring,mul_zero]
  obtain ⟨W,hw,rfl⟩ := hs.eq
  rw [cancel,Nat.cast_add,Nat.cast_mul,localJac_mul,localJac_sub,localJac_C_mul,hz,localJac_pow,hw]
  refine ⟨mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') hn))
    (pow_ne_zero _ hp)) hs.ne,
    (E:Plane K)*T^E*W + (T^E-MvPolynomial.C a*P^F)*W,?_,?_⟩
  · have ht : T^(E-1)*T = T^E := by rw [← pow_succ,Nat.sub_add_cancel he]
    linear_combination (E:Plane K)*x K^n*W*ht
  rw [map_add,map_mul,map_mul,map_natCast,map_pow,map_mul,map_sub,map_mul,border_C,map_pow,
    map_pow,ha,sub_self,zero_mul,add_zero,map_mul,map_natCast,mul_assoc (E:K[X]) (C a)]

omit [CharZero K] in
theorem border_rel (hs : First (localJac E F P T) (n+1) h) :
    RowRel E F (border P) (border T) := by
  obtain ⟨W,hw,_⟩ := hs.eq
  have hs' := congrArg border hw
  rw [border_localJac,map_mul,map_pow,border_x,zero_pow (by omega : n+1 ≠ 0),zero_mul,
    sub_eq_zero,mul_comm (derivative (border P))] at hs'
  exact hs'

theorem cancel_step (hp : Bound (dir 1 l) P E) (ht : Bound (dir 1 l) T F)
    (he : 0 < E) (hd : 0 < (border P).natDegree)
    (hs : First (localJac E F P T) (n+1) h) :
    ∃ (U : Plane K) (k : ℕ) (b : K), b ≠ 0 ∧ Bound (dir 1 l) U ↑(E*k+F:ℕ) ∧
      border U = 0 ∧ First (localJac E ↑(E*k+F:ℕ) P U) (n+1) (C b*border P^k*h) := by
  by_cases hz : border T = 0
  · exact ⟨T,0,1,one_ne_zero,by simpa using ht,hz,by simpa using hs⟩
  have hP := ne_zero_of_natDegree_gt hd
  obtain ⟨a,ha,ha'⟩ := (border_rel hs).proportional (by omega) hP hz hd
  rw [Int.toNat_natCast,Int.toNat_natCast] at ha'
  exact ⟨_,F,_,mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') ha,cancel_bound hp ht a,
    cancel_border ha',cancel_first hs he hP ha' ha⟩

omit [CharZero K] in
theorem strip (ht : Bound (dir 1 l) T F) (hz : border T = 0)
    (hs : First (localJac E F P T) (n+1) h) :
    ∃ U m, m+1 = F ∧ Bound (dir 1 l) U (m:ℕ) ∧ First (localJac E m P U) n h := by
  obtain ⟨U,rfl⟩ := x_dvd hz
  rw [← pow_one (x K)] at ht
  have hu := ht.unpad_dir
  have hn : U ≠ 0 := fun hh => hs.nonzero (by simp [hh,localJac,radial])
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hn)
  have hb := hu t ht
  rw [wt_dir] at hb
  have hx := Int.natCast_nonneg (t 1*l)
  rw [Nat.cast_mul] at hx
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show F ≠ 0 by omega)
  refine ⟨U,m,rfl,hu.mono (by omega),?_⟩
  rw [Nat.cast_succ,localJac_x_mul] at hs
  obtain ⟨W,hw,hw'⟩ := hs.eq
  rw [pow_succ',mul_assoc] at hw
  exact ⟨hs.ne,W,mul_left_cancel₀ (MvPolynomial.X_ne_zero _) hw,hw'⟩

omit [CharZero K] in
theorem leading_degree (ht : Bound (dir 1 l) T F) (hg : border T ≠ 0) :
    l*(border T).natDegree ≤ F := by
  have he := (coeff_natDegree (p := border T)).trans_ne (leadingCoeff_ne_zero.mpr hg)
  rw [border_coeff] at he
  have hh := ht _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_dir,idx_left,idx_right,Nat.cast_zero,zero_mul,zero_add,mul_comm] at hh
  exact_mod_cast hh

/-- A nonzero leading bracket is the differential of a single rational
power times a polynomial. All catches of the same leading power have
been cleared using multiplication, so the degree bound is retained. -/
theorem primitive (hp : Bound (dir 1 l) P E) (ht : Bound (dir 1 l) T F)
    (he : 0 < E) (hd : 0 < (border P).natDegree)
    (hs : First (localJac E F P T) n h) :
    ∃ (k d : ℕ) (a : K) (g : K[X]), a ≠ 0 ∧ g ≠ 0 ∧ n+d = E*k+F ∧
      l*g.natDegree ≤ d ∧
      E*border P*derivative g - d*g*derivative (border P) = C a*border P^k*h := by
  induction n generalizing F T h with
  | zero =>
    obtain ⟨W,hw,rfl⟩ := hs.eq
    rw [pow_zero,one_mul] at hw
    have hb := congrArg border hw
    rw [border_localJac,Int.cast_natCast,Int.cast_natCast,
      mul_comm (derivative (border P))] at hb
    have hg : border T ≠ 0 := fun ht => hs.ne (by simp [← hb,ht])
    exact ⟨0,F,1,_,one_ne_zero,hg,by simp,leading_degree ht hg,by simpa using hb⟩
  | succ n ih =>
    obtain ⟨U,j,b,hb,hu,hz,hv⟩ := cancel_step hp ht he hd hs
    obtain ⟨V,m,hm,hh,hv⟩ := strip hu hz hv
    obtain ⟨k,d,a,g,ha,hg,heq,hdeg,hg'⟩ := ih hh hv
    refine ⟨k+j,d,a*b,g,mul_ne_zero ha hb,hg,by rw [mul_add]; omega,hdeg,?_⟩
    rw [hg',map_mul,pow_add]
    ring

end J2.Differential
