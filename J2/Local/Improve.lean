module

public import J2.Local.Layer

/-! # Strict decrease of the local Jacobian defect -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q V : Plane K}
  {a b E F A B L T e : ℤ} {f g j : Polynomial K}

theorem radial_mul (E F : ℤ) (P Q : Plane K) :
    radial (E+F) (P*Q) = radial E P * Q + P * radial F Q := by
  rw [radial,radial,radial,pderiv_mul,Int.cast_add]
  ring

theorem radial_pow (E : ℤ) (P : Plane K) (n : ℕ) :
    radial (n*E) (P^n) = n * P^(n-1) * radial E P := by
  rw [radial,radial,pderiv_pow,Int.cast_mul,Int.cast_natCast]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

theorem localJac_pow (E F : ℤ) (P Q : Plane K) (n : ℕ) :
    localJac E (n*F) P (Q^n) = n * Q^(n-1) * localJac E F P Q := by
  rw [localJac,localJac,radial_pow,pderiv_pow]
  ring

theorem localJac_C_mul (E F : ℤ) (P Q : Plane K) (c : K) :
    localJac E F P (C c*Q) = C c * localJac E F P Q := by
  simp only [localJac,radial,pderiv_C_mul]
  ring

theorem localJac_sub (E F : ℤ) (P Q V : Plane K) :
    localJac E F P (Q-V) = localJac E F P Q - localJac E F P V := by
  simp only [localJac,radial,map_sub]
  ring

theorem localJac_pad (h : F ≤ T) (E : ℤ) (P Q : Plane K) :
    localJac E T P (x K^(T-F).toNat * Q) =
      x K^(T-F).toNat * localJac E F P Q := by
  have hh (n : ℕ) : radial n (x K^n) = 0 := by
    rw [radial,Int.cast_natCast,scaled_diff_pow,pderiv_X_self,mul_one,sub_self]
  have he := radial_mul (↑(T-F).toNat) F (x K^(T-F).toNat) Q
  rw [hh,zero_mul,zero_add,Int.toNat_of_nonneg (sub_nonneg.mpr h),sub_add_cancel] at he
  rw [localJac,localJac,he,pderiv_mul,pderiv_pow]
  simp only [x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),mul_zero,zero_mul,zero_add]
  ring

theorem localJac_cancel {r s : ℕ} (hs : s*E ≤ T) (ht : r*F ≤ T) (c : K)
    (P Q : Plane K) :
    localJac E T P (x K^(T-r*F).toNat * Q^r - C c * (x K^(T-s*E).toNat * P^s)) =
      x K^(T-r*F).toNat * (C (r:K) * (Q^(r-1) * localJac E F P Q)) := by
  rw [localJac_sub,localJac_C_mul,localJac_pad ht,localJac_pad hs,localJac_pow,localJac_pow,
    show localJac E E P P = 0 by unfold localJac; ring,
    mul_zero,mul_zero,mul_zero,sub_zero,map_natCast,mul_assoc]

theorem Layer.rel (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) L j)
    (hlt : L < A+B+a) : RowRel A B f g := by
  have he := h.bracket k
  rw [hj.top.bound.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at he
  exact he

variable [CharZero K]

theorem layer_cancel_jac {r s : ℕ} (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) L j)
    (hr : 0 < r) (hs : s*E ≤ T) (ht : r*F ≤ T) (c : K) :
    Layer a b (E+T)
      (localJac E T P (x K^(T-r*F).toNat * Q^r - C c * (x K^(T-s*E).toNat * P^s)))
      ((↑(r-1):ℤ)*B + L) (Polynomial.C (r:K) * (g^(r-1)*j)) := by
  rw [localJac_cancel hs ht]
  have hh := ((k.pow (r-1)).mul hj).C_mul (Nat.cast_ne_zero.mpr hr.ne' : (r:K) ≠ 0)
  have he : (↑(r-1):ℤ)*F+(E+F) = E+r*F := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    ring
  rw [he] at hh
  have hh' := hh.pad (L := E+T) (by omega)
  rwa [show E+T-(E+r*F) = T-r*F by ring] at hh'

theorem local_improve (h : Layer a b E P A f) (k : Layer a b F Q B g)
    (hj : Layer a b (E+F) (localJac E F P Q) L j)
    (hb : 0 < b) (ha : 0 < A) (hf : 0 < f.natDegree)
    (hr : RowRel A (L-a-e) f j) (hlt : L < A+B+a) :
    ∃ V T B' L' g' j', Layer a b T V B' g' ∧ Layer a b (E+T) (localJac E T P V) L' j' ∧
      RowRel A (L'-a-e) f j' ∧ B'-L' < B-L ∧
      ∃ (n : ℕ) (d : K), ((n:ℤ)+1)*F ≤ T ∧ L' = (n:ℤ)*B+L ∧
        localJac E T P V =
          x K^(T-((n:ℤ)+1)*F).toNat * (C d * (Q^n * localJac E F P Q)) := by
  have he := h.rel k hj hlt
  have hB := he.nonneg ha (h.ne hb) (k.ne hb) hf
  obtain ⟨c,hc,heq⟩ := he.proportional ha (h.ne hb) (k.ne hb) hf
  let r := A.toNat
  let s := B.toNat
  have hrp : 0 < r := by unfold r; omega
  have hrs : (s:ℤ)*A = (r:ℤ)*B := by
    unfold r s
    rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hB,mul_comm]
  let T := max (r*F) (s*E)
  have ht : r*F ≤ T := le_max_left _ _
  have hs : s*E ≤ T := le_max_right _ _
  let V := x K^(T-r*F).toNat * Q^r - C c * (x K^(T-s*E).toNat * P^s)
  have hj' := layer_cancel_jac k hj hrp hs ht c
  have hdrop : Bound (inward a b) V (r*B-b*T-1) := by
    have h₁ := (k.pow r).pad ht
    have h₂ := ((h.pow s).pad hs).C_mul hc
    rw [hrs] at h₂
    change g^r = Polynomial.C c * f^s at heq
    rw [heq] at h₁
    exact h₁.drop h₂ hb
  have hn : V ≠ 0 := fun hz => hj'.top.nonzero (by change localJac E T P V = 0; simp [hz,localJac,radial])
  obtain ⟨B',g',k'⟩ := layer_exists a b T hn
  refine ⟨V,T,B',_,g',_,k',hj',?_,?_,?_⟩
  · have hrel := ((he.pow (r-1)).mul hr).C_mul (r : K)
    rwa [show (↑(r-1):ℤ)*B + (L-a-e) = (↑(r-1):ℤ)*B+L-a-e by ring] at hrel
  · have he' : (↑(r-1):ℤ)*B = (r:ℤ)*B - B := by
      rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_mul,one_mul]
    have := k'.top.le hdrop
    omega
  · refine ⟨r-1,r,?_,rfl,?_⟩
    · rwa [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_add_cancel]
    · rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_add_cancel]
      exact localJac_cancel hs ht c P Q

end J2
