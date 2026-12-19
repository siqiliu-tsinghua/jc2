module

public import J2.Octuple380.Quotient

/-! # Simultaneous monic normalization of the three rows -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

structure Normal (A D U B W L V : K[X]) (a b J : K) : Prop where
  da : A.natDegree = 9
  dd : D.natDegree = 15
  du : U.natDegree = 19
  db : B.natDegree ≤ 7
  dw : W.natDegree ≤ 5
  dl : L.natDegree ≤ 11
  a9 : A.coeff 9 = 1
  d15 : D.coeff 15 = 1
  u19 : U.coeff 19 = 1
  a0 : A.coeff 0 = 0
  a1 : A.coeff 1 ≠ 0
  d0 : D.coeff 0 = 0
  d1 : D.coeff 1 = 0
  u0 : U.coeff 0 = b
  cube : X^3 ∣ L
  square : 3*W.coeff 5 = B.coeff 7^2
  jn : J ≠ 0
  angle : br 3 5 A D = C J*X^2
  first : br 3 7 A (X^2*U) = 6*C b*A*X-7*B*X^2
  second : br 1 3 A L = forcing A B W a b
  quotient : A*V = L+X^2*derivative A*U^2

theorem System.first_eq (h : System A D B I W H J a b)
    (hr : resp A D B I = C J*X^2*U) :
    br 3 7 A (X^2*U) = 6*C b*A*X-7*B*X^2 := by
  have he := h.one
  rw [hr,mul_assoc (C J),br,derivative_C_mul] at he
  apply mul_left_cancel₀ (C_ne_zero.mpr h.jn)
  rw [br]
  simp only [map_mul C,map_ofNat] at he
  linear_combination he

variable [CharZero K]

theorem System.normal (h : System A D B I W H J a b) :
    ∃ A D U B W L V : K[X], ∃ a b J, Normal A D U B W L V a b J := by
  obtain ⟨U,du,hb,hu⟩ := h.response
  obtain ⟨L,l,dl,hl⟩ := h.low
  obtain ⟨V,hv⟩ := h.quotient hl hu
  have top {P : K[X]} {n : ℕ} (hp : P.natDegree = n) (hn : 0 < n) : P.coeff n ≠ 0 := by
    rw [← hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  let r := (A.coeff 9)⁻¹
  let s := (D.coeff 15)⁻¹
  let t := (U.coeff 19)⁻¹
  let j := J⁻¹
  have hr : r*A.coeff 9 = 1 := inv_mul_cancel₀ (top h.da (by decide))
  have hs : s*D.coeff 15 = 1 := inv_mul_cancel₀ (top h.dd (by decide))
  have ht : t*U.coeff 19 = 1 := inv_mul_cancel₀ (top du (by decide))
  have hj : C j*C J = 1 := by rw [← map_mul,show j*J = 1 from inv_mul_cancel₀ h.jn,map_one]
  have rn := left_ne_zero_of_mul (hr.trans_ne one_ne_zero)
  have sn := left_ne_zero_of_mul (hs.trans_ne one_ne_zero)
  have tn := left_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  refine ⟨C r*A,C s*D,C t*U,C (r*t)*B,C (r*t^2)*W,C (r*t^2*j)*L,C (t^2*j)*V,
    t^2*a,t*b,r*s*J,?_⟩
  constructor
  · rw [natDegree_C_mul rn,h.da]
  · rw [natDegree_C_mul sn,h.dd]
  · rw [natDegree_C_mul tn,du]
  · exact (natDegree_C_mul_le ..).trans h.db.le
  · exact (natDegree_C_mul_le ..).trans h.dw
  · exact (natDegree_C_mul_le ..).trans dl
  · rwa [coeff_C_mul]
  · rwa [coeff_C_mul]
  · rwa [coeff_C_mul]
  · rw [coeff_C_mul,h.a0,mul_zero]
  · rw [coeff_C_mul]; exact mul_ne_zero rn h.linear
  · rw [coeff_C_mul,h.d0,mul_zero]
  · rw [coeff_C_mul,h.d1,mul_zero]
  · rw [coeff_C_mul,hb]
  · exact dvd_mul_of_dvd_right (h.low_cube hl) _
  · rw [coeff_C_mul,coeff_C_mul]
    linear_combination r^2*t^2*h.square - 3*r*t^2*W.coeff 5*hr
  · exact mul_ne_zero (mul_ne_zero rn sn) h.jn
  · have he := h.angle
    rw [br] at he
    rw [br,derivative_C_mul,derivative_C_mul,map_mul C,map_mul C]
    linear_combination C r*C s*he
  · have he := h.first_eq hu
    rw [br] at he
    rw [mul_left_comm (X^2),br,derivative_C_mul,derivative_C_mul,map_mul C,map_mul C]
    linear_combination C r*C t*he
  · have he := h.low_eq hl
    rw [br] at he
    rw [br,derivative_C_mul,derivative_C_mul]
    have hf : forcing (C r*A) (C (r*t)*B) (C (r*t^2)*W) (t^2*a) (t*b) =
        C r^2*C t^2*forcing A B W a b := by
      simp only [forcing,map_mul C,map_pow C]; ring
    rw [hf,map_mul C,map_mul C,map_pow C]
    linear_combination C r^2*C t^2*C j*he + C r^2*C t^2*forcing A B W a b*hj
  · simp only [map_mul,map_pow,derivative_C_mul]
    linear_combination C r*C t^2*C j*hv + C r*C t^2*X^2*derivative A*U^2*hj

end J2.Octuple380
