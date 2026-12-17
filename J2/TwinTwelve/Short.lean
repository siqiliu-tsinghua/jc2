module

public import J2.TwinTwelve.Degree

/-! # Using a short quotient remainder to recover the quadratic generator -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B D L T W p q u r R V : K[X]} {a b c d e k l s t : K} {m n i : ℕ}

/- A missing seventh coefficient in the remainder gives a very
short square approximation and a constant next correction. -/
omit [CharZero K] in
theorem division (hp : p.natDegree = 8) (hq : q.natDegree = 12)
    (hd : (q^2-p^3).natDegree ≤ 10) (hr : R.natDegree ≤ 6) (he : q = p*T+R) :
    T.natDegree = 4 ∧ ∃ r : K[X], ∃ v : K, r.natDegree ≤ 2 ∧
      p = T^2+r ∧ 2*q = 2*T^3+3*T*r+C v := by
  have ht : T.natDegree = 4 := by
    have hd' : (p*T).natDegree = 12 := by
      rw [show p*T = q-R by rw [he,add_sub_cancel_right]]
      exact (natDegree_sub_eq_left_of_natDegree_lt (by omega : R.natDegree < q.natDegree)).trans hq
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))
      (right_ne_zero_of_mul (ne_zero_of_natDegree_gt (by omega : 0 < (p*T).natDegree))),hp] at hd'
    omega
  let r := p-T^2
  have ep : p = T^2+r := by unfold r; ring
  have hb : (2*T*R-p*r).natDegree ≤ 4 := by
    apply bound_of_mul hp (by decide)
    rw [show p*(2*T*R-p*r) = (q^2-p^3)-R^2 by dsimp [r]; rw [he]; ring]
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by rw [natDegree_pow]; omega))
  have h₂ : r.natDegree ≤ 2 := by
    apply bound_of_mul hp (by decide)
    have hh := natDegree_sub_le (2*T*R) (2*T*R-p*r)
    rw [sub_sub_cancel] at hh
    exact hh.trans (max_le (by compute_degree; omega) (by omega))
  have hh : (2*R-T*r).natDegree ≤ 0 := by
    apply bound_of_mul ht (by decide)
    rw [show T*(2*R-T*r) = (2*T*R-p*r)+r^2 by rw [ep]; ring]
    exact natDegree_add_le_of_degree_le hb (by rw [natDegree_pow]; omega)
  refine ⟨ht,r,(2*R-T*r).coeff 0,h₂,ep,?_⟩
  exact show 2*q = 2*T^3+3*T*r+C ((2*R-T*r).coeff 0) by
    rw [← eq_C_of_natDegree_le_zero hh,he,ep]
    ring

def quarticRow (T r : K[X]) (v k l : K) := C k*(4*C v*T-3*r^2+C l)
def tailRow (T r : K[X]) (v k l d : K) :=
  C k*(6*C v*T*r-4*r^3+C v^2+C l*r+C d)

omit [CharZero K] in
theorem decompose (ep : p = T^2+r) (eq : 2*q = 2*T^3+3*T*r+C c)
    (eu : u = C k*(4*(q^2-p^3)+C l*p+C d)) :
    u = T^2*quarticRow T r c k l+tailRow T r c k l d := by
  rw [eu,ep,quarticRow,tailRow]
  linear_combination C k*(2*q+(2*T^3+3*T*r+C c))*eq

omit [CharZero K] in
theorem row_degree (hu : u.natDegree = 10) (ht : T.natDegree = 4)
    (hs : R.natDegree ≤ 6) (eu : u = T^2*B+R) : B.natDegree = 2 := by
  have hh : (T^2*B).natDegree = 10 := by
    rw [show T^2*B = u-R by rw [eu,add_sub_cancel_right]]
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega : R.natDegree < u.natDegree)).trans hu
  have hn := ne_zero_of_natDegree_gt (show 0 < (T^2*B).natDegree by omega)
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_pow,ht] at hh
  omega

theorem recover_square (hk : k ≠ 0) (he : B = quarticRow T r c k l) :
    r^2 = C ((3*k)⁻¹)*(C (4*k*c)*T+C (k*l)-B) := by
  apply mul_left_cancel₀ (C_ne_zero.mpr (show 3*k ≠ 0 from mul_ne_zero (by norm_num) hk))
  rw [← mul_assoc (C (3*k)) (C _),← map_mul,mul_inv_cancel₀ (mul_ne_zero (by norm_num) hk),map_one,one_mul,
    he,quarticRow]
  simp only [map_mul,map_ofNat]
  ring

theorem force_remainder [IsAlgClosed K] (hk : k ≠ 0)
    (he : B = quarticRow T r c k l) (ht : T = C s*(B^2+C a*B)+C t)
    (hb : B.natDegree = 2) (hr : r.natDegree = 2) : Through B r := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((3*k)⁻¹*(4*k*c)*s) (by decide : 0 < 2)
  have hd : (r^2-(C x*B)^2).natDegree ≤ 2 := by
    rw [recover_square hk he,mul_pow,← map_pow,hx,ht]
    have eq : C ((3*k)⁻¹)*(C (4*k*c)*(C s*(B^2+C a*B)+C t)+C (k*l)-B)-
        C ((3*k)⁻¹*(4*k*c)*s)*B^2 =
        C ((3*k)⁻¹)*(C (4*k*c)*(C s*(C a*B)+C t)+C (k*l)-B) := by
      simp only [map_mul]
      ring
    rw [eq]
    compute_degree
    omega
  obtain ⟨y,z,hy⟩ := binary hr hd
  rw [hy]
  exact ((Through.const B y).mul ((Through.const B x).mul (.base B))).add (.const _ _)

omit [CharZero K] in
theorem Through.trial_even (hp : Through B p) (hu : Through B u)
    (hb : B.natDegree = 2) (a b : K) : (trial p u a b).natDegree ≠ 35 :=
  Through.even ((((hu.pow 4).sub (hp.pow 5)).add
    (((Through.const B a).mul hp).mul (hu.pow 3))).add
    (((Through.const B b).mul (hp.pow 2)).mul (hu.pow 2))) hb

theorem small_remainder (hk : k ≠ 0) (ht : T.natDegree = 4) (hr : r.natDegree ≤ 1)
    (hb : B.natDegree = 2) (he : B = quarticRow T r c k l) : c = 0 := by
  by_contra hc
  have hd : (C (4*k*c)*T).natDegree ≤ 2 := by
    rw [show C (4*k*c)*T = B+C k*(3*r^2-C l) by
      rw [he,quarticRow]; simp only [map_mul,map_ofNat]; ring]
    compute_degree
    omega
  rw [natDegree_C_mul (mul_ne_zero (mul_ne_zero (by norm_num) hk) hc)] at hd
  omega

theorem short_impossible [IsAlgClosed K] (hp : p.natDegree = 8) (hq : q.natDegree = 12)
    (hu : u.natDegree = 10) (hk : k ≠ 0) (eu : u = C k*(4*(q^2-p^3)+C l*p+C d))
    (h : (trial p u a b).natDegree = 35) (hs : R.natDegree ≤ 6) (eq : q = p*L+R) :
    False := by
  have hd : (q^2-p^3).natDegree ≤ 10 := by
    have hv := hu
    rw [eu,natDegree_C_mul hk] at hv
    have hh := natDegree_sub_le (4*(q^2-p^3)+C l*p+C d) (C l*p+C d)
    have ht : (C (4:K)*(q^2-p^3)).natDegree ≤ 10 := by
      rw [map_ofNat]
      rw [add_assoc,add_sub_cancel_right] at hh
      exact hh.trans (max_le (by rw [← add_assoc,hv]) (by compute_degree; omega))
    rwa [natDegree_C_mul (by norm_num)] at ht
  obtain ⟨ht,r,v,hr,ep,eq'⟩ := division hp hq hd hs eq
  let B := quarticRow L r v k l
  let W := tailRow L r v k l d
  have hw : W.natDegree ≤ 6 := by unfold W tailRow; compute_degree; omega
  have he : u = L^2*B+W := decompose ep eq' eu
  have hb := row_degree hu ht hw he
  obtain ⟨s,t,hT⟩ := force_quartic hp hu ht hb hr hw ep he h
  have hL : Through B L := by
    rw [hT]
    exact ((Through.const _ _).mul (((Through.base B).pow 2).add
      ((Through.const _ _).mul (.base _)))).add (.const _ _)
  rcases hr.eq_or_lt with hr|hr
  · have hR := force_remainder hk (show B = quarticRow L r v k l from rfl) hT hb hr
    have hP : Through B p := by rw [ep]; exact (hL.pow 2).add hR
    have hW : Through B W := by
      have hc (n : ℕ) : Through B (n:K[X]) := by
        rw [← map_natCast (C : K →+* K[X])]
        exact .const _ _
      unfold W tailRow
      apply (Through.const B k).mul
      have hc₆ : Through B (6:K[X]) := hc 6
      have hc₄ : Through B (4:K[X]) := hc 4
      exact ((((((hc₆.mul (.const _ v)).mul hL).mul hR).sub (hc₄.mul (hR.pow 3))).add
        ((Through.const B v).pow 2)).add ((Through.const B l).mul hR)).add (.const _ d)
    rw [he] at h
    exact hP.trial_even (((hL.pow 2).mul (.base _)).add hW) hb a b h
  have hv := small_remainder hk ht (by omega : r.natDegree ≤ 1) hb
    (show B = quarticRow L r v k l from rfl)
  have hw' : W.natDegree ≤ 4 := by
    unfold W tailRow
    rw [hv,map_zero,mul_zero,zero_mul,zero_mul]
    compute_degree
    omega
  have hh := trial_shift hp (by rw [natDegree_pow,ht]) hu (by omega : r.natDegree ≤ 2)
    hw' ep he (by compute_degree; omega) h
  exact (hL.pow 2).trial_even ((hL.pow 2).mul (.base _)) hb a b hh

end J2.TwinTwelve
