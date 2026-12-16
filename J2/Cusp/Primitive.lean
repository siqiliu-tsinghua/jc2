module

public import J2.Cusp.Sum

/-! # The primitive from the vertical Wronskian -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}

open scoped Classical

theorem cancel (hg : G ≠ 0) (ho : G.rootMultiplicity z = k)
    (hd : (X-C z)^(2*k+1) ∣ G*B-C c*(G*A)) :
    (X-C z)^k ∣ A*derivative B-B*derivative A := by
  have ht : (X-C z)^(k+1) ∣ B-C c*A := by
    by_cases hx : B-C c*A = 0
    · rw [hx]; exact dvd_zero _
    have hy := mul_ne_zero hg hx
    rw [show G*B-C c*(G*A) = G*(B-C c*A) by ring,← le_rootMultiplicity_iff hy,
      rootMultiplicity_mul hy,ho] at hd
    exact (le_rootMultiplicity_iff hx).mp (by omega)
  have hu := pow_sub_one_dvd_derivative_of_pow_dvd ht
  rw [Nat.add_sub_cancel] at hu
  have hv : (X-C z)^k ∣ B-C c*A := dvd_trans (pow_dvd_pow _ (by omega)) ht
  rw [show A*derivative B-B*derivative A =
      A*derivative (B-C c*A)-(B-C c*A)*derivative A by
    rw [map_sub,derivative_mul,derivative_C]
    ring]
  exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hv _)

theorem wronskian [IsAlgClosed K] (hp : f ≠ 0) (hq : g ≠ 0) (hc : Contact f g)
    (hG : G = gcd f g) (hA : f = G*A) (hB : g = G*B) :
    G ∣ A*derivative B-B*derivative A := by
  have hg := left_ne_zero_of_mul (hA.symm.trans_ne hp)
  by_cases hz : A*derivative B-B*derivative A = 0
  · rw [hz]; exact dvd_zero _
  apply (IsAlgClosed.splits G).dvd_of_roots_le_roots hg
  rw [Multiset.le_iff_count]
  intro z
  rw [count_roots,count_roots,le_rootMultiplicity_iff hz]
  by_cases h : G.rootMultiplicity z = 0
  · rw [h,pow_zero]; exact one_dvd _
  obtain ⟨c,he⟩ := hc z _ ((order_common hp hq _).trans (congrArg (rootMultiplicity z) hG.symm))
    (Nat.pos_of_ne_zero h)
  rw [hA,hB] at he
  rcases he with he|he
  · exact cancel hg rfl he
  rw [← neg_sub (B*derivative A)]
  exact dvd_neg.mpr (cancel hg rfl he)

theorem eliminate (hp : derivative p = G*A) (hq : derivative q = G*B)
    (he : 2*p*B-3*q*A = C c) (hn : c ≠ 0) (hw : G ∣ A*derivative B-B*derivative A) :
    G ∣ derivative A := by
  have ht := congrArg derivative he
  rw [map_sub,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
    derivative_C,hp,hq] at ht
  norm_num at ht
  obtain ⟨T,hT⟩ := hw
  refine ⟨C c⁻¹*(A^2*B-2*p*T),?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [mul_left_comm (C c) G,← mul_assoc (C c),← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  linear_combination -derivative A*he + A*ht - 2*p*hT

variable [CharZero K]

theorem quadratic (hp : derivative p = G*A) (hn : derivative p ≠ 0)
    (hd : p.natDegree = 2*b) (hb : 2 ≤ b) (hg : G.natDegree = b-1)
    (ha : G ∣ derivative A) :
    ∃ u v : K, u ≠ 0 ∧ A.natDegree = b ∧ p = C u*A^2+C v := by
  have hh := hp.symm.trans_ne hn
  have h₁ := congrArg natDegree hp
  rw [natDegree_derivative,hd,natDegree_mul (left_ne_zero_of_mul hh)
    (right_ne_zero_of_mul hh),hg] at h₁
  have h₂ : A.natDegree = b := by omega
  obtain ⟨T,hT⟩ := ha
  have hr := hT.symm.trans_ne (derivative_ne_zero.mpr (by omega))
  have h₃ := congrArg natDegree hT
  rw [natDegree_derivative,h₂,natDegree_mul (left_ne_zero_of_mul hr)
    (right_ne_zero_of_mul hr),hg] at h₃
  let t := T.coeff 0
  have he : T = C t := eq_C_of_natDegree_eq_zero (by omega)
  have ht : t ≠ 0 := fun h => right_ne_zero_of_mul hr (by rw [he,h,map_zero])
  let u := (2*t)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) ht)
  have hu' : C u*2*C t = 1 := by
    rw [mul_assoc,← map_ofNat C (n := 2),← map_mul,← map_mul,inv_mul_cancel₀
      (mul_ne_zero (two_ne_zero' K) ht),map_one]
  have hz : derivative (p-C u*A^2) = 0 := by
    rw [map_sub,derivative_mul,derivative_C,derivative_pow,hT,hp,he]
    rw [Nat.cast_ofNat,map_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
    linear_combination -G*A*hu'
  exact ⟨u,_,hu,h₂,sub_eq_iff_eq_add'.mp (eq_C_of_derivative_eq_zero hz)⟩

end J2.Cusp
