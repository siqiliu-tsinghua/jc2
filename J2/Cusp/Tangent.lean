module

public import J2.Pivot.Groups
public import J2.Coefficients.Plane
public import J2.Univariate.Change
public import J2.Local.Pure

/-! # The first two weights of a smooth or nondegenerate critical point -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}

def Simple (p : Polynomial K) : Prop := ∃ z : K, p.rootMultiplicity z = 1

theorem simple_low [IsAlgClosed K] (hp : p.natDegree ≤ 2)
    (ht : p.coeff 1 ^ 2 ≠ 4 * p.coeff 0 * p.coeff 2) : Simple p := by
  have hd : 0 < p.natDegree := by
    by_contra! h
    have h₁ := coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 1)
    have h₂ := coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2)
    simp [h₁,h₂] at ht
  have hn := ne_zero_of_natDegree_gt hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree hn]
    exact_mod_cast hd.ne')
  have h₁ := (rootMultiplicity_pos hn).mpr hz
  have h₂ := order_le_degree p z
  refine ⟨z,?_⟩
  by_contra h
  obtain ⟨c,_,hc⟩ := full_multiplicity hn (by omega : p.natDegree = 2)
    (by omega : p.rootMultiplicity z = 2)
  apply ht
  rw [hc,show (X-C z)^2 = X^2-C (2*z)*X+C (z^2) by rw [map_mul,map_ofNat,map_pow]; ring]
  simp only [coeff_C_mul,coeff_add,coeff_sub,coeff_X_pow,coeff_C,coeff_X]
  norm_num
  ring

theorem slope_eq [CharZero K] {F H : Plane K} {v : Weight}
    (hF : MvPolynomial.IsWeightedHomogeneous v F (-(m:ℤ)))
    (hH : MvPolynomial.IsWeightedHomogeneous v H (-(n:ℤ)))
    (hw : v 1 ≠ 0) (hf : F ≠ 0) (hg : H ≠ 0) (hp : Simple (profile 0 F))
    (hm : 0 < m) (hn : 0 < n) (hlt : n < 2*m) (hj : jac F H = 0) :
    ∃ u : K, u ≠ 0 ∧ H = MvPolynomial.C u * F := by
  obtain ⟨z,hz⟩ := hp
  obtain ⟨c,hc,he⟩ := proportional_powers (r := m) (s := n) hF hH hf hg hj
    (by simp only [nsmul_eq_mul]; ring) (by simp [hm.ne',hn.ne'])
  have hp' := profile_ne hF (by decide : (0:Fin 2) ≠ 1) hw hf
  have hq' := profile_ne hH (by decide : (0:Fin 2) ≠ 1) hw hg
  have hu := congrArg (fun T => (profile 0 T).rootMultiplicity z) he
  have hh : profile 0 (MvPolynomial.C c : Plane K) = C c := MvPolynomial.aeval_C _ _
  simp only [map_pow,map_mul,hh,order_pow hq',rootMultiplicity_mul
    (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hp')),rootMultiplicity_C,
    order_pow hp',hz,zero_add,mul_one] at hu
  have hd : m ∣ n := ⟨_,hu.symm⟩
  have h₁ := Nat.le_of_dvd hn hd
  have heq : n = m := by
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < n-m) (Nat.dvd_sub hd (dvd_refl m))
    omega
  rw [heq] at hH
  exact proportional_of_jac_zero hF hH (by omega) hf hg hj

theorem at_weight (he : w*i+j = m) :
    (profile 0 (face (inward 1 w) (-(m:ℤ)) P)).coeff i = entry P i j := by
  have ht : wt (inward 1 w) (idx i j) = -(m:ℤ) := by
    rw [wt_inward,idx_left,idx_right,one_mul,← Nat.cast_mul,← Nat.cast_add,he]
  have hh := profile_coeff (homogeneous_face _ _ P) (by decide : (0:Fin 2) ≠ 1)
    (by rw [inward_one]; decide) ht
  rw [idx_left] at hh
  exact hh.trans (entry_face ht)

theorem beyond (he : m < w*i) :
    (profile 0 (face (inward 1 w) (-(m:ℤ)) P)).coeff i = 0 := by
  by_contra hn
  obtain ⟨v,hv,hvi⟩ := profile_hit hn
  have hh := (mem_face_iff.mp hv).2
  rw [wt_inward,hvi,← Nat.cast_mul] at hh
  omega

variable [CharZero K]

theorem high (hw : 0 < w) (hm : 0 < m) (hw' : m ≤ w+1) (hl : 2*m ≤ d*w)
    (hp : Top (inward 1 w) P (-(m:ℤ))) (hn : entry P 0 m ≠ 0)
    (hs : Simple (profile 0 (face (inward 1 w) (-(m:ℤ)) P)))
    (hq : entry Q 0 0 = 0) (hz : entry Q 0 m = 0) (hj : J ≠ 0)
    (he : jac P Q = MvPolynomial.C J*x K^d) :
    Bound (inward 1 w) Q (-(2*(m:ℤ))) := by
  intro u hu
  by_contra! hlt
  have hq' : Q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨_,hu⟩
  obtain ⟨a,ha⟩ := top_exists (inward 1 w) hq'
  obtain ⟨v,hv,hva⟩ := ha.realized
  have hn' : a < 0 := by
    have hnn : entry Q (v 0) (v 1) ≠ 0 := by
      rw [entry,idx_eta]
      exact MvPolynomial.mem_support_iff.mp hv
    have hc : 0 < w*v 0+v 1 := by
      by_contra! h
      have : v 0 = 0 := (Nat.eq_zero_of_not_pos fun h' => by
        have := Nat.mul_pos hw h'
        omega)
      exact hnn (by rw [this,show v 1 = 0 by omega,hq])
    rw [wt_inward,one_mul,← Nat.cast_mul,← Nat.cast_add] at hva
    omega
  let n := (-a).toNat
  have han : a = -(n:ℤ) := by unfold n; omega
  have hu' := ha.bound _ hu
  rw [han] at ha
  have hh := hp.bound.face_jac ha.bound
  have hg := (top_C_X_pow (inward 1 w) hj d).bound
  rw [he,hg.face_zero (by rw [inward_zero,inward_one,mul_neg,← Nat.cast_mul]; omega)] at hh
  obtain ⟨c,hc,hc'⟩ := slope_eq (homogeneous_face _ _ _) (homogeneous_face _ _ _)
    (by rw [inward_one]; decide) hp.ne ha.ne hs hm (by omega) (by omega) hh.symm
  have ht : n = m := by
    obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr ha.ne
    have h₁ := (mem_face_iff.mp hv).2
    rw [hc'] at hv
    have h₂ := wt_eq_of_mem ((homogeneous_face _ _ P).C_mul c) hv
    omega
  rw [ht] at hc'
  have h₁ := congrArg (fun T => entry T 0 m) hc'
  have h₂ : wt (inward 1 w) (idx 0 m) = -(m:ℤ) := by simp [wt_inward]
  simp only [entry_scale,entry_face h₂,hz] at h₁
  exact mul_ne_zero hc hn h₁.symm

end J2.Cusp
