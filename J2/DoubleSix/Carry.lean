module

public import J2.Residue.ReadZoom
public import J2.Residue.UnitLeading

/-! # Carrying weighted powers through a local change of scale -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

/-- The auxiliary factor is transported together with any power of Q. -/
theorem carry (h : Value P (G*Q^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) :
    ∃ W, Value U (W*V^p) m N i v ∧ border W = border G := by
  induction path with
  | refl => exact ⟨G,h,rfl⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨W,hw,he⟩ := ih
    have hh := hw.shift hm t.ap z
    rw [map_mul,map_pow] at hh
    exact ⟨_,hh,(border_shear W t.ap z).trans he⟩

theorem focus_value {a b : ℕ} (h : Value P (G*Q^p) m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hg : zoom a b G = x K^d*R)
    (hi : j+(d+a*n*p) = b*i+a*(m-1)) (hn : a*m+(d+a*n*p+M) ≤ b*N) :
    AtIndex (focus a b m P) (R*(focus a b n Q)^p) m M j v := by
  refine h.zoom_to hm ha hb hp (n := d+a*n*p) ?_ hi hn
  rw [focus,← Nat.cast_mul]
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_pow,hg,zoom_eq hq,mul_pow,← pow_mul,pow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem read {a b : ℕ} (h : Value P (G*Q^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) U (-((a:ℤ)*m)))
    (hq : Bound (inward a b) V (-((a:ℤ)*n)))
    (hi : b*i+a*(m-1) = a*(p*n)) (hn : a*m+(a*(p*n)+1) ≤ b*N)
    (hd : (initialCol U a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(initialCol U a b m).coeff m ∧
      initialCol U a b m ∣ C ((border G).eval 0)*(initialCol V a b n)^p-R := by
  obtain ⟨W,hw,he⟩ := carry h hm path
  have hg : Bound (inward a b) W (-((a:ℤ)*↑(0:ℕ))) := by simpa using nonpos W a b
  obtain ⟨hu,hl⟩ := hg.initial_mul (hq.inward_power p)
  rw [zero_add] at hu hl
  obtain ⟨R,hR,hr,hdiv⟩ := hw.leading hm ha hb hp hu hi hn hd
  have ht : initialCol W a b 0 = C ((border G).eval 0) := by
    rw [← he]
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W ha hb)
  rw [hl,ht,hq.initial_power] at hdiv
  exact ⟨R,hR,hr,hdiv⟩

theorem mute (ha : A.natDegree = m) (hm : 0 < m)
    (ht : T.degree < m) (hr : T.coeff (m-1) = v*A.coeff m)
    (hd : A ∣ C z*B-T) (hz : z = 0) : v = 0 := by
  rw [hz,map_zero,zero_mul,zero_sub,dvd_neg] at hd
  have hT : T = 0 := by
    by_contra hn
    have := (natDegree_lt_iff_degree_lt hn).mpr ht
    have := natDegree_le_of_dvd hd hn
    omega
  have hn : A.coeff m ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; rw [natDegree_zero] at ha; omega)
  rw [hT,coeff_zero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_right hn

theorem divide (ht : T.degree < m) (hr : T.coeff (m-1) = 0)
    (hd : A ∣ C z*B-T) (hz : z ≠ 0) :
    ∃ R : K[X], R.degree < m ∧ R.coeff (m-1) = 0 ∧ A ∣ B-R := by
  refine ⟨T*C z⁻¹,by rw [degree_mul_C (inv_ne_zero hz)]; exact ht,
    by rw [coeff_mul_C,hr,zero_mul],?_⟩
  convert dvd_mul_of_dvd_left hd (C z⁻¹) using 1
  rw [sub_mul,mul_right_comm,← map_mul,mul_inv_cancel₀ hz,map_one,one_mul]

end J2.DoubleSix
