module

public import J2.ClockReduction.Unit

/-! # Frobenius and the first power of the residue characteristic -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {A F ι : Type*} [Field F] {s : Finset ι} {x : ι → F} {w : ι → ℤ}
    {p : ℕ} {u v : F}

theorem Signed.injective (h : Signed s x w u (C v)) (hu : u ≠ 0) (hv : v ≠ 0) :
    Set.InjOn x s := by
  intro i hi j hj he
  by_contra hn
  have hx := h i hi
  rw [eval_C,gap,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hn,hj⟩)
    (sub_eq_zero.mpr he),mul_zero] at hx
  exact mul_ne_zero hu hv hx.symm

/-- The m-th moment vanishes, whereas the mp-th moment is the source. -/
theorem Signed.frobenius_mul [CharP F p] [Fact p.Prime] {m : ℕ}
    (h : Signed s x w u (C v)) (hv : v ≠ 0) (hm : 0 < m) (hc : s.card = m*p+1) :
    u = 0 := by
  by_contra hu
  have hh (j : ℕ) (hj : j ≤ m*p) : (∑ i ∈ s, (w i:F)*x i^j) =
      u * (C v*X^j).coeff (m*p) := by
    have ht : (C v*X^j).natDegree < s.card := by
      rw [hc,natDegree_C_mul hv,natDegree_X_pow]; omega
    have he := sum_gap (v := fun i => (w i:F)*x i^j) (c := u)
      (fun i hi => ?_) (h.injective hu hv) ht
    · rwa [hc,Nat.add_sub_cancel] at he
    rw [mul_right_comm,h i hi,eval_C,eval_mul,eval_C,eval_pow,eval_X,mul_assoc]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hl : m < m*p := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp hm
  have h₁ := congrArg (_root_.frobenius F p) (hh m hl.le)
  rw [coeff_C_mul_X_pow,ite_eq_right hl.ne',mul_zero,map_zero,map_sum] at h₁
  simp only [map_mul,map_intCast,frobenius_def,← pow_mul] at h₁
  have h₂ := hh (m*p) le_rfl
  rw [coeff_C_mul_X_pow,ite_eq_left rfl,h₁] at h₂
  exact mul_ne_zero hu hv h₂.symm

/-- When the number of positions is p+1, the first moment is zero
while the p-th moment is the source. Frobenius identifies these. -/
theorem Signed.frobenius [CharP F p] [Fact p.Prime]
    (h : Signed s x w u (C v)) (hv : v ≠ 0) (hc : s.card = p+1) : u = 0 := by
  exact h.frobenius_mul (p := p) hv (by decide : 0 < 1) (by simpa using hc)

variable [CommRing A] [IsDomain A] [IsLocalRing A] [CharP (ResidueField A) p] [Fact p.Prime]
    {y : ι → A} {c : A} {V : Polynomial A} {b : ResidueField A}

omit [Fact p.Prime] in
theorem unit_prime {m : ℤ} {d : A} (hc : c ≠ 0) (hd : IsUnit d) (he : (m:A) = c*d)
    (hm : m.natAbs < p*p) (hr : residue A c = 0) :
    ∃ t : A, IsUnit t ∧ c = (p:A)*t := by
  have hm' : (m:ResidueField A) = 0 := by rw [← map_intCast (residue A),he,map_mul,hr,zero_mul]
  obtain ⟨j,rfl⟩ := (CharP.intCast_eq_zero_iff _ p m).mp hm'
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hm
  have hl := Nat.lt_of_mul_lt_mul_left hm
  have hj : j ≠ 0 := by
    intro hz
    rw [hz,mul_zero,Int.cast_zero] at he
    exact mul_ne_zero hc hd.ne_zero he.symm
  have hu : IsUnit (j:A) := by
    rw [← residue_ne_zero_iff_isUnit,map_intCast,Ne,CharP.intCast_eq_zero_iff _ p,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj)) hl
  obtain ⟨e,rfl⟩ := hd
  refine ⟨(j:A)*↑e⁻¹,hu.mul e⁻¹.isUnit,?_⟩
  rw [Int.cast_mul,Int.cast_natCast] at he
  rw [← mul_assoc,he,Units.mul_inv_cancel_right]

theorem Signed.prime (h : Signed s y w c V) (hi : Set.InjOn y s)
    (hb : V.map (residue A) = C b) (bn : b ≠ 0)
    (hs : Spread s (red y)) (hp : s.card ≤ p+1)
    (hw : ∀ i ∈ s, (w i).natAbs < p) (hc : c ≠ 0) (hr : residue A c = 0) :
    ∃ t : A, IsUnit t ∧ c = (p:A)*t := by
  obtain ⟨a,_,d,hd,he⟩ := h.unit hi hb bn hs hp
  apply unit_prime hc hd he _ hr
  have hl := hs.small a
  have ht := Finset.abs_sum_le_sum_abs w (fibre s (red y) a)
  have hu := Finset.sum_le_card_nsmul (fibre s (red y) a) (fun i => |w i|)
    ((p:ℤ)-1) (by
      intro i h'
      have hi := hw i (mem_fibre.mp h').1
      rw [Int.abs_eq_natAbs]
      omega)
  have hq := (Fact.out : p.Prime).pos
  have hv : (↑(fibre s (red y) a).card : ℤ) ≤ (p:ℤ) := by omega
  rw [nsmul_eq_mul] at hu
  rw [Int.abs_eq_natAbs] at ht
  have ha := mul_le_mul_of_nonneg_right hv (by omega : 0 ≤ (p:ℤ)-1)
  have hi : (↑(∑ i ∈ fibre s (red y) a, w i).natAbs : ℤ) < (p:ℤ)*p := by
    rw [mul_sub (p:ℤ) (p:ℤ) 1,mul_one] at ha
    omega
  exact_mod_cast hi

theorem Signed.scale_prime (h : Signed s y w c (C 1)) (hi : Set.InjOn y s)
    (hs : Spread s (red y)) (hp : s.card = p+1)
    (hw : ∀ i ∈ s, (w i).natAbs < p) (hc : c ≠ 0) :
    ∃ t : A, IsUnit t ∧ c = (p:A)*t := by
  have hh := h.map (residue A)
  rw [Polynomial.map_C,map_one] at hh
  exact h.prime hi (by rw [Polynomial.map_C,map_one]) one_ne_zero hs hp.le hw hc
    (hh.frobenius one_ne_zero hp)

theorem Signed.weight_dvd (h : Signed s y w c (C 1)) (hi : Set.InjOn y s)
    (hp : s.card = p+1) {z : ResidueField A} (hz : z ∈ s.image (red y)) :
    (p:ℤ) ∣ ∑ i ∈ fibre s (red y) z, w i := by
  obtain ⟨_,_,_,he,_,_⟩ := h.restrict hi (by rw [Polynomial.map_C,map_one]) one_ne_zero hz
  have hh := h.map (residue A)
  rw [Polynomial.map_C,map_one] at hh
  rw [← CharP.intCast_eq_zero_iff (ResidueField A) p,← map_intCast (residue A),he,
    map_mul,hh.frobenius one_ne_zero hp,zero_mul]

end J2.ClockReduction
