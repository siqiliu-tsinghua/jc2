module

public import J2.DoubleSix.Carry
public import J2.Poles.TriplePair

/-! # Detecting leading residues of the quotient and its square -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


/-- A local leading moment at the terminal slope cannot vanish. -/
def Detects (K : Type*) [Field K] (k b p : ℕ) : Prop :=
  ∀ {A B R : K[X]} {J : K}, EndForm 3 4 k b A B 1 J → J ≠ 0 →
    R.degree < ↑(p*(3*k):ℕ) → R.coeff (p*(3*k)-1) = 0 → A^p ∣ B^p-R → False

open GD in
theorem Detects.raw (h : Detects K k q p) (hk : 0 < k)
    (ha : A.natDegree = 3*k) (hb : B.natDegree = 4*k)
    (h₁ : ∀ j ≤ 3*k, ¬ q ∣ 3*k-j → A.coeff j = 0)
    (h₂ : ∀ j ≤ 4*k, ¬ q ∣ 4*k-j → B.coeff j = 0)
    (hj : 3*A*derivative B-4*derivative A*B = C J) (hn : J ≠ 0)
    (hr : T.degree < ↑(p*(3*k):ℕ)) (he : T.coeff (p*(3*k)-1) = 0)
    (hd : A^p ∣ B^p-T) : False := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; omega
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₃ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hA)
  have h₄ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hf : EndForm 3 4 k q (unitLeading A) (unitLeading B) 1 (J*a*b) := by
    refine ⟨(unit_degree hA).trans ha,(unit_degree hB).trans hb,?_,?_,?_,?_,?_⟩
    · simpa only [one_pow,unit_degree hA,ha] using (unit_monic hA).coeff_natDegree
    · simpa only [one_pow,unit_degree hB,hb] using (unit_monic hB).coeff_natDegree
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₁ j hj h,zero_mul]
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₂ j hj h,zero_mul]
    change 3*(A*C a)*derivative (B*C b)-4*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    linear_combination C a*C b*hj
  refine h (R := T*C (b^p)) hf (by simp [hn,h₃,h₄])
    (by rwa [degree_mul_C (pow_ne_zero _ h₄)]) (by rw [coeff_mul_C,he,zero_mul]) ?_
  obtain ⟨W,hW⟩ := hd
  have hu : C (a^p)*C (a^p)⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero _ h₃),map_one]
  refine ⟨C (a^p)⁻¹*W*C (b^p),?_⟩
  change (B*C b)^p - T*C (b^p) = (A*C a)^p*(C (a^p)⁻¹*W*C (b^p))
  rw [mul_pow,mul_pow,← map_pow,← map_pow]
  linear_combination C (b^p)*hW - A^p*W*C (b^p)*hu

theorem carry_power (h : Value (P^p) (G*Q^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) :
    ∃ W, Value (U^p) (W*V^p) m N i v ∧ border W = border G := by
  induction path with
  | refl => exact ⟨G,h,rfl⟩
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨W,hw,he⟩ := ih
    have hh := hw.shift hm t.ap z
    rw [map_mul,map_pow,map_pow] at hh
    exact ⟨_,hh,(border_shear W t.ap z).trans he⟩

variable [CharZero K] [IsAlgClosed K]

theorem detect {a b : ℕ} (hw : Detects K k b p)
    (h : Chart P Q 3 4 D c k) (hp : 0 < p)
    (hs : Sieve.children 3 4 D c k (Sieve.survives 3 4 k) = false)
    (hc : Nat.Coprime a b) (he : b*(7*D-c) = a*(7*k-1))
    (hd : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(3*k)-1) = a*(p*(4*k)))
    (hn : a*(p*(3*k))+(a*(p*(4*k))+1) ≤ b*N)
    (hv : Value (P^p) (G*Q^p) (p*(3*k)) N i v) :
    v = 0 ↔ (border G).eval 0 = 0 := by
  obtain ⟨U,V,path,g,t⟩ := h.forced hs hc he
  have ha := g.first.column_degree t.ap t.bp t.first
  have hb := g.second.column_degree t.ap t.bp t.second
  have hm : 0 < p*(3*k) := Nat.mul_pos hp (Nat.mul_pos (by decide) h.kp)
  obtain ⟨W,hw',hW⟩ := carry_power hv hm path
  have hg : Bound (inward a b) W (-((a:ℤ)*↑(0:ℕ))) := by simpa using nonpos W a b
  obtain ⟨hu,hl⟩ := hg.initial_mul (t.second.inward_power p)
  rw [zero_add] at hu hl
  have hA : (initialCol (U^p) a b (p*(3*k))).natDegree = p*(3*k) := by
    rw [t.first.initial_power,natDegree_pow,initialCol,ha]
  obtain ⟨R,hr,hr',hdiv⟩ := hw'.leading hm t.ap t.bp (t.first.inward_power p) hu hi hn hA
  have ht : initialCol W a b 0 = C ((border G).eval 0) := by
    rw [← hW]
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W t.ap t.bp)
  rw [hl,ht,t.second.initial_power] at hdiv
  refine ⟨?_,DoubleSix.mute hA hm hr hr' hdiv⟩
  intro hv
  rw [hv,zero_mul] at hr'
  by_contra hg
  obtain ⟨S,hS,hS',hS''⟩ := DoubleSix.divide hr hr' hdiv hg
  rw [t.first.initial_power] at hS''
  obtain ⟨J,hJ,hj⟩ := g.equation
  have hj' := t.end_eqn hj hd hd' (by
    have hp : 1 ≤ 7*k := by have := g.kp; omega
    rw [he,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,← add_mul])
  refine hw.raw h.kp ha hb (fun _ => t.first.initial_gap t.coprime)
    (fun _ => t.second.initial_gap t.coprime) (J := b*J/d)
    (by simpa [initialCol] using hj') ?_ hS hS' hS''
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr t.bp.ne') hJ)
    (Nat.cast_ne_zero.mpr hd'.ne')

omit [IsAlgClosed K] in
theorem triple : Detects K 3 4 1 := by
  intro A B R J h hn hr he hd
  rw [pow_one,pow_one] at hd
  have hj : J/4 ≠ 0 := div_ne_zero hn (by norm_num)
  rw [show J = 4*(J/4) by ring] at h
  have ht := (Triple.presentation h (v := 0) one_ne_zero hr (by rw [zero_mul]; exact he) hd).1
  exact ht.law.ne hj rfl

end J2.Orbit360
