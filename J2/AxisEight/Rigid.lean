module

public import J2.AxisEight.Forms

/-! # Uniqueness of a homogeneous companion below the resonant degree -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

theorem br_factor (m n : ℕ) (f g : K[X]) (a : K) :
    br m n (C a*f) g = C a*br m n f g := by
  rw [br,derivative_C_mul,br]
  ring

theorem br_power (m i : ℕ) (f : K[X]) : br m (m*i) f (f^i) = 0 := by
  rw [br,mul_assoc,scaled_derivative_pow,Nat.cast_mul]
  ring

variable [CharZero K]

/-- For a full-degree first form, two companions with very small bracket
differ at most by a scalar once one of them has the resonant degree. -/
theorem rigid (hm : 2 ≤ m) (hn : 0 < n) (hf : f.natDegree = m)
    (hr : R.natDegree = n) (hu : (br m n f R).natDegree ≤ m-2)
    (hg : (br m n f g).natDegree ≤ m-2) : ∃ a : K, g = C a*R := by
  obtain ⟨a,ha⟩ := remove_top hr hn g
  refine ⟨a,sub_eq_zero.mp ?_⟩
  by_contra ht
  have hd := br_degree (i := m) (l := n)
    (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)) ht (by
      intro he
      rw [hf,mul_comm n] at he
      exact ha (Nat.eq_of_mul_eq_mul_left (by omega) he.symm))
  have hh := (natDegree_sub_le ..).trans
    (max_le hg ((natDegree_C_mul_le a _).trans hu))
  rw [← br_sub] at hh
  omega

theorem rigid_power (hm : 2 ≤ m) (hi : 0 < i) (hf : f.natDegree = m)
    (hg : br m (m*i) f g = C J) : (∃ a : K, g = C a*f^i) ∧ J = 0 := by
  have ht : (f^i).natDegree = m*i := by rw [natDegree_pow,hf,mul_comm]
  obtain ⟨a,ha⟩ := rigid hm (Nat.mul_pos (by omega) hi) hf ht
    (by rw [br_power,natDegree_zero];omega) (g := g) (by rw [hg,natDegree_C];omega)
  rw [ha,br_scale,br_power,mul_zero] at hg
  exact ⟨⟨a,ha⟩,C_eq_zero.mp hg.symm⟩

theorem vanish (hm : 2 ≤ m) (hn : 0 < n) (hf : f.natDegree = m)
    (hr : R.natDegree = n) (hu : (br m n f R).natDegree ≤ m-2)
    (hh : br m n f R ≠ 0) (hg : br m n f g = 0) : g = 0 := by
  obtain ⟨a,ha⟩ := rigid hm hn hf hr hu (g := g) (by rw [hg,natDegree_zero];omega)
  rw [ha,br_scale] at hg
  rw [ha,(mul_eq_zero.mp hg).resolve_right hh,zero_mul]

omit [CharZero K] in
theorem degree_scaled (ha : a ≠ 0) (he : f = C a*g) (hf : f.natDegree = m) :
    g.natDegree = m := by rwa [he,natDegree_C_mul ha] at hf

theorem Floor.strip (hp : Floor P m) (hq : Floor Q (m*i)) (hm : 2 ≤ m) (hi : 0 < i)
    (hd : (form P m).natDegree = m) (hj : jac P Q = MvPolynomial.C J*x K^6)
    (hl : m+m*i < 8) : ∃ a : K, Floor (Q-MvPolynomial.C a*P^i) (m*i+1) := by
  have he := hp.source hq hj hl.le
  rw [ite_eq_right hl.ne,← map_zero C] at he
  obtain ⟨⟨a,ha⟩,_⟩ := rigid_power hm hi hd he
  exact ⟨a,hp.cut hq ha rfl⟩

theorem Floor.block (hp : Floor P m) (hq : Floor Q (m*i)) (hm : 2 ≤ m) (hi : 0 < i)
    (hd : (form P m).natDegree = m) (hj : jac P Q = MvPolynomial.C J*x K^6)
    (hn : J ≠ 0) (hl : m+m*i = 8) : False := by
  have he := hp.source hq hj hl.le
  rw [ite_eq_left hl] at he
  exact hn (rigid_power hm hi hd he).2

end J2.AxisEight
