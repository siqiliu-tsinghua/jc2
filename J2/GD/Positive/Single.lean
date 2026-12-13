module

public import J2.GD.Jet.Linear

/-! # The complete positive clock test for one nonzero orbit -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n p e r k : ℕ} {f κ : Polynomial K} {z c : K}

theorem rad_single_value (hr : 0 < r) :
    (∃ a : K, a ≠ 0 ∧ rad ((X-C z)^r) ∣ κ-C a) ↔ κ.eval z ≠ 0 := by
  have h₀ := pow_ne_zero r (X_sub_C_ne_zero z)
  constructor
  · rintro ⟨a,ha,hd⟩
    have hh := dvd_iff_isRoot.mp ((factor_rad h₀ (show ((X-C z)^r).IsRoot z by
      simp [IsRoot,zero_pow hr.ne'])).trans hd)
    rw [IsRoot,eval_sub,eval_C,sub_eq_zero] at hh
    rwa [hh]
  · intro h
    refine ⟨_,h,rad_dvd h₀ ?_⟩
    intro a ha
    have he : a = z := by
      rw [IsRoot,eval_pow,eval_sub,eval_X,eval_C] at ha
      by_contra he; exact pow_ne_zero _ (sub_ne_zero.mpr he) ha
    simp [IsRoot,he]

theorem single_bound (hp : 1 < p) (hn : 0 < n) (h : m*(e+p*r) = n*(1+p*k)) :
    m*r < n*(k+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  calc
    p*(m*r) = m*(p*r) := by ring
    _ ≤ m*(e+p*r) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = n*(1+p*k) := h
    _ < n*(p*(k+1)) := Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_add,mul_one]; omega) hn
    _ = p*(n*(k+1)) := by ring

variable [CharZero K] [IsAlgClosed K]

theorem OrbitPart.single (h : OrbitPart m n p k f κ) (ho : Orbits f ((X-C z)^r) p e)
    (hp : 1 < p) (hr : 0 < r) (hk : 0 < k) (hm : 0 < m) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ ¬ n ∣ m*r := by
  have hz : z ≠ 0 := by
    intro he
    apply ho.nz
    simp [he,zero_pow hr.ne']
  have hd : ((X-C z)^r).natDegree = r := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hr' := Part.ratio h
  rw [ho.total,hd] at hr'
  have ht := h.jet ho ((monic_X_sub_C _).pow r)
  rw [reverse_pow] at ht
  have hb : (X-C z).reverse = 1-C z*X := by
    rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
  let _ := invertibleOfNonzero hz
  have he := (ht.power (reverse_origin (monic_X_sub_C z))).linear
    (by rw [hb,natDegree_sub_eq_right_of_natDegree_lt (by
          rw [natDegree_one,natDegree_C_mul_X _ hz]; decide),natDegree_C_mul_X _ hz])
    (z := z⁻¹) (by simp [IsRoot,hb,hz]) ((reverse_natDegree_le κ).trans_eq (h.data ho.pp).2)
    (Nat.mul_pos hm hr) (single_bound hp ht.den hr')
  have hv : κ.reverse.IsRoot z⁻¹ ↔ κ.eval z = 0 := by
    simpa only [IsRoot,invOf_eq_inv,eval₂_id] using eval₂_reverse_eq_zero_iff (RingHom.id K) z κ
  rw [h.divides ho hp (hd.symm ▸ hr) hk hm hc,rad_single_value hr,← he,hv]

theorem single_iff (ho : Orbits f ((X-C z)^r) p e) (hp : 1 < p) (hr : 0 < r)
    (hm : 0 < m) (hn : 0 < n) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ (∃ k : ℕ, 0 < k ∧ m*(e+p*r) = n*(1+p*k)) ∧ ¬ n ∣ m*r := by
  have hd : ((X-C z)^r).natDegree = r := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hl : 0 < ((X-C z)^r).natDegree := hd.symm ▸ hr
  rw [← hd,← ho.total,hd]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨k,hk,he⟩ := orbit_ratio ho hp hl hS
    obtain ⟨κ,hκ⟩ := orbit_part_exists ho hp hl hn he
    exact ⟨⟨k,hk,he⟩,(hκ.single ho hp hr hk hm hc).mp ⟨S,hS⟩⟩
  · rintro ⟨⟨k,hk,he⟩,h₀⟩
    obtain ⟨κ,hκ⟩ := orbit_part_exists ho hp hl hn he
    exact (hκ.single ho hp hr hk hm hc).mpr h₀

end J2.GD
