module

public import J2.Approx.Terminal
public import J2.Cluster.Normalized
import J2.Poles.EndForm
import J2.Residue.CarryPowers

/-! # A power approximation at a simple centre with a single moving orbit -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q H T : Plane K} {L : K[X]}
    {k s m a b n q : ℕ}

theorem Starts.single_column (hs : Starts P m)
    (hb : Bound (inward a b) P (-((a:ℤ)*m)))
    (ha : 0 < a) (hc : a.Coprime b) (hm : m < b) :
    initialCol P a b m = C ((border P).coeff m)*X^m := by
  have h₀ : 0 < b := by omega
  rw [← hb.initial_top h₀]
  apply polynomial_single
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · exact hb.initial_gap hc h.le (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact coeff_eq_zero_of_natDegree_lt ((hs.column_degree ha h₀ hb).trans_lt h)

variable [CharZero K]

theorem Split.square_middle (g : Split P Q H 2 s k a b) (t : Tie P Q 2 s k a b)
    (ho : Orbits (GD.unitLeading (col H)) L b 1) (hk : k = b+1) :
    (initialCol P a b (2*k)).coeff (k+1) ≠ 0 := by
  obtain ⟨_,hd,⟨α,hα,hp⟩,_⟩ := g.normalized t
  change initialCol P a b (2*k) = _ at hp
  have hl : L.natDegree = 1 := by
    apply Nat.eq_of_mul_eq_mul_left t.bp
    rw [mul_one]
    have := ho.total
    omega
  have hl' : L.coeff 1 ≠ 0 := by
    rw [← hl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ho.ne
  have hz : L.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero];exact ho.nz
  have he : GD.unitLeading (col H) = C (L.coeff 1)*X^k+C (L.coeff 0)*X := by
    conv_lhs => rw [ho.split,pow_one,eq_X_add_C_of_natDegree_le_one hl.le,map_add,map_mul,
      expand_C,expand_X,expand_C]
    rw [hk,pow_succ]
    ring
  have square (u v : K) :
      (C u*X^k+C v*X)^2 = C (u^2)*X^(k+k)+C (2*u*v)*X^(k+1)+C (v^2)*X^2 := by
    rw [pow_add,pow_succ]
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have hb := t.bp
  rw [hp,he,square,coeff_C_mul]
  simp only [coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega : k+1 ≠ k+k),
    ite_eq_right (by omega : k+1 ≠ 2),ite_true,add_zero,zero_add]
  exact mul_ne_zero hα (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hl') hz)

variable [IsAlgClosed K]

/-- The first non-leading term of the square occurs at x-order a. The
approximate root, with height below b, has just one term on this face. -/
theorem Split.no_lift (g : Split P Q H 2 s k a b) (t : Tie P Q 2 s k a b)
    (ho : Orbits (GD.unitLeading (col H)) L b 1) (hk : k = b+1)
    (hs : Starts P (2*k)) (he : 2*k = n*m) (hn : 1 < n) (hm : 0 < m)
    (hb : m < b) (hi : a*m ≤ b*q) (hq : a < q) (hd : x K^q ∣ P-T^n) : False := by
  have hf := g.square_middle t ho hk
  have hw := t.first
  rw [he] at hs hf hw
  have hu := starts_pow hs hd.choose_spec (Nat.zero_lt_of_lt hq) hn.le
  have hv := hu.power_bound hs hm hn hw hd hi (Nat.zero_lt_of_lt hq)
  have ht : a*(n*m) < b*q+a*(k+1) := by
    have hj := Nat.mul_lt_mul_of_pos_left hq t.bp
    rw [← he,hk]
    nlinarith
  have hx := hw.initial_equal (hv.inward_power n) hd ht
  rw [hv.initial_power,hu.single_column hv t.ap t.coprime hb,mul_pow,← pow_mul,
    ← map_pow,coeff_C_mul_X_pow,ite_eq_right (by have := t.bp;rw [mul_comm];omega)] at hx
  exact hf hx

end J2
