module

public import J2.GD.JetNonzero
public import J2.Approx.Terminal

/-! # A power approximation forces the corresponding GD root jet to be short -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial Residue

variable {K : Type*} [Field K] {P S : Plane K} {A T f g : Polynomial K}
    {r k d a b q i n : ℕ} {z : K}

theorem Reflected.read (h : Reflected b n A z f) (hb : 0 < b) (hi : i*b ≤ n) :
    A.coeff (n-i*b) = z*f.coeff i := by
  rw [← revAt_le hi,← coeff_reflect,h.eqn,coeff_C_mul,coeff_expand_mul hb]

/-- Agreement with an actual power gives a polynomial jet of the root. -/
theorem Reflected.root (h : Reflected b (r*k) A (z^r) f) (hr : 0 < r) (hb : 0 < b)
    (hz : z ≠ 0) (hd : d*b ≤ r*k)
    (ht : T.natDegree = k) (hg : ∀ j ≤ k, ¬b ∣ k-j → T.coeff j = 0)
    (he : ∀ i ≤ d, A.coeff (r*k-i*b) = (T^r).coeff (r*k-i*b)) :
    ∃ l, Jet 1 r (d+1) f l ∧ l.natDegree*b ≤ k := by
  have hn : T.coeff k ≠ 0 := by
    rw [← ht,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by
      intro hT
      have hi := he 0 (Nat.zero_le d)
      rw [h.read hb (by simp),h.base,mul_one,hT,zero_pow hr.ne',coeff_zero] at hi
      exact pow_ne_zero _ hz hi)
  obtain ⟨l,hl⟩ := reflected hb ht.le hn rfl hg
  have h₀ := he 0 (Nat.zero_le d)
  have hu := hl.pow ht.le r
  rw [h.read hb (by simp),hu.read hb (by simp),h.base,hu.base,mul_one,mul_one] at h₀
  refine ⟨l,⟨hr,by rw [← coeff_zero_eq_eval_zero,h.base],
    by rw [← coeff_zero_eq_eval_zero,hl.base],?_⟩,hl.low⟩
  rw [pow_one]
  apply Agree.of_coeff
  intro j hj
  have hi := Nat.le_of_lt_succ hj
  have hh := (Nat.mul_le_mul_right b hi).trans hd
  have hv := he j hi
  rw [h.read hb hh,hu.read hb hh,← h₀] at hv
  exact mul_left_cancel₀ (pow_ne_zero _ hz) hv.symm

variable [CharZero K] [IsAlgClosed K]

theorem root_approximation (h : Reflected b (r*k) (initialCol P a b (r*k)) (z^r) f)
    (hp : Starts P (r*k)) (hw : Bound (inward a b) P (-((a:ℤ)*↑(r*k:ℕ))))
    (hc : a.Coprime b) (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (hk : 0 < k)
    (hz : z ≠ 0) (hd : d*b ≤ r*k) (ht : a*k ≤ b*q) (hi : a*d < q)
    (hs : x K^q ∣ P-S^r) :
    ∃ l, Jet 1 r (d+1) f l ∧ l.natDegree*b ≤ k := by
  have hq : 0 < q := (Nat.zero_le _).trans_lt hi
  have hu := starts_pow hp hs.choose_spec hq (by omega)
  have hv := hu.power_bound hp hk hr hw hs ht hq
  refine h.root (by omega) hb hz hd (hu.column_degree ha hb hv)
    (fun _ => hv.initial_gap hc) ?_
  intro j hj
  have h₀ : (r:ℤ)*-((a:ℤ)*k) = -((a:ℤ)*↑(r*k:ℕ)) := by push_cast; ring
  have h₁ := hv.pow r
  rw [h₀] at h₁
  have hl : a*(r*k) < b*q+a*(r*k-j*b) := by
    have ht := Nat.mul_le_mul_left a (Nat.sub_add_cancel ((Nat.mul_le_mul_right b hj).trans hd)).ge
    have hh := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left a hj).trans_lt hi) hb
    rw [Nat.mul_add] at ht
    rw [← Nat.mul_assoc,Nat.mul_comm b a,Nat.mul_assoc, Nat.mul_comm b j] at hh
    omega
  have he := hw.initial_equal h₁ hs hl
  rw [initialCol,initialCol,← h₀,hv.reindex_pow,map_pow,h₀] at he
  exact he

end J2.GD
