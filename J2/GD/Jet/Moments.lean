module

public import J2.GD.Jet.Log

/-! # Moment equations for a saturated family of orbits (243) -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

variable {K : Type*} [Field K] {m n k p e : ℕ} {f L κ g : Polynomial K} {c : K}

def Moments (m n k : ℕ) (L : Polynomial K) : Prop :=
  ∀ j, 0 < j → j < k →
    ∑ a ∈ L.roots.toFinset, ((m:K)*L.rootMultiplicity a-n)*a^j = 0

theorem moments_iff :
    Moments m n k L ↔
    X^k ∣ (m:Polynomial K)*(∑ a ∈ L.roots.toFinset, (L.rootMultiplicity a:Polynomial K)*pole k a)
      - (n:Polynomial K)*(∑ a ∈ L.roots.toFinset, pole k a) := by
  have he (j : ℕ) (hj : j+1 < k) :
      ((m:Polynomial K)*(∑ a ∈ L.roots.toFinset, (L.rootMultiplicity a:Polynomial K)*pole k a)
        - (n:Polynomial K)*(∑ a ∈ L.roots.toFinset, pole k a)).coeff (j+1) =
      ∑ a ∈ L.roots.toFinset, ((m:K)*L.rootMultiplicity a-n)*a^(j+1) := by
    rw [coeff_sub,coeff_natCast_mul,coeff_natCast_mul,finsetSum_coeff,finsetSum_coeff,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [coeff_natCast_mul,pole_coeff a hj]
    ring
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    cases j with
    | zero =>
      simp only [coeff_sub,coeff_natCast_mul,finsetSum_coeff,pole_zero,mul_zero,
        Finset.sum_const_zero,sub_self]
    | succ j => rw [he j hj,h _ (Nat.succ_pos _) hj]
  · intro h j h₀ hj
    cases j with
    | zero => omega
    | succ j => rw [← he j hj]; exact h _ hj

theorem reverse_constant (hf : f.natDegree = k) (hg : g.natDegree = k) :
    X^k ∣ f.reverse-g.reverse ↔ f-C (f.eval 0-g.eval 0) = g := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h
    ext i
    rw [coeff_sub]
    cases i with
    | zero => rw [coeff_C_zero,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,sub_sub_cancel]
    | succ i =>
      rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _),sub_zero]
      by_cases hi : i+1 ≤ k
      · have hh := h (k-(i+1)) (by omega)
        rwa [coeff_sub,coeff_reverse,coeff_reverse,hf,hg,revAt_le (Nat.sub_le _ _),
          Nat.sub_sub_self hi,sub_eq_zero] at hh
      rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i+1 by omega),
        coeff_eq_zero_of_natDegree_lt (show g.natDegree < i+1 by omega)]
  · intro h i hi
    have hh := congrArg (fun v : Polynomial K => v.coeff (k-i)) h
    simp only [coeff_sub,coeff_C_of_ne_zero (show k-i ≠ 0 by omega),sub_zero] at hh
    rw [coeff_sub,coeff_reverse,coeff_reverse,hf,hg,revAt_le hi.le,hh,sub_self]

variable [CharZero K] [IsAlgClosed K]

theorem jet_rad_iff (hn : 0 < n) (hl : L.Monic) :
    Jet m n k L.reverse (rad L).reverse ↔ Moments m n k L := by
  rw [jet_iff hn (reverse_origin hl) (reverse_origin (rad_monic L)),
    (log_roots hl k).theta_iff (log_distinct L k) (reverse_origin hl)
      (reverse_origin (rad_monic L)),moments_iff]

theorem OrbitPart.moments (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hl : L.Monic) (hs : L.roots.toFinset.card = k) :
    Moments m n k L ↔ κ-C (κ.eval 0-(rad L).eval 0) = rad L := by
  have hj := (h.jet ho hl).lower (Nat.le_succ k)
  rw [← jet_rad_iff hj.den hl,hj.compare (reverse_origin (rad_monic L)),
    ← reverse_constant (h.data ho.pp).2 (by rw [rad_degree,hs]),
    ← neg_sub κ.reverse, dvd_neg]

theorem OrbitPart.moment_test (h : OrbitPart m n p k f κ) (ho : Orbits f L p e)
    (hp : 1 < p) (hl : 0 < L.natDegree) (hL : L.Monic) (hs : L.roots.toFinset.card = k)
    (hm : 0 < m) (hc : c ≠ 0) :
    (∃ S, Clock m n f S c) ↔ Moments m n k L ∧ κ.eval 0 ≠ (rad L).eval 0 := by
  rw [h.saturated ho hp hl hs hm hc,h.moments ho hL hs]
  constructor
  · rintro ⟨t,ht,he⟩
    have hh := congrArg (eval 0) he
    rw [eval_sub,eval_C] at hh
    have ht' : t = κ.eval 0-(rad L).eval 0 := by linear_combination -hh
    exact ⟨by rwa [← ht'], sub_ne_zero.mp (by rwa [← ht'])⟩
  · rintro ⟨he,hn⟩
    exact ⟨_,sub_ne_zero.mpr hn,he⟩

end J2.GD
