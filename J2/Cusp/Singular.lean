module

public import J2.Cusp.Distance
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-! # A singular Hessian costs at least two orders on a critical disc -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot Residue

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}
variable {L : Type*} [Field L] {h : Point K L} {u : L}

theorem square_dvd (hf : f.eval z = 0) (hd : (derivative f).eval z = 0) :
    (X-C z)^2 ∣ f := by
  by_cases h : f = 0
  · rw [h]; exact dvd_zero _
  exact (le_rootMultiplicity_iff h).mp ((one_lt_rootMultiplicity_iff_isRoot h).mpr ⟨hf,hd⟩)

theorem combination (hp : Point.base P ≠ 0) (ho : (Point.base P).rootMultiplicity z = k)
    (hk : 0 < k) (hn : ¬ Regular P z) :
    ∃ c : K, let T := MvPolynomial.pderiv 0 P-MvPolynomial.C c*MvPolynomial.pderiv 1 P
             (X-C z)^2 ∣ border T ∧ (k = 1 → (coeffX T 1).eval z = 0) := by
  have hz : (Point.base P).eval z = 0 := (rootMultiplicity_pos hp).mp (ho.symm ▸ hk)
  have hf : (coeffX P 1).eval z = 0 := not_ne_iff.mp (fun h => hn (.inl h))
  have hh := not_ne_iff.mp (fun h => hn (Or.inr h))
  by_cases hd : (derivative (Point.base P)).eval z = 0
  · rw [hd,zero_mul,sq,mul_self_eq_zero] at hh
    refine ⟨0,?_⟩
    simp only [map_zero,zero_mul,sub_zero,border_dx]
    refine ⟨square_dvd hf hh,fun he => ?_⟩
    have := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hz,hd⟩
    omega
  let c := (derivative (coeffX P 1)).eval z / (derivative (Point.base P)).eval z
  refine ⟨c,?_⟩
  dsimp only
  constructor
  · rw [map_sub,map_mul,border_dx,border_C,border_dy,← Point.base]
    apply square_dvd
    · simp [hf,hz]
    rw [map_sub,derivative_mul,derivative_C,zero_mul,zero_add,eval_sub,eval_mul,eval_C]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd).symm
  intro _
  have hC : coeffX (MvPolynomial.C c*MvPolynomial.pderiv 1 P) 1 =
      C c*derivative (coeffX P 1) := by
    rw [← coeffX_dy]
    ext j
    rw [coeff_C_mul,coeffX_coeff,entry_scale,coeffX_coeff]
  rw [coeffX_sub,hC,eval_sub,eval_mul,eval_C]
  unfold c
  field_simp
  linear_combination -hh

theorem singular_bound (hp : Point.base P ≠ 0) (ho : (Point.base P).rootMultiplicity z = k)
    (hk : 0 < k) (hn : ¬ Regular P z) (hu : h.Close z u)
    (hv : pull h u (MvPolynomial.pderiv 1 P) = 0) :
    h.ν (pull h u (MvPolynomial.pderiv 0 P))^k ≤ h.r^2 := by
  have hm : border (MvPolynomial.pderiv 1 P) = Point.base P := border_dy _
  have ht := read_distance hu (hm.trans_ne hp) (hm ▸ ho) hv
  obtain ⟨c,hd,hz⟩ := combination hp ho hk hn
  let T := MvPolynomial.pderiv 0 P-MvPolynomial.C c*MvPolynomial.pderiv 1 P
  have h' : pull h u T = pull h u (MvPolynomial.pderiv 0 P) := by
    rw [show T = _ from rfl,map_sub,map_mul,hv,mul_zero,sub_zero]
  rw [← h']
  rcases (show 1 ≤ k from hk).eq_or_lt with he | he
  · rw [← he,pow_one] at ht ⊢
    exact bound_two hu ht hd (hz he.symm)
  refine (pow_le_pow_left₀ zero_le (bound_zero hu hd) k).trans ?_
  rcases le_total (h.ν (u-h.ι z)^2) h.r with h₁ | h₁
  · rw [max_eq_right h₁]
    exact pow_le_pow_of_le_one zero_le h.small.le he
  rw [max_eq_left h₁,← pow_mul,mul_comm, pow_mul]
  exact pow_le_pow_left₀ zero_le ht _

theorem pull_dy (P : Plane K) : pull h u (MvPolynomial.pderiv 1 P) = (h.line 1 P).eval u := by
  simp [pull,Point.line,Point.crit,fiber_dy]

theorem piece_weight (h : Point K L) (hp : Point.base P ≠ 0)
    (ho : (Point.base P).rootMultiplicity z = k) (hk : 0 < k)
    (hn : ¬ Regular P z) (he : jac P Q = MvPolynomial.C J*x K^d) (hj : J ≠ 0)
    (hd : 2 ≤ d) (hu : u ∈ h.piece 1 P z) :
    h.r^(d*k-2) ≤ h.ν ((h.line 1 Q).eval u)^k := by
  obtain ⟨hr,hc⟩ := Point.mem_block.mp hu
  have hv : pull h u (MvPolynomial.pderiv 1 P) = 0 := by
    rw [pull_dy]
    exact isRoot_of_mem_roots hr
  have ht := singular_bound hp ho hk hn hc hv
  have hx := congrArg (pull h u) he
  rw [jac,map_sub,map_mul,map_mul,hv,zero_mul,sub_zero,pull_dy,map_mul,map_pow,pull_x,pull_C] at hx
  have hy := congrArg (fun t => h.ν t ^ k) hx
  simp only [map_mul,h.constant hj,one_mul,map_pow,mul_pow,← pow_mul] at hy
  apply (mul_le_mul_iff_right₀ (pow_pos h.rp 2)).mp
  have hl : 2 ≤ d*k := hd.trans (Nat.le_mul_of_pos_right d hk)
  rw [← pow_add,Nat.add_sub_of_le hl,← hy]
  exact mul_le_mul_left ht _

theorem singular [IsAlgClosed L] (h : Point K L) (hp : Point.base P ≠ 0)
    (ho : (Point.base P).rootMultiplicity z = k) (hk : 0 < k)
    (hn : ¬ Regular P z) (he : jac P Q = MvPolynomial.C J*x K^d) (hj : J ≠ 0)
    (hd : 2 ≤ d) : h.r^(d*k-2) ≤ h.single 1 P Q z := by
  apply (pow_le_pow_iff_left₀ zero_le zero_le hk.ne').mp
  have hh := Multiset.prod_map_le_prod_map₀ (s := h.piece 1 P z) (fun _ => h.r^(d*k-2))
    (fun u => h.ν ((h.line 1 Q).eval u)^k) (fun _ _ => zero_le)
    (fun _ hu => piece_weight h hp ho hk hn he hj hd hu)
  rw [Multiset.map_const',Multiset.prod_replicate,h.piece_card (by decide) hp,ho,
    Multiset.prod_map_pow] at hh
  exact hh

end J2.Cusp
