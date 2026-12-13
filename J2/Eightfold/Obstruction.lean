module

public import J2.Eightfold.Degree
public import J2.Poles.Forced
public import J2.Sixfold.Shift

/-! # An eightfold cluster and any nonempty set of simple roots

The obstruction is independent of the total degree and the width
of the outer sector. The only required outer bounds are on the
first variable, so it applies to a nonmonic column as well.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open NinetyNine.Eight Polynomial

variable {K : Type*} [Field K] {f : Polynomial K} {F : Family K}
    {P Q : Plane K} {J : K} {e : ℕ}

theorem arbitrary_block (hp : Bound (axis 0) P (↑(3*e:ℕ)))
    (hl : Bound (inward 1 3) P (-↑(8*e:ℕ)))
    (ht : border P = (X^8*F.poly)^e)
    (hd : P.totalDegree + (1+5*F.poly.natDegree)*e ≤ F.step) :
    Block (revX (3*e) P) e F := by
  apply block hp hl ht
  intro i j hj hi
  rcases hj.eq_or_lt with rfl|hj
  · have h₁ : i ≤ e*(8+F.poly.natDegree) := by
      rcases hi with rfl|hi
      · omega
      rw [Nat.sub_self] at hi
      have hn := MvPolynomial.mem_support_iff.mp hi
      rw [← border_coeff,ht] at hn
      have hh := le_natDegree_of_ne_zero hn
      rw [natDegree_pow,natDegree_mul (pow_ne_zero _ X_ne_zero) F.ne,natDegree_X_pow] at hh
      exact hh
    linear_combination h₁
  · have h₁ : i ≤ P.totalDegree := by
      rcases hi with rfl|hi
      · omega
      have hh := degree_mem hi
      rw [degree_pair,idx_right] at hh
      omega
    have h₂ := Nat.mul_le_mul_right F.step hj
    rw [Nat.succ_mul] at h₂
    omega

variable [CharZero K] [IsAlgClosed K]

theorem tie (h : Chart P Q 2 3 3 2 8) : Tie P Q 2 3 8 1 3 := by
  obtain ⟨_,_,hs,_,ht⟩ := h.forced (a := 1) (b := 3) (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same hs ht (by decide)
  exact ht

structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  monic : f.Monic
  degree : 8 < f.natDegree
  root : f.rootMultiplicity 0 = 8
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  first : border P = f^2
  second : border Q = f^3
  jn : J ≠ 0
  eqn : localJac 6 9 P Q = MvPolynomial.C J*x K^13

namespace Column

omit [CharZero K] [IsAlgClosed K] in
theorem chart (h : Column P Q f J) : Chart P Q 2 3 3 2 8 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    NinetyNine.start_power h.first h.monic.ne_zero h.root,
    NinetyNine.start_power h.second h.monic.ne_zero h.root,
    J,h.jn,by norm_num; exact h.eqn⟩

omit [CharZero K] [IsAlgClosed K] in
theorem family (h : Column P Q f J) :
    ∃ F : Family K, F.Simple ∧ 0 < F.poly.natDegree ∧ f = X^8*F.poly ∧
      F.step = P.totalDegree + Q.totalDegree + (1+5*F.poly.natDegree)*3 := by
  obtain ⟨M,hh,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hh
  have hm : M ≠ 0 := fun he => hn (by rw [he,eval_zero])
  have hd := h.degree
  rw [hh,natDegree_mul (pow_ne_zero _ X_ne_zero) hm,natDegree_X_pow] at hd
  refine ⟨⟨M,P.totalDegree+Q.totalDegree+(1+5*M.natDegree)*3,hn⟩,?_,show 0 < M.natDegree by omega,hh,rfl⟩
  intro z hz
  have h₁ : z ≠ 0 := fun h₀ => hn (h₀ ▸ hz)
  have h₂ := h.simple z h₁
  rw [hh,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hm)] at h₂
  have h₃ := (rootMultiplicity_pos hm).mpr hz
  obtain ⟨B,hB,hb⟩ := order_factor hm z
  rw [show M.rootMultiplicity z = 1 by omega,pow_one] at hB
  change (derivative M).eval z ≠ 0
  rw [hB,derivative_mul,derivative_X_sub_C]
  simpa using hb

theorem impossible (h : Column P Q f J) (hp : Bound (axis 0) P 6)
    (hq : Bound (axis 0) Q 9) : False := by
  obtain ⟨F,hreg,hd,hF,hs⟩ := h.family
  have ht := tie h.chart
  have h₁ := arbitrary_block (F := F) (e := 2) hp (by simpa using ht.first)
    (h.first.trans (by rw [hF])) (by omega)
  have h₂ := arbitrary_block (F := F) (e := 3) hq (by simpa using ht.second)
    (h.second.trans (by rw [hF])) (by omega)
  exact Light.impossible hreg h₁ h₂ (revX_jac h.eqn hp hq) hd h.jn

end Column
end J2.Eightfold
