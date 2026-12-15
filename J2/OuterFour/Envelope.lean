module

public import J2.OuterFour.Shift
public import J2.Physical.Root

/-! # A common system in three parent coefficients for both nonzero fourfold patterns -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d t : K}
    {p q e g N A B F L D M f u v w₀ f₀ : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

open Physical

omit [IsAlgClosed K] in
theorem Rows.extend (h : Rows (lower P) f u v) (s : Stage P Q a g) :
    ∃ w₀, Physical.Root (lower P) f u v w₀ := by
  let H := X*expand K 2 u
  let E := coeffX (lower P) 3-H^3-6*H*expand K 2 v
  have ho : E.comp (-X) = -E := by
    have hr := reflection s 3
    have hh : H.comp (-X) = -H := by simp [H,mul_comp,expand_even]
    unfold E
    rw [sub_comp,sub_comp,mul_comp,mul_comp,pow_comp,hh,hr,expand_even]
    norm_num
    ring
  obtain ⟨W,hw⟩ := odd_part ho
  refine ⟨C (3⁻¹:K)*W,h.first,h.one,h.two,?_⟩
  rw [map_mul,expand_C]
  have hc : 3*C (3⁻¹:K) = 1 := by
    rw [← map_ofNat C,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  unfold E H at hw
  linear_combination hw - X*expand K 2 W*hc

structure Envelope (U : Plane K) (f u v w : K[X]) (t : K) : Prop extends Rows U f u v where
  full : Physical.Root U f u v w
  first_eq : ∃ N, One f u N ∧ N.natDegree ≤ 8
  second_eq : ∃ M, Two f u v M ∧ M.natDegree ≤ 24
  quadratic : (dispersion t f u v).natDegree ≤ 8
  cubic : (tail t f u w).natDegree ≤ 10

theorem Split.envelope (h : Split g L j) (s : Stage P Q a g) (p : Input P Q R f₀ J a b)
    (hf : stem a g = expand K 2 f) (hd : Covers g D) (ht : b = 2*t) :
    ∃ T u v w₀, border T = stem a g ∧ x K^2 ∣ lower (J2.tilt t P)-T^3 ∧
      coeffX T 1 = X*expand K 2 u ∧ Envelope (lower (J2.tilt t P)) f u v w₀ t ∧
      expand K 2 f ∣ expand K 2 v*D := by
  have s' := shifted s t
  obtain ⟨T,u,v,h₀,hw,h₁,hr,hv⟩ := h.rows s' hf hd
  obtain ⟨J',hn,hj,_⟩ := h.source s'
  obtain ⟨w₀,hf'⟩ := hr.extend s'
  obtain ⟨h₂,h₃⟩ := estimates s p
  obtain ⟨a₁,a₂⟩ := hr.primitive hn hj
  obtain ⟨e₁,e₂⟩ := hf'.bounds hr.deg (translate s p ht) h₂ h₃
  exact ⟨T,u,v,w₀,h₀,hw,h₁,⟨hr,hf',a₁,a₂,e₁,e₂⟩,hv⟩

end J2.OuterFour
