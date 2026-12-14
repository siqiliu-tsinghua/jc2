module

public import J2.TwoHundred.Contribution
public import J2.TwoHundred.Sextic
public import J2.TwoHundred.Trace

/-! # A single normalization for the residues at all six roots -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Cubic

variable {K : Type*} [Field K] [CharZero K] {d z v J α β : K}
  {f : Polynomial K} {P Q : Plane K}

def Normalized (f : Polynomial K) (d : K) : Prop :=
  f = X^6+C (8*d)*X^4+C (40*d^2)*X^2+C (48*d^3)

theorem Pairs.normalized [IsAlgClosed K] {κ₀ : K} (h : Pairs f) (hm : f.Monic)
    (hf : f.natDegree = 6) (hs : ∃ S, Clock 5 2 f S κ₀) :
    ∃ d : K, d ≠ 0 ∧ Normalized f d := by
  obtain ⟨d,hd,ha,hb,hc⟩ := h.sextic hm hf hs
  obtain ⟨L,ho,_⟩ := h
  have hi (i : ℕ) (hi : i%2 ≠ 0) : f.coeff i = 0 := by
    by_contra hn
    apply hi
    have ht := ho.supported i hn
    rw [hf,Nat.ModEq] at ht
    exact ht
  have hh := f.as_sum_range_C_mul_X_pow
  have ht : f.coeff 6 = 1 := hf ▸ hm.coeff_natDegree
  rw [hf] at hh
  norm_num [Finset.sum_range_succ,ht,ha,hb,hc,hi] at hh
  exact ⟨d,hd,by simp only [Normalized,map_mul,map_pow]; linear_combination hh⟩

theorem Stage.normalized [IsAlgClosed K] (s : Stage P Q f) (h : Pairs f) :
    ∃ d : K, d ≠ 0 ∧ Normalized f d :=
  h.normalized s.monic s.degree s.clock

omit [CharZero K] in
theorem Normalized.values (h : Normalized f d) (hd : d ≠ 0) (hz : f.rootMultiplicity z = 1) :
    p (z^2/d) = 0 ∧ (eval z (derivative f))^4 = 16*d^10*denom (z^2/d) := by
  have hn : f ≠ 0 := by rintro rfl; simp at hz
  have he : eval z f = 0 := (rootMultiplicity_pos hn).mp (by omega)
  unfold Normalized at h
  rw [h] at he ⊢
  norm_num [derivative_pow] at he ⊢
  constructor
  · unfold p
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    rw [mul_zero]
    field_simp
    linear_combination he
  · unfold denom
    field_simp
    ring

theorem scaled_cube (hd : d ≠ 0) (hα : α ≠ 0) (hx : p z = 0)
    (he : 24*α^4*v^3*(16*d^10*denom z) = -(2*J)*β^2) :
    v^3 = (-(2*J)*β^2)/(24*α^4*16*d^10*202309632)*q z := by
  have hn : (24:K)*α^4*16*d^10*202309632 ≠ 0 := by simp [hα,hd]
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination q z*he - 24*α^4*16*d^10*v^3*Cubic.inverse hx

theorem Stage.common [IsAlgClosed K] (s : Stage P Q f) (hp : Pairs f) :
    ∃ d t : K, d ≠ 0 ∧ t ≠ 0 ∧ ∀ z v : K, f.rootMultiplicity z = 1 →
      Value (center z (child P)) (center z (upper Q)) 3 160 3 v →
      p (z^2/d) = 0 ∧ v^3 = t*q (z^2/d) := by
  obtain ⟨d,hd,hf⟩ := s.normalized hp
  obtain ⟨α,hα,h₁⟩ := s.first
  obtain ⟨β,hβ,h₂⟩ := s.second
  obtain ⟨J,hJ,h₃⟩ := s.equation
  refine ⟨d,(-(2*J)*β^2)/(24*α^4*16*d^10*202309632),hd,by simp [hα,hβ,hJ,hd],?_⟩
  intro z v hz hv
  obtain ⟨hx,he⟩ := hf.values hd hz
  have hh := contribution (s.branch z 1 hz (by decide)) h₁ h₂ h₃ hz hv
  rw [he] at hh
  exact ⟨hx,scaled_cube hd hα hx hh⟩

end J2.TwoHundred
