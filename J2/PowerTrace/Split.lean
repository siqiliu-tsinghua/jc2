module

public import J2.Approx.Window
public import J2.Cluster.Normalized
public import J2.Poles.Face
public import J2.Residue.ScaleZero

/-! # Passing powers of both rows to a normalized child chart -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V H : Plane K} {α β v : K}
    {r s D c k a b d e p q m n M N i j : ℕ}

/-- Both leading factors and the clock can be made monic or normalized
on the actual child chart. The two vertical units are kept separate. -/
theorem Chart.split_coordinates [CharZero K] (h : Chart P Q r s D c k)
    (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (s' : Split P Q H r s k a b) :
    ∃ α β J : K, α ≠ 0 ∧ β ≠ 0 ∧ Face r s d e k
      (MvPolynomial.C α*focus a b (r*k) P) (MvPolynomial.C β*focus a b (s*k) Q)
      (GD.unitLeading (col H)) J := by
  obtain ⟨hm,hd,⟨α,ha,hp⟩,β,hb,hq⟩ := s'.normalized t
  obtain ⟨J,hJ,hj⟩ := Cluster.source h t u
  refine ⟨α⁻¹,β⁻¹,α⁻¹*β⁻¹*J,inv_ne_zero ha,inv_ne_zero hb,
    h.left,h.right,h.coprime,u.dp,u.bound,hm,hd,?_,?_,?_,
    mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb)) hJ,?_⟩
  · obtain ⟨S,hS,_⟩ := h.clock t u s'
    have hc := hS.source
    let z := -(b:K)/r
    refine ⟨C z⁻¹*S,GD.unit_clock ⟨u.ep,u.dp,hS.nz,one_ne_zero,?_⟩⟩
    rw [derivative_mul,derivative_C,map_one]
    have hv := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ hc)
    rw [map_mul,map_one] at hv
    linear_combination C z⁻¹*hS.eqn + col H*hv
  · rw [map_mul,border_C,hp,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  · rw [map_mul,border_C,hq,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  rw [localJac_scale,hj,← mul_assoc,← map_mul]

theorem Shifts.ratio (h : Shifts r s c k P Q U V)
    (hv : Value (P^p) (Q^q) m N i v) (hm : 0 < m) :
    Value (U^p) (V^q) m N i v := by
  obtain ⟨_,_,ht⟩ := h.carry_powers
  simpa only [map_one,one_mul] using ht p q (G := 1) hm (by rwa [one_mul] :
    Value (P^p) (1*Q^q) m N i v)

theorem Residue.Value.next_ratio (hv : Value (P^p) (Q^q) (p*m) N i v)
    (hm : 0 < p*m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hj : j+a*(q*n) = b*i+a*(p*m-1)) (hn : a*(p*m)+(a*(q*n)+M) ≤ b*N) :
    AtIndex (focus a b m P ^ p) (focus a b n Q ^ q) (p*m) M j v := by
  rw [← hp.focus_power,← hq.focus_power]
  exact hv.next hm ha hb (hp.inward_power p) (hq.inward_power q) hj hn

theorem Residue.AtIndex.scale_ratio (hv : AtIndex (P^p) (Q^q) m N i 0)
    (hα : α ≠ 0) (β : K) :
    AtIndex ((MvPolynomial.C α*P)^p) ((MvPolynomial.C β*Q)^q) m N i 0 := by
  rw [mul_pow,mul_pow,← map_pow,← map_pow]
  exact hv.scale_zero (pow_ne_zero _ hα) _

end J2
