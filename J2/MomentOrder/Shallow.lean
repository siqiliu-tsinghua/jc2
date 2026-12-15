module

public import J2.Poles.WeightValue

/-! # Vertical weights at a terminal slope strictly less than one -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical
variable {a b r s D l c₀ : ℕ} {α J : K} {H G : K[X]}

/-- For fractional slopes below one, ordinary translations start later
than the slope. A root of the weight therefore contributes its full
multiplicity to the initial power of the centered coordinate. -/
theorem vertical_factor (ha : 0 < a) (hab : a < b) (α : K) (T : Plane K)
    (hf : f = (X-C z)^d*g) :
    ∃ W, test a b z α T (vertical f) = x K^(a*d)*W ∧ border W = C (g.eval z)*X^d := by
  let U := y K+MvPolynomial.C α*x K^(b-a)+x K^(2*b-a)*T
  have he : test a b z α T (vertical (X-C z)) = x K^a*U := by
    rw [map_sub,vertical_X,vertical_C,test,map_sub,subst_y,subst_C]
    dsimp only [U]
    conv_lhs =>
      rw [show 2*b = a+(2*b-a) by omega,pow_add,show x K^b = x K^a*x K^(b-a) by
        rw [← pow_add,Nat.add_sub_of_le hab.le]]
    ring
  have hu : border U = X := by
    simp [U,(show b-a ≠ 0 by omega),(show 2*b-a ≠ 0 by omega)]
  refine ⟨U^d*test a b z α T (vertical g),?_,?_⟩
  · rw [hf,map_mul,map_pow,map_mul,map_pow,he,mul_pow,pow_mul,mul_assoc]
  rw [map_mul,map_pow,hu,Twin.border_test ha (by omega),border_vertical,mul_comm]

variable [CharZero K] [IsAlgClosed K]

theorem early (h : Chart (center z P) (center z Q) r s D c₀ k)
    (hs : Sieve.children r s D c₀ k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c₀) = a*((r+s)*k-1)) (hab : a < b)
    (hf : (X-C z)^d ∣ f) (hi : b*i+a*(r*k-1) < a*(s*k)+a*d)
    (ht : a*(r*k)+(a*(s*k)+a*d) ≤ b*N)
    (hw : Value (center z P) (center z (vertical f*Q)) (r*k) N i w) : w = 0 := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨U,V,path,_,t⟩ := h.forced hs hc he
  obtain ⟨α,T,hu⟩ := path.carry
  obtain ⟨W,hW,_⟩ := vertical_factor t.ap hab α (zoom a b T) hg
  exact hu.early hw (Nat.mul_pos h.rp h.kp) t.ap t.bp t.first t.second
    (d := a*d) ⟨W,hW⟩ hi (by rwa [add_zero])

theorem leading (h : Chart (center z P) (center z Q) r s D c₀ k)
    (hp : border P = H^r) (hq : border Q = H^s)
    (hj : localJac (↑(r*D:ℕ)) (↑(s*D:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((r+s)*D-c₀))
    (hs : Sieve.children r s D c₀ k (Sieve.survives r s k) = false)
    (hc : a.Coprime b) (he : b*((r+s)*D-c₀) = a*((r+s)*k-1)) (hab : a < b)
    (hd : b*D = a*k+l) (hl : 0 < l)
    (hf : f = (X-C z)^d*g) (hg : g.eval z ≠ 0)
    (hi : b*i+a*(r*k-1) = a*(s*k)+a*d)
    (ht : a*(r*k)+(a*(s*k)+a*d+1) ≤ b*N) (hH : H = (X-C z)^k*G)
    (hw : Value (center z P) (center z (vertical f*Q)) (r*k) N i 0) :
    ∃ A B R : K[X], EndForm r s k b A B (G.eval z) ((b:K)*J/l) ∧
      R.degree < ↑(r*k:ℕ) ∧ R.coeff (r*k-1) = 0 ∧ A ∣ X^d*B-R := by
  obtain ⟨U,V,path,h',t⟩ := h.forced hs hc he
  have hh := t.endForm h' path hp hq hj hH hd hl (by
    rw [he,← add_mul]
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel
      (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)])
  obtain ⟨α,T,hu⟩ := path.carry
  obtain ⟨W,hW,hb⟩ := vertical_factor t.ap hab α (zoom a b T) hf
  obtain ⟨R,hR,h₁,h₂⟩ := hu.leading hw (Nat.mul_pos h.rp h.kp) t.ap t.bp t.first t.second
    hW hi ht hh.da
  rw [hb] at h₂
  rw [zero_mul] at h₁
  refine ⟨_,_,C (g.eval z)⁻¹*R,hh,by rw [degree_C_mul (inv_ne_zero hg)]; exact hR,
    by rw [coeff_C_mul,h₁,mul_zero],?_⟩
  have hx := dvd_mul_of_dvd_right h₂ (C (g.eval z)⁻¹)
  rwa [mul_sub,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hg,map_one,one_mul] at hx

end J2.MomentOrder
