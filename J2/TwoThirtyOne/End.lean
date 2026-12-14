module

public import J2.TwoThirtyOne.Mother
public import J2.TwoThirtyOne.Law

/-! # Eliminating the last branch at degree 231 -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

theorem Quartics.amplitude {N : ℕ} {a d v : K} {g : Polynomial K} (h : Quartics P Q f J) (hN : 100 ≤ N)
    (hz : z = 0 ∨ z = 1) (hf : f = (X-C z)^4*g)
    (hv : Value (center z (P^3)) (center z (weight a d*Q)) 24 N 5 v) :
    4*J+35*(g.eval z)^4*v^5 = 0 := by
  have ho : f.rootMultiplicity z = 4 := by
    rcases hz with rfl|rfl
    · exact h.leftRoot
    · exact h.rightRoot
  have hc := h.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have ht := t.endForm hc path h.first h.second (h.centered z) hf (d := 1) rfl (by decide) rfl
  rw [map_pow,map_mul] at hv
  obtain ⟨D,hd,hr,hdiv⟩ := hv.weighted_power_leading (p := 3) (m := 2*4)
    (by decide) t.ap t.bp t.first t.second (weight_lead a d hz) rfl (by omega) ht.da
  exact fourth_law (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using ht) h.jn hd hr hdiv

theorem Quartics.impossible {N : ℕ} {a d v : K} (h : Quartics P Q f J) (hN : 100 ≤ N)
    (hv : Value (center 0 (P^3)) (center 0 (weight a d*Q)) 24 N 5 v)
    (hw : Value (center 1 (P^3)) (center 1 (weight a d*Q)) 24 N 5 (-v)) : False := by
  obtain ⟨M,hm⟩ := h.factor
  have h₀ := h.amplitude hN (.inl rfl) (g := (X-1)^4*M)
    (by rw [hm.factor,TwoTwentyEight.span,mul_pow,map_zero,sub_zero,mul_assoc]) hv
  have h₁ := h.amplitude hN (.inr rfl) (g := X^4*M)
    (by rw [hm.factor,TwoTwentyEight.span,mul_pow,map_one,mul_comm (X^4),mul_assoc]) hw
  norm_num at h₀ h₁
  have hn : v ≠ 0 := by
    intro h'
    rw [h'] at h₀
    exact h.jn (by simpa using h₀)
  apply hm.distinct h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (35:K) ≠ 0) (pow_ne_zero 5 hn))
  linear_combination h₀-h₁

theorem Pair.impossible (h : Pair P Q R f J) : False := by
  obtain ⟨a,d,v,hv,hw⟩ := h.opposite
  exact h.quartics.impossible le_rfl hv hw

theorem second (h : Branch P Q H z 33 2 7 24 9 3 1 3 2 4) : False := by
  obtain ⟨_,_,_,_,_,u⟩ := Twin.input h
  obtain ⟨_,_,_,g⟩ := u.pair
  exact g.impossible

end J2.TwoThirtyOne
