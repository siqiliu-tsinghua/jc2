module

public import J2.PowerTrace.Sparse
public import J2.MomentOrder.Column
public import J2.Poles.SingleMoment

/-! # Local Taylor bounds for a single class of terminal roots -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H : Plane K} {f : K[X]} {z J v : K}
    {r s D c k B γ l p q d a b N i j w L E F : ℕ}

open scoped Classical

theorem y_lead (K : Type*) [Field K] (a b w : ℕ) : MomentLead a b w (y K^w) := by
  obtain ⟨hy,he⟩ := MomentLead.y K a b
  have ha := hy.inward_power w
  have hb := hy.initial_power w
  rw [mul_one] at ha hb
  exact ⟨ha,by rw [hb,he,pow_one]⟩

theorem delayed (t : Tie P Q r s k a b) (hp : 0 < p*(r*k)) (hw : w ≤ d)
    (hi : b*i+a*(p*(r*k)-1) < a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+a*(w+q*(s*k)) ≤ b*N)
    (h : Value (P^p) (y K^d*Q^q) (p*(r*k)) N i v) : v = 0 := by
  have hv := ((y_lead K a b d).1.initial_mul (t.second.inward_power q)).1
  exact h.early hp t.ap t.bp (t.first.inward_power p)
    (hv.mono (neg_le_neg (mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (Nat.add_le_add_right hw _)) (Int.natCast_nonneg _)))) hi hN

/-- For each index j choose the number of Taylor coefficients needed
    at each of the L possible heavy places. The last two inequalities
    check the terminal angle and the precision of the local table. -/
def budget (r s D B k p q a b L i N : ℕ) : Bool :=
  let m := p*(r*B)
  let E := p*(r*D)
  let F := s*D*q
  (List.range (i+1)).all fun j =>
    (List.range (B+1)).any fun w =>
      decide ((w = 0 ∨ F*m+L*w*E < j*m+E*m) ∧
        b*j+a*(p*(r*k)-1) < a*(w+q*(s*k)) ∧
        a*(p*(r*k))+a*(w+q*(s*k)) ≤ b*N)

variable [CharZero K] [IsAlgClosed K]

theorem FullClass.ratio (h : FullClass r s D c B γ k l P Q R f J)
    (hg : 0 < γ) (hp : 0 < p) (hk : 0 < k) (hu : D ≤ k) (hd : D < c*k)
    (he : r*D+E = r*B*γ) (hf : s*D+F = s*B*γ) (hc : ((γ:ℤ)-c)*↑(r*B:ℕ) ≤ E)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hcard : (group f k).card ≤ L) (hN : i+2*(p*(r*D)) < N)
    (hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ))
    (hi : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b L i N = true) :
    Quiet (P^p) (Q^q) N i := by
  have hr := Nat.zero_lt_of_lt h.left
  have hm := Nat.mul_pos hr (lt_of_le_of_lt (Nat.zero_le _) h.count)
  have hc₀ : (c:ℤ) ≤ ↑(r*D:ℕ)+(↑(s*D:ℕ):ℤ) := by
    have := h.bound
    rw [add_mul] at this
    omega
  refine quiet_ratio h.table hm hg h.source hc₀ he hf hc hp (by omega) ?_
  intro j hj _
  obtain ⟨w,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
  obtain ⟨hw,h₁,h₂⟩ := of_decide_eq_true hh
  have hv : border (P^p) = f^(p*r) := by rw [map_pow,h.first,← pow_mul,mul_comm]
  refine sparse_ratio hv h.monic.ne_zero (Nat.mul_pos hp hr)
    ((h.source.power q).denominator hp) hcard h.masses hw (by omega) hl
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) hi) ?_
  intro t hz d v hwd hy
  have u := h.chart hz hd
  obtain ⟨_,_,path,_,t'⟩ := u.forced hs hab ht
  obtain ⟨rfl,rfl⟩ := path.trivial u hu
  rw [map_pow,map_pow,mul_assoc] at hy
  exact delayed t' (Nat.mul_pos hp (Nat.mul_pos hr hk)) hwd h₁ h₂ hy

omit [CharZero K] [IsAlgClosed K] in
theorem FullClass.ratio_value (h : FullClass r s D c B γ k l P Q R f J)
    (hv : Quiet (P^p) (Q^q) N i) (hp : 0 < p) (hk : 0 < k) (w : ℕ) :
    Value (P^p) (y K^w*Q^q) (p*(r*k)) N i 0 := by
  have ho : (border (P^p)).rootMultiplicity 0 = p*(r*k) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero,h.root]
  simpa [center] using hv.at_order (h.table.monic.pow p).border_monic ho
    (Nat.mul_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) hk)) w

/-- On the first occupied row the last test reads an actual polynomial
    remainder. No choice of the leading units of the two polynomials is made. -/
theorem FullClass.read_ratio (h : FullClass r s D c B γ k l P Q R f J)
    (hv : Quiet (P^p) (Q^q) N i) (hp : 0 < p) (hk : 0 < k) (hu : D ≤ k)
    (hd : D < c*k) (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  have hz := h.chart h.root hd
  obtain ⟨U,V,path,g,t⟩ := hz.forced hs hab ht
  obtain ⟨rfl,rfl⟩ := path.trivial hz hu
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hG
  have hf := t.endForm g path h.first h.second (h.centered 0) hG he hd' (by
    have hm := Nat.mul_pos (Nat.add_pos_left (Nat.zero_lt_of_lt h.left) s) hk
    rw [← add_mul,← Nat.sub_add_cancel hm,Nat.mul_add,Nat.mul_one,ht])
  have hw := h.ratio_value hv hp hk w
  simp only [center,map_zero,add_zero,subst_id] at t hf
  have hr := Nat.zero_lt_of_lt h.left
  obtain ⟨T,hT,hz',hdiv⟩ := hw.weighted_power_leading
    (Nat.mul_pos hp (Nat.mul_pos hr hk)) t.ap t.bp t.first (t.second.inward_power q)
    (y_lead K a b w) hi hN hf.da
  rw [t.second.initial_power] at hdiv
  exact ⟨_,_,T,_,hf,hT,hz'.trans (zero_mul _),hdiv⟩

end J2.MomentOrder
