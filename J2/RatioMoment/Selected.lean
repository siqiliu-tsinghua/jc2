module

public import J2.RatioMoment.Rounding
public import J2.RatioMoment.Heavy

/-! # An isolated terminal root after any number of integral translations -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V : Plane K} {f : K[X]} {J z : K}
    {m k i N d E F r s D c B p q a b w : ℕ}

open scoped Classical

/-- Candidate test counts at all indices through i. The allowed number
at the selected root depends on its final slope, including earlier shifts. -/
def allowance (r s D B k p q a b i N : ℕ) : Bool :=
  (List.range (i+1)).all fun j =>
    (List.range (B+1)).any fun d =>
      room (p*(r*B)) (p*(r*k)) (p*(r*D)) (s*D*q) j d &&
      decide (b*j+a*(p*(r*k)-1) < a*(d+q*(s*k)) ∧
        a*(p*(r*k))+a*(d+q*(s*k)) ≤ b*N)

structure Selected (r s D c B k p q : ℕ) (P Q : Plane K) (f : K[X]) (J z : K) : Prop
    extends Face r s D c B P Q f J where
  root : f.rootMultiplicity z = k
  light : ∀ t, t ≠ z → c*f.rootMultiplicity t ≤ D
  window : Control (P^p) (Q^q) (p*(r*B)) (p*(r*D)) (s*D*q)

namespace Selected

variable (h : Selected r s D c B k p q P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem order (t : K) : (border (P^p)).rootMultiplicity t = p*(r*f.rootMultiplicity t) := by
  rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]

omit [CharZero K] in
theorem move (hp : 0 < p) (hk : 0 < k) (hn : 0 < N)
    (prev : ∀ j < i, Quiet (P^p) (Q^q) N j)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    {v : K} (hv : Value (center z (P^p)) (y K^w*center z (Q^q)) (p*(r*k)) N i v) :
    Value (U^p) (y K^w*V^q) (p*(r*k)) N i v := by
  have hr := Nat.zero_lt_of_lt h.left
  have ht := Nat.mul_pos hp (Nat.mul_pos hr hk)
  have hm := before prev h.window.pos h.window.monic h.window.degree hn ht
    ((h.order z).trans (by rw [h.root]))
  rw [map_pow,map_pow] at hm hv
  exact hm.through ht path hv rfl

theorem quiet (hp : 0 < p) (hk : 0 < k) (he : p*(r*D) ≤ s*D*q)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    (t : Tie U V r s k a b)
    (hN : i+2*(p*(r*D)) < N) (hb : allowance r s D B k p q a b i N = true) :
    Quiet (P^p) (Q^q) N i := by
  have hr := Nat.zero_lt_of_lt h.left
  refine h.window.quiet (by omega) ?_
  intro j hj prev
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨h₀,h₁,h₂⟩ := hd
  refine rounded ((h.source.power q).denominator hp) (Nat.mul_pos hp (Nat.mul_pos hr h.dp))
    he h.window.monic h.window.degree ((h.order z).trans (by rw [h.root]))
    (Nat.mul_pos hp (Nat.mul_pos hr hk)) ?_ (by omega) prev h₀ ?_
  · intro w hw
    rw [h.order]
    have hh := Nat.mul_le_mul_left (p*r) (h.light w hw)
    zify at hh
    push_cast at hh ⊢
    linear_combination hh
  intro w v hw hv
  exact delayed t (Nat.mul_pos hp (Nat.mul_pos hr hk)) hw h₁ h₂
    (h.move hp hk (by omega) prev path hv)

/-- The first accessible leading term of the selected pole is zero in
the corresponding angular quotient. -/
theorem read_of_quiet (hp : 0 < p) (hk : 0 < k)
    (hd : D < c*k) (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hn : 0 < N) (hq : ∀ j ≤ i, Quiet (P^p) (Q^q) N j) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  have hz := h.chart h.root hd
  obtain ⟨U,V,path,g,t⟩ := hz.forced hs hab ht
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hG
  have hf := t.endForm g path h.first h.second (h.centered z) hG he hd' (by
    have hm := Nat.mul_pos (Nat.add_pos_left (Nat.zero_lt_of_lt h.left) s) hk
    rw [← add_mul,← Nat.sub_add_cancel hm,Nat.mul_add,Nat.mul_one,ht])
  have hm := Nat.mul_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) hk)
  have hv := (hq i le_rfl).at_order h.window.monic ((h.order z).trans (by rw [h.root])) hm w
  have hw := h.move hp hk hn (fun j hj => hq _ hj.le) path hv
  have hr := Nat.zero_lt_of_lt h.left
  obtain ⟨T,hT,hz',hdiv⟩ := hw.weighted_power_leading
    (Nat.mul_pos hp (Nat.mul_pos hr hk)) t.ap t.bp t.first (t.second.inward_power q)
    (y_lead K a b w) hi hN hf.da
  rw [t.second.initial_power] at hdiv
  exact ⟨_,_,T,_,hf,hT,hz'.trans (zero_mul _),hdiv⟩

theorem read (hp : 0 < p) (hk : 0 < k) (hf' : p*(r*D) ≤ s*D*q)
    (hd : D < c*k) (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (he : b*D = a*k+d) (hd' : 0 < d)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hl : i+2*(p*(r*D)) < N) (hb : allowance r s D B k p q a b i N = true) :
    ∃ A B T : K[X], ∃ x : K, EndForm r s k b A B x ((b:K)*J/d) ∧
      T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧ A^p ∣ X^w*B^q-T := by
  apply h.read_of_quiet hp hk hd hs hab ht he hd' hi hN (N := N) (by omega)
  obtain ⟨U,V,path,_,t⟩ := (h.chart h.root hd).forced hs hab ht
  intro j hj
  apply h.quiet hp hk hf' path t (by omega)
  apply List.all_eq_true.mpr
  intro l hl
  have := List.mem_range.mp hl
  exact List.all_eq_true.mp hb l (List.mem_range.mpr (by omega))

/-- If each of the other roots is too small to contribute even one test,
charge the entire budget only to the selected root. -/
theorem quiet_light {l : ℕ} (hp : 0 < p) (hk : l < k)
    (hten : ∀ t, t ≠ z → f.rootMultiplicity t ≤ l)
    (hd : D < c*k) (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hN : i+2*(p*(r*D)) < N) (hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ))
    (hi : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b 1 i N = true) :
    ∀ j ≤ i, Quiet (P^p) (Q^q) N j := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart h.root hd).forced hs hab ht
  have hz (x : K) (hx : f.rootMultiplicity x = k) : x = z := by
    by_contra hn
    have := hten x hn
    omega
  have hc : (group f k).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (hz x (Finset.mem_filter.mp hx).2).trans (hz y (Finset.mem_filter.mp hy).2).symm
  have hm (x : K) : f.rootMultiplicity x ≤ l ∨ f.rootMultiplicity x = k := by
    by_cases he : x = z
    · exact Or.inr (he ▸ h.root)
    exact Or.inl (hten x he)
  intro j hj
  refine h.window.quiet (by omega) ?_
  intro n hn prev
  obtain ⟨w,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb n (List.mem_range.mpr (by omega)))
  obtain ⟨hw,h₁,h₂⟩ := of_decide_eq_true hh
  have hv : border (P^p) = f^(p*r) := by rw [map_pow,h.first,← pow_mul,mul_comm]
  have hr := Nat.zero_lt_of_lt h.left
  refine sparse_ratio hv h.monic.ne_zero (Nat.mul_pos hp hr)
    ((h.source.power q).denominator hp) hc hm hw (by omega) hl
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) hi) ?_
  intro x hx d v hwd hy
  obtain rfl := hz x hx
  rw [mul_assoc] at hy
  exact delayed t (Nat.mul_pos hp (Nat.mul_pos hr (by omega))) hwd h₁ h₂
    (h.move hp (by omega) (by omega) prev path hy)

end Selected

theorem of_data {γ l : ℕ} (h : Data r s D c B γ P Q R f J)
    (hz : f.rootMultiplicity z = k) (hs : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ l)
    (hl : c*l ≤ D) (hp : 0 < p) (q : ℕ) (hγ : 0 < γ) (hm : 0 < B)
    (hb : D ≤ B*γ) (hc : D ≤ c*B) :
    Selected r s D c B k p q P Q f J z := by
  refine ⟨h.toFace,hz,fun t ht => (Nat.mul_le_mul_left c (hs t ht)).trans hl,?_⟩
  have hh := h.bound
  rw [add_mul] at hh
  have hr := Nat.zero_lt_of_lt h.left
  refine of_table h.table (Nat.mul_pos hr hm) hγ h.source (by omega)
    (E' := r*(B*γ-D)) (F' := s*(B*γ-D)) ?_ ?_ ?_ hp q
  · rw [mul_assoc,← mul_add,Nat.add_sub_of_le hb]
  · rw [mul_assoc,← mul_add,Nat.add_sub_of_le hb]
  push_cast
  rw [Nat.cast_sub hb,Nat.cast_mul]
  have hu := Nat.mul_le_mul_left r hc
  zify at hu
  linear_combination hu

end J2.RatioMoment
