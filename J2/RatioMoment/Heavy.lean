module

public import J2.RatioMoment.Translation

/-! # Isolating a group of terminal roots even when the horizontal top is not a monomial -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T R U V H : Plane K} {z : K} {F : K[X]}
    {r s g M A B u v D c k e N n p j i : ℕ}

variable {f : K[X]} {J : K} {a b l L : ℕ}

open scoped Classical

structure Heavy (r s D c B k l p q : ℕ) (U V : Plane K) (f : K[X]) (J x : K) : Prop
    extends Face r s D c B U V f J where
  root : f.rootMultiplicity x = k
  masses : ∀ t, f.rootMultiplicity t ≤ l ∨ f.rootMultiplicity t = k
  count : (group f k).card*k < B
  window : Control (U^p) (V^q) (p*(r*B)) (p*(r*D)) (s*D*q)

theorem input (g : Branch P Q H z (A+B) r s M B u v D c k)
    (t : Centered P Q r s A B M) (ha : B ≤ A) (hm : A ≤ M+B)
    (hb : D+v*M = u*B) (he : s*D*p+u = n*(r*D)+e)
    (hn : 0 < n) (hp : 0 < p) (h₀ : D ≤ c*(l+1)) (hk : l < k)
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      t.2.all fun j => decide (j ≤ l ∨ j = k)) = true) :
    ∃ U V : Plane K, ∃ f J x, Heavy r s D c B k l n p U V f J x := by
  obtain ⟨T,h⟩ := t.toNormal.horizontal_data
  have hd := Nat.mul_pos hn (Nat.mul_pos h.data.left_pos h.pos)
  obtain ⟨U,V,J,w,sr⟩ := series g (h.minimal.horizontal h.left) hd (p := p) (e := e)
    (by rw [mul_comm p]; exact he)
  obtain ⟨x,_,hx,_⟩ := Cover.orbit g
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hh := g.column_positions ho
  have hmem := List.all_eq_true.mp hc _ (g.corners ho hz)
  have hpos := Cover.positive_zero g
  obtain ⟨_,hclock⟩ := w.clock
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity 0 ≤ l := Nat.le_of_lt_succ
    (Nat.lt_of_mul_lt_mul_left ((lt_of_le_of_ne hpos.2 (hclock.no_resonance 0)).trans_le h₀))
  refine ⟨_,_,_,_,x,w,hx x rfl,?_,?_,?_⟩
  · intro a
    by_cases hu : a = 0
    · rw [hu]; exact Or.inl h₁
    rw [hh.order hu]
    by_cases h' : L.rootMultiplicity (a^v) ≤ l
    · exact Or.inl h'
    have hm' := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr
      (by omega : 0 < L.rootMultiplicity (a^v)),rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hmem _ hm')
  · rw [← w.degree]
    exact group_lt w.monic.ne_zero hpos.1 (h₁.trans_lt hk).ne
  exact control h ha (h.only_center t hm) (h.order_zero t) hp hn g.edge.pos sr hb he
    (by rw [map_pow,w.first]; exact (w.monic.pow _).pow _)
    (by rw [map_pow,w.first,natDegree_pow,natDegree_pow,w.degree])

variable {q : ℕ}

/-- The tests for every heavy root pass through integral shifts, because the
earlier indices have vanished separately at each root. -/
theorem quiet_group (h : Face r s D c B P Q f J)
    (hw : Control (P^p) (Q^q) (p*(r*B)) (p*(r*D)) (s*D*q))
    (hmass : ∀ t, f.rootMultiplicity t ≤ l ∨ f.rootMultiplicity t = k)
    (hp : 0 < p) (hk : 0 < k) (hd : D < c*k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hcard : (group f k).card ≤ L) (hN : i+2*(p*(r*D)) < N)
    (hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ))
    (hi : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b L i N = true) :
    ∀ j ≤ i, Quiet (P^p) (Q^q) N j := by
  have hr := Nat.zero_lt_of_lt h.left
  intro n hn
  refine hw.quiet (by omega) ?_
  intro j hj prev
  obtain ⟨w,_,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb j (List.mem_range.mpr (by omega)))
  obtain ⟨hw',h₁,h₂⟩ := of_decide_eq_true hh
  have hv : border (P^p) = f^(p*r) := by rw [map_pow,h.first,← pow_mul,mul_comm]
  refine sparse_ratio hv h.monic.ne_zero (Nat.mul_pos hp hr)
    ((h.source.power q).denominator hp) hcard hmass hw' (by omega) hl
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) hi) ?_
  intro t hz d v hwd hy
  have u := h.chart hz hd
  obtain ⟨_,_,path,_,t'⟩ := u.forced hs hab ht
  have hm := Nat.mul_pos hp (Nat.mul_pos hr hk)
  have ho : (border (P^p)).rootMultiplicity t = p*(r*k) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero,hz]
  have hh := before prev hw.pos hw.monic hw.degree (by omega) hm ho
  rw [map_pow,map_pow] at hh
  rw [map_pow,map_pow,mul_assoc] at hy
  exact delayed t' hm hwd h₁ h₂ (hh.through hm path hy rfl)

theorem Heavy.quiet (h : Heavy r s D c B k l p q P Q f J z)
    (hp : 0 < p) (hk : 0 < k) (_hu : D ≤ k) (hd : D < c*k)
    (hs : Sieve.children r s D c k (Sieve.survives r s k) = false)
    (hab : a.Coprime b) (ht : b*((r+s)*D-c) = a*((r+s)*k-1))
    (hcard : (group f k).card ≤ L) (hN : i+2*(p*(r*D)) < N)
    (hl : (c:ℤ)*↑(p*r*l:ℕ) ≤ ↑(p*(r*D):ℕ))
    (hi : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ)*↑(p*r*l:ℕ) < ↑(p*(r*D):ℕ))
    (hb : budget r s D B k p q a b L i N = true) :
    Quiet (P^p) (Q^q) N i := by
  exact quiet_group h.toFace h.window h.masses hp hk hd hs hab ht hcard hN hl hi hb i le_rfl

omit [CharZero K] [IsAlgClosed K] in
theorem Heavy.value (h : Heavy r s D c B k l p q P Q f J z)
    (hv : Quiet (P^p) (Q^q) N i) (hp : 0 < p) (hk : 0 < k) (w : ℕ) :
    Value (center z P^p) (y K^w*center z Q^q) (p*(r*k)) N i 0 := by
  have ho : (border (P^p)).rootMultiplicity z = p*(r*k) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero,h.root]
  simpa only [map_pow] using hv.at_order h.window.monic ho
    (Nat.mul_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) hk)) w

theorem Heavy.read {w d : ℕ} (h : Heavy r s D c B k l p q P Q f J z)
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
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero z
  rw [h.root] at hG
  have hf := t.endForm g path h.first h.second (h.centered z) hG he hd' (by
    have hm := Nat.mul_pos (Nat.add_pos_left (Nat.zero_lt_of_lt h.left) s) hk
    rw [← add_mul,← Nat.sub_add_cancel hm,Nat.mul_add,Nat.mul_one,ht])
  have hw := h.value hv hp hk w
  have hr := Nat.zero_lt_of_lt h.left
  obtain ⟨T,hT,hz',hdiv⟩ := hw.weighted_power_leading
    (Nat.mul_pos hp (Nat.mul_pos hr hk)) t.ap t.bp t.first (t.second.inward_power q)
    (y_lead K a b w) hi hN hf.da
  rw [t.second.initial_power] at hdiv
  exact ⟨_,_,T,_,hf,hT,hz'.trans (zero_mul _),hdiv⟩

end J2.RatioMoment
