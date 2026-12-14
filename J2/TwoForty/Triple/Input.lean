module

public import J2.Poles.SideCap
public import J2.Poles.Three
public import J2.Poles.Adjacent
public import J2.Twin.Input

/-! # The three equal clusters of the side of slope nine halves -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H L : Plane K} {z a : K} {l r n : ℕ}
    {f : Polynomial K}

def base (a : K) := X*(X-C a)*(X-C (-a))

theorem base_monic (a : K) : (base a).Monic :=
  (monic_X.mul (monic_X_sub_C a)).mul (monic_X_sub_C _)

theorem base_degree (a : K) : (base a).natDegree = 3 := by
  rw [base,(monic_X.mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C _),
    monic_X.natDegree_mul (monic_X_sub_C _)]
  simp

theorem at_zero (ha : a ≠ 0) : (base a).rootMultiplicity 0 = 1 := by
  rw [base,mul_assoc,rootMultiplicity_mul (by rw [← mul_assoc];exact (base_monic _).ne_zero),
    rootMultiplicity_eq_zero (p := (X-C a)*(X-C (-a))) (by simp [IsRoot,ha]),
    add_zero,row_order_zero,natTrailingDegree_X]

theorem shape [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 60 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q L 3 4 60 48 12 12 4 9 2 l 12 7) :
    ∃ a : K, a ≠ 0 ∧ GD.unitLeading (col L) = base a^4 := by
  have hl : l = 4 := by have := s.rise; omega
  obtain ⟨p,_,hp,_,hs,_⟩ := s.powers
  have hv (b : K) : 4 ∣ (col L).rootMultiplicity b :=
    h.inherit_step.order (later_mixed (by decide) (by decide : 2*4 < 9*1)) s.first
      hs hp s.nz (μ := fun F => ((col F).rootMultiplicity b:ℤ)) (Opposite.scales_col b) rfl
  obtain ⟨u,he,hn⟩ := order_factor s.col_ne 0
  have hu : u ≠ 0 := fun hz => hn (by rw [hz,eval_zero])
  have hd := s.col_degree
  rw [he,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hu,natDegree_pow,
    natDegree_X_sub_C,s.col_zero] at hd
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root u (by
    rw [degree_eq_natDegree hu,show u.natDegree = 8 by omega]; decide)
  have ha' : a ≠ 0 := by intro h₀; subst a; exact hn ha
  have hr : 0 < (col L).rootMultiplicity a := (rootMultiplicity_pos s.col_ne).mpr
    (by rw [he,IsRoot,eval_mul,IsRoot.def.mp ha,mul_zero])
  have h₁ : (col L).rootMultiplicity a = 4 :=
    le_antisymm ((s.col_order_le ha').trans_eq hl) (Nat.le_of_dvd hr (hv a))
  obtain ⟨_,ho⟩ := s.col_supported.orbits s.vp' s.col_ne
  have h₂ : (col L).rootMultiplicity (-a) = 4 := by
    rw [ho.order (neg_ne_zero.mpr ha'),neg_sq,← ho.order ha',h₁]
  refine ⟨a,ha',?_⟩
  rw [base,mul_pow,mul_pow]
  exact three_exact (GD.unit_monic s.col_ne) ((GD.unit_degree s.col_ne).trans s.col_degree)
    ha' (neg_ne_zero.mpr ha') (neg_ne_self.mpr ha').symm
    ((GD.unit_order s.col_ne _).trans s.col_zero) ((GD.unit_order s.col_ne _).trans h₁)
    ((GD.unit_order s.col_ne _).trans h₂)

structure Input (P : Plane K) (a : K) (f : Polynomial K) (r n : ℕ) : Prop where
  first : border P = base a^n
  parity : Congruent P 2 n
  low : Bound (inward 1 1) P (-(n:ℤ))
  innerFace : ∃ p : K, p ≠ 0 ∧ border (inner n P) = C p*f^r

theorem Input.shear {i : ℕ} (h : Input P a f r n) (w : K) (hi : 2 ≤ i)
    (hw : w = 0 ∨ i ≡ 1 [MOD 2]) :
    Input (subst (x K) (shiftY i w) P) a f r n := by
  obtain ⟨p,hp,he⟩ := h.innerFace
  obtain ⟨h₁,h₂⟩ := inner_shift h.low hi w
  exact ⟨(border_shear P (show 0 < i by omega) w).trans h.first,h.parity.shift hw,h₁,p,hp,h₂.trans he⟩

open MvPolynomial in
theorem normalize {p q : K} (ha : GD.unitLeading (col L) = base a^4)
    (hL : col L ≠ 0) (hH : col H ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hu : Bound (mixed 9 2) P (↑(r*12:ℕ))) (hv : Bound (mixed 4 1) P (↑(r*4:ℕ)))
    (he : face (mixed 9 2) (↑(r*12:ℕ)) P = MvPolynomial.C p*L^r)
    (hf : face (mixed 4 1) (↑(r*4:ℕ)) P = MvPolynomial.C q*H^r) :
    ∃ c : K, c ≠ 0 ∧ Input (MvPolynomial.C c*reindex (mixed 9 2) (↑(r*12:ℕ)) 1 P)
      a (GD.unitLeading (col H)) r (r*4) := by
  let b := p*(col L).leadingCoeff^r
  have hb : b ≠ 0 := mul_ne_zero hp (pow_ne_zero r (leadingCoeff_ne_zero.mpr hL))
  obtain ⟨hh,ht⟩ := Bound.ramified_gap (u := 9) (v := 2) (d := 1) (m := r*4)
    (w := 4) hu hv (by ring) rfl
  have h₁ : border (reindex (mixed 9 2) (↑(r*12:ℕ)) 1 P) = Polynomial.C b*base a^(r*4) := by
    rw [hu.border_reindex]
    change col _ = _
    rw [he,map_mul,col_C,map_pow,Twin.recover hL,ha,← pow_mul,mul_comm 4]
  refine ⟨b⁻¹,inv_ne_zero hb,?_,?_,Bound.C_mul (by simpa using hh) _,?_⟩
  · rw [map_mul,border_C,h₁,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  · apply Cover.scaled
    intro t h
    have hg := Cover.parity (u := 9) (v := 2) (by decide) hu t h
    rw [Nat.ModEq] at hg ⊢
    omega
  · have hh' : inner (r*4) (reindex (mixed 9 2) (↑(r*12:ℕ)) 1 P) =
        ramify 2 (reindex (mixed 4 1) (↑(r*4:ℕ)) 1 P) := by
      simpa [inner] using ht
    refine ⟨b⁻¹*(q*(col H).leadingCoeff^r),
      mul_ne_zero (inv_ne_zero hb) (mul_ne_zero hq (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hH))),?_⟩
    have h₂ : border (reindex (mixed 4 1) (↑(r*4:ℕ)) 1 P) =
        Polynomial.C (q*(col H).leadingCoeff^r)*(GD.unitLeading (col H))^r := by
      rw [hv.border_reindex]
      change col _ = _
      rw [hf,map_mul,col_C,map_pow,Twin.recover hH]
    rw [inner,reindex_C_mul,← inner,hh',map_mul,border_C,border_ramify (by decide),h₂,← mul_assoc,← map_mul]

structure Frame (P Q : Plane K) (a J : K) (f : Polynomial K) : Prop where
  nz : a ≠ 0
  left : Input P a f 3 12
  right : Input Q a f 4 16
  first : Bound ordinary P 36
  second : Bound ordinary Q 48
  jn : J ≠ 0
  equation : localJac 36 48 P Q = MvPolynomial.C J*x K^77
  monic : f.Monic
  degree : f.natDegree = 4
  root : ∃ z : K, f.rootMultiplicity z = 3

variable [CharZero K] [IsAlgClosed K]

theorem lower {J : K} (ha : a ≠ 0) (h₁ : Input P a f 3 12) (h₂ : Input Q a f 4 16)
    (h₃ : Level (dir 1 11) P 36) (hj : J ≠ 0)
    (he : localJac 36 48 P Q = MvPolynomial.C J*x K^77)
    (hm : f.Monic) (hd : f.natDegree = 4) (hr : ∃ z : K, f.rootMultiplicity z = 3) :
    ∃ U V, Frame U V a J f := by
  have hf := (base_monic a).ne_zero
  have h₀ : (base a^12).rootMultiplicity 0 = 12 := by rw [order_pow hf,at_zero ha]
  have ht : (base a^12).natDegree = 36 := by rw [natDegree_pow,base_degree]
  have hh : AxisData 36 48 7 77 P Q (base a^12) (base a^16) J :=
    ⟨h₁.first,h₂.first,pow_ne_zero _ hf,pow_ne_zero _ hf,by decide,ht,
      not_full_of_order (pow_ne_zero _ hf) (by rw [h₀];decide) (by rw [h₀,ht];decide),
      by decide,rfl,by intro i hi hi'; omega,hj,he⟩
  obtain ⟨U,V,hh',⟨g₁,g₂⟩,hp,hq⟩ := hh.lower_keep (l := 11)
    (R := fun F G => Input F a f 3 12 ∧ Input G a f 4 16)
    (by decide) h₃ ⟨h₁,h₂⟩ (by
      intro U V i z hi h hw
      have hc : Congruent U 2 36 := h.1.parity
      have hz := hc.pure_shift hw hh.mp
      exact ⟨h.1.shear z hi hz,h.2.shear z hi hz⟩)
  exact ⟨_,_,ha,g₁,g₂,hp,hq,hj,hh'.equation,hm,hd,hr⟩

theorem input (h : Branch P Q H z 60 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q L 3 4 60 48 12 12 4 9 2 l 12 7) :
    ∃ U V a J, Frame U V a J (GD.unitLeading (col H)) := by
  obtain ⟨a,ha,hb⟩ := shape h s
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := s.powers
  obtain ⟨u,v,hu,hv,h₃,h₄⟩ := h.powers
  obtain ⟨c,hc,hP⟩ := normalize (r := 3) hb s.col_ne h.col_ne hp hu s.first.bound
    h.leading_left.bound h₁ h₃
  obtain ⟨d,hd,hQ⟩ := normalize (r := 4) hb s.col_ne h.col_ne hq hv s.second.bound
    h.leading_right.bound h₂ h₄
  obtain ⟨J,hJ,hj⟩ := h.minimal.keller
  have h₅ := Cover.high (by decide : 12+2*60 = 12*(9+2)) s.degrees.left s.first.bound
  have hn : c*d*(-((2:ℤ):K)*J) ≠ 0 := by simp [hc,hd,hJ]
  obtain ⟨U,V,g⟩ := lower ha hP hQ (h₅.C_mul c) hn (by
    rw [localJac_scale,map_mul MvPolynomial.C (c*d),mul_assoc (MvPolynomial.C (c*d))]
    congr 1
    exact column_source s.first.bound s.second.bound hj)
    (GD.unit_monic h.col_ne) ((GD.unit_degree h.col_ne).trans h.col_degree)
    ⟨_,(GD.unit_order h.col_ne _).trans h.col_order⟩
  exact ⟨U,V,a,_,g⟩

end J2.TwoForty.First
