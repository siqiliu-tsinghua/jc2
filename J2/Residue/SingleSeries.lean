module

public import J2.Residue.SingleFace
public import J2.Residue.Ceiling

/-! # The full range of coefficients forced to vanish by a unique horizontal pole -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {r d W : Polynomial K} {e k N i v w : ℕ}

/-- An apparent pole at zero is absorbed by the shift of an expansion. -/
theorem Expansion.polynomial (h : Expansion r d W e N) (hd : d ≠ 0) (hdiv : d ∣ r*X^k) :
    ∃ (T : Polynomial K) (c : K), c ≠ 0 ∧ X^e*r = d*T ∧ X^N ∣ T-C c*W := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have ha := coprime_linear hu
  rw [map_zero,sub_zero] at ha
  obtain ⟨B,hB⟩ := hdiv
  have hh : U ∣ S := by
    apply ha.symm.pow_right.dvd_of_dvd_mul_left (y := X^k)
    refine ⟨X^e*B,mul_left_cancel₀ hd ?_⟩
    linear_combination -X^k*he + X^e*U*hB
  obtain ⟨T,rfl⟩ := hh
  refine ⟨T,c,hc,mul_right_cancel₀ hU ?_,ha.pow_left.dvd_of_dvd_mul_left ?_⟩
  · linear_combination he
  rwa [mul_sub]

theorem Expansion.vanish (h : Expansion (expand K v r) (expand K v d) W e N)
    (hd : d ≠ 0) (hdiv : d ∣ r*X^k) (hv : 0 < v) (hi : i < N)
    (hl : r ≠ 0 → r.natDegree + w ≤ d.natDegree) (he : e < v*w+i) :
    W.coeff i = 0 := by
  have hx := map_dvd (expand K v) hdiv
  rw [map_mul,map_pow,expand_X,← pow_mul] at hx
  have hn := (expand_ne_zero hv).mpr hd
  obtain ⟨T,c,hc,ht,hW⟩ := h.polynomial hn hx
  have hz : T.coeff i = 0 := by
    by_cases hT : T = 0
    · simp [hT]
    have hr : r ≠ 0 := by
      intro hz
      rw [hz,map_zero,mul_zero] at ht
      exact mul_ne_zero hn hT ht.symm
    have hm := congrArg natDegree ht
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hv).mpr hr),
      natDegree_X_pow,natDegree_mul hn hT,natDegree_expand,natDegree_expand] at hm
    have hh := Nat.mul_le_mul_right v (hl hr)
    rw [add_mul,mul_comm w] at hh
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hb := X_pow_dvd_iff.mp hW i hi
  rw [coeff_sub,hz,zero_sub,neg_eq_zero,coeff_C_mul] at hb
  exact (mul_eq_zero.mp hb).resolve_left hc

variable [CharZero K] [IsAlgClosed K] {P Q T H R : Plane K} {z : K} {A : Polynomial K}
    {p q g a b M u D c l : ℕ}

theorem only_denominator (h : Horizontal P Q T p q a b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hr : Fraction P Q (p*b) A R) (ha : A ≠ 0) :
    ∃ k : ℕ, A*slice P (p*b) ∣ slice R (p*b-1)*X^k := by
  obtain ⟨hp,_,ho⟩ := h.top_orders
  have hd := mul_ne_zero ha hp
  let k := (A*slice P (p*b)).rootMultiplicity 0
  refine ⟨k,?_⟩
  by_cases hn : slice R (p*b-1) = 0
  · rw [hn,zero_mul]; exact dvd_zero _
  apply GD.dvd_of_orders hd
  intro t
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero))]
  by_cases he : t = 0
  · rw [he,order_pow X_ne_zero,simple_order (f := (X:Polynomial K)) (by simp) (by simp),mul_one]
    exact Nat.le_add_left _ _
  obtain ⟨_,_,hj⟩ := h.minimal.keller
  obtain ⟨_,hc⟩ := h.clock
  have hh := hc.no_resonance t
  rw [one_mul] at hh
  have hb := hs t he
  rw [rootMultiplicity_mul hd]
  exact (hr.finite (h.minimal.horizontal h.left).bound hj hp hn (by
    rw [ho]; exact Nat.mul_lt_mul_of_pos_left (by omega) h.data.left_pos)).trans
      (Nat.le_add_right _ _)

/-- Every coefficient above the degree bound vanishes separately. Earlier
coefficients can be nonzero and need no local analysis. -/
theorem single_series_character (h : Branch P Q H z g p q M b u v D c l)
    (hh : Horizontal P Q T p q a b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hb : 0 < p*b) (hn : 0 < N) (he : q*D+u = p*D+e)
    (hw : 0 < w) (ht : w*b ≤ a ∨ (w-1)*b < a ∧ 1 < w) :
    ∃ (U V B W : Plane K) (J : K),
      Poles.Face p q D c b U V (GD.unitLeading (col H)) J ∧
      Cover.Character u v (p*D) U ∧ Cover.Character u v (q*D) V ∧
      Piece U V B W (p*b) N ∧ border B = border U ∧
      ∀ i < N, e < v*w+i → entry W i (p*b-1) = 0 := by
  have hP := h.minimal.horizontal hh.left
  have hQ := h.minimal.horizontal_right hh.right
  obtain ⟨n,R,hr⟩ := fraction hP.bound hb hQ.bound
  have hm := pow_ne_zero n hh.top_orders.1
  obtain ⟨U,V,L,W,J,hf,hU,hV,hW,hl,hx⟩ := h.face_piece_character hP hb he hn hr
  obtain ⟨k,hk⟩ := only_denominator hh hs hr hm
  refine ⟨U,V,L,W,J,hf,hU,hV,hW,hl,?_⟩
  intro i hi hi'
  rw [← slice_coeff]
  apply hx.vanish (mul_ne_zero hm hh.top_orders.1) hk h.edge.pos hi _ hi'
  intro hne
  rcases ht with ht|⟨ht,h₁⟩
  · exact hh.infinity hr hm hne hw ht
  have := hh.ceiling hr hm hne (by omega : 0 < w-1) ht
  omega

/-- Every coefficient above the degree bound vanishes separately. Earlier
coefficients can be nonzero and need no local analysis. -/
theorem single_series (h : Branch P Q H z g p q M b u v D c l)
    (hh : Horizontal P Q T p q a b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hb : 0 < p*b) (hn : 0 < N) (he : q*D+u = p*D+e)
    (hw : 0 < w) (ht : w*b ≤ a ∨ (w-1)*b < a ∧ 1 < w) :
    ∃ (U V B W : Plane K) (J : K),
      Poles.Face p q D c b U V (GD.unitLeading (col H)) J ∧
      Piece U V B W (p*b) N ∧ border B = border U ∧
      ∀ i < N, e < v*w+i → entry W i (p*b-1) = 0 := by
  obtain ⟨U,V,B,W,J,hf,_,_,hW,hl,he'⟩ := single_series_character h hh hs hb hn he hw ht
  exact ⟨U,V,B,W,J,hf,hW,hl,he'⟩

end J2.Residue
