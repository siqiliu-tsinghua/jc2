module

public import J2.Seventeen.Column
public import J2.Poles.ClockTwo
public import J2.Poles.FourCases

/-! # Primitive outer weights and the candidates for a proper split -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

abbrev edge (m : ℕ) (P : Plane K) (a b : ℕ) := faceCol (dir b a) ((↑(2*m:ℕ))*(a:ℤ)) P

theorem primitive_gaps (hc : Nat.Coprime a b) : Gaps b (edge m P a b) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_dir,he] at h₁
  rw [wt_dir,ht'] at h₂
  have h₃ : b ∣ a*(j-i) := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_sub hij.le]
    refine ⟨(d 0:ℤ)-t 0,?_⟩
    linear_combination h₂-h₁
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hc.symm.dvd_of_dvd_mul_left h₃)
  omega

theorem reduce_level (hx : 0 < w 0) (hy : 0 < w 1) (hp : Level w P (2*m)) :
    ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧
      w 0 = c*b ∧ w 1 = c*a ∧ Level (dir b a) P (2*m) ∧
      faceCol w ((↑(2*m:ℕ))*w 1) P = edge m P a b := by
  obtain ⟨a,b,c,ha,hb,hc,hco,h₁,h₂⟩ := reduce_pair hy hx
  have hw (m : Exponent) : wt w m = c*wt (dir b a) m := by
    rw [wt_pair,wt_dir,h₁,h₂]; ring
  have he : (↑(2*m:ℕ))*w 1 = c*((↑(2*m:ℕ))*(a:ℤ)) := by rw [h₁]; ring
  refine ⟨a,b,c,ha,hb,hc,hco,h₂,h₁,?_,?_⟩
  · intro d hd
    have hh := hp d hd
    rw [hw,he] at hh
    exact le_of_mul_le_mul_left hh hc
  rw [faceCol,rescale_face hc.ne' hw he]
  rfl

/-- The only proper exterior slopes above zero radial degree. -/
def Allowed (m a b : ℕ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
  (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5) ∨ (m = 24 ∧ a = 3 ∧ b = 5) ∨ (m = 24 ∧ a = 2 ∧ b = 7)

theorem allowed (hm : m = 21 ∨ m = 24) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hl : 12*b < 2*m*a)
    (hu : a < 2*b) (hk : 0 < k) (hlk : 6*k < 2*m) (hs : 6*(b+k) ≤ 2*m ∨ 6*(b*k) ≤ 2*m)
    (hd : 2*m*a-12*b ∣ (2*b-a)*(6*k)) : Allowed m a b := by
  rcases hm with rfl|rfl
  · have hw : b ≤ 7 := by have := Nat.le_mul_of_pos_right b hk; omega
    have ht : ∀ a : Fin 14, ∀ b : Fin 8, ∀ k : Fin 7, 0 < a.val → 0 < b.val →
        a.val.Coprime b.val → 12*b.val < 42*a.val → a.val < 2*b.val → 0 < k.val →
        (b.val+k.val ≤ 7 ∨ b.val*k.val ≤ 7) →
        42*a.val-12*b.val ∣ (2*b.val-a.val)*(6*k.val) → Allowed 21 a.val b.val := by
      unfold Allowed
      decide +kernel
    exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hc hl hu hk (by dsimp; omega) hd
  · have hw : b ≤ 8 := by have := Nat.le_mul_of_pos_right b hk; omega
    have ht : ∀ a : Fin 16, ∀ b : Fin 9, ∀ k : Fin 8, 0 < a.val → 0 < b.val →
        a.val.Coprime b.val → 12*b.val < 48*a.val → a.val < 2*b.val → 0 < k.val →
        (b.val+k.val ≤ 8 ∨ b.val*k.val ≤ 8) →
        48*a.val-12*b.val ∣ (2*b.val-a.val)*(6*k.val) → Allowed 24 a.val b.val := by
      unfold Allowed
      decide +kernel
    exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ ha hb hc hl hu hk (by dsimp; omega) hd

structure Frame (m : ℕ) (P : Plane K) (a b : ℕ) (stride : ℕ := 6) : Prop where
  ap : 0 < a
  bp : 0 < b
  cop : a.Coprime b
  level : Level (dir b a) P (2*m)
  ne : edge m P a b ≠ 0
  degree : (edge m P a b).natDegree = (2*m)
  step : ∀ z : K, stride ∣ (edge m P a b).rootMultiplicity z

namespace Column

variable (h : Column m γ P Q R H J)
include h

theorem vertex : idx 0 (2*m) ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.first,← h.degree,← natDegree_pow,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (h.monic.pow _).ne_zero

theorem tall : Tall P 12 2 (H^2) := by
  have hn := h.monic.pow 2
  refine ⟨by decide,by decide,layer_border h.first hn.ne_zero _,
    not_full_of_order hn.ne_zero (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.root]; decide
  · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; have := h.multiple; omega
  rw [natDegree_pow,h.degree]; have := h.multiple; omega

variable [CharZero K] [IsAlgClosed K]

theorem frame (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hl : 12*b < 2*m*a) (hp : Level (dir b a) P (2*m)) : Frame m P a b := by
  obtain ⟨_,ho⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 18)
    h.jn (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation
  have hx : 0 < dir b a 0 := by simpa
  have hy : 0 < dir b a 1 := by simpa
  have ht : Top (dir b a) P ((↑(2*m:ℕ))*(a:ℤ)) := top_of_mem hp h.vertex (by simp [wt_idx])
  refine ⟨ha,hb,hc,hp,ht.faceCol_ne hx.ne',hp.faceCol_degree h.vertex hx hy,?_⟩
  intro z
  have hh := (ho hy hx.ne' (by rw [dir_zero]; omega : dir b a 0*12 < (↑(2*m:ℕ))*(a:ℤ)) ht z).2
  unfold edge
  omega

theorem guide (ha : 0 < a) (hl : 12*b < 2*m*a) (hp : Level (dir b a) P (2*m)) :
    Level (dir b a) Q (3*m) := by
  obtain ⟨hg,_⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 18)
    h.jn (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation
  have hq : Q ≠ 0 := fun he => (h.monic.pow 3).ne_zero (by rw [← h.second,he,map_zero])
  obtain ⟨t,ht⟩ := top_exists (dir b a) hq
  have hv := hg (by simpa : 0 < dir b a 1)
    (by rw [dir_zero]; omega : dir b a 0*12 < (↑(2*m:ℕ))*(a:ℤ))
    (top_of_mem hp h.vertex (by simp [wt_idx])) ht
  apply ht.bound.mono
  rw [dir_zero] at hv
  rw [dir_one]
  have : (↑(3*m:ℕ):ℤ)*a*2 = (↑(2*m:ℕ):ℤ)*a*3 := by push_cast; ring
  omega

end Column

/-- A proper outer face has a pole of this mass at a root in an orbit
of length b, or at the fixed point with a further orbit present. -/
def Possible (m a b : ℕ) : Prop :=
  ∃ k, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 12*b < 2*m*a ∧ a < 2*b ∧
    0 < k ∧ 6*k < 2*m ∧ (6*(b+k) ≤ 2*m ∨ 6*(b*k) ≤ 2*m) ∧
    2*m*a-12*b ∣ (2*b-a)*(6*k)

theorem Possible.allowed (hs : Possible m a b) (hm : m = 21 ∨ m = 24) : Allowed m a b := by
  obtain ⟨_,ha,hb,hc,hl,hu,hk,hlk,he,hd⟩ := hs
  exact Seventeen.allowed hm ha hb hc hl hu hk hlk he hd

theorem Column.possible [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
    (r : Frame m P a b) (hl : 12*b < 2*m*a)
    (hs : ∀ z, (edge m P a b).rootMultiplicity z ≠ (2*m)) :
    Possible m a b ∧ ∃ z, 0 < (edge m P a b).rootMultiplicity z ∧
      2*m*a-12*b ∣ (2*b-a)*(edge m P a b).rootMultiplicity z := by
  have hx : 0 < dir b a 0 := by simpa using r.bp
  have hy : 0 < dir b a 1 := by simpa using r.ap
  have hp : ¬∃ z, PureRow (dir b a) P (2*m) z := by
    rintro ⟨z,c,hc,he⟩
    apply hs z
    change edge m P a b = _ at he
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
      rootMultiplicity_X_sub_C_pow]
  obtain ⟨hu,z,hz,he⟩ := outer_pole (E := 12) (F := 18) (n := 28) h.equation h.jn
    (c := 2) rfl h.vertex (by have := h.multiple; omega) (by have := h.multiple; omega) hx hy (by rw [dir_zero,dir_one]; omega)
    r.level hp
  change 0 < (edge m P a b).rootMultiplicity z at hz
  change (↑(2*m:ℕ))*(a:ℤ)-b*12 ∣ ((b:ℤ)*2-a)*↑((edge m P a b).rootMultiplicity z) at he
  rw [dir_zero,dir_one] at hu
  have hd : 2*m*a-12*b ∣ (2*b-a)*(edge m P a b).rootMultiplicity z := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub hl.le,Nat.cast_mul (2*b-a),
      Nat.cast_sub (by omega)]
    convert he using 1 <;> push_cast <;> ring
  refine ⟨?_,z,hz,hd⟩
  obtain ⟨k,hk⟩ := r.step z
  have hlt : (edge m P a b).rootMultiplicity z < (2*m) :=
    lt_of_le_of_ne ((order_le_degree _ z).trans_eq r.degree) (hs z)
  refine ⟨k,r.ap,r.bp,r.cop,hl,by omega,by omega,by omega,?_,?_⟩
  · have hg := primitive_gaps (m := m) (P := P) r.cop
    have hb := r.bp
    by_cases ht : z = 0
    · subst z
      obtain ⟨t,_,hpos,hv⟩ := hg.order_at_zero r.ne (hlt.trans_eq r.degree.symm)
      have hv' := Nat.mul_le_mul_left b (Nat.le_of_dvd hpos (r.step t))
      rw [r.degree] at hv
      left; omega
    have hh := (hg.order_bound ht).trans_eq r.degree
    rw [hk,mul_left_comm] at hh
    right; omega
  rwa [hk] at hd

theorem Column.slopes [CharZero K] [IsAlgClosed K] (h : Column m γ P Q R H J)
    (hm : m = 21 ∨ m = 24) (r : Frame m P a b) (hl : 12*b < 2*m*a)
    (hs : ∀ z, (edge m P a b).rootMultiplicity z ≠ (2*m)) :
    Allowed m a b ∧ ∃ z, 0 < (edge m P a b).rootMultiplicity z ∧
      2*m*a-12*b ∣ (2*b-a)*(edge m P a b).rootMultiplicity z := by
  obtain ⟨hp,hz⟩ := h.possible r hl hs
  exact ⟨hp.allowed hm,hz⟩

end J2.Seventeen
