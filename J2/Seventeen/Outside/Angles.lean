module

public import J2.Seventeen.Column
public import J2.Poles.ClockTwo
public import J2.Poles.FourCases

/-! # Primitive outer weights and the five candidates for a proper split -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

abbrev edge (P : Plane K) (a b : ℕ) := faceCol (dir b a) (42*(a:ℤ)) P

theorem primitive_gaps (hc : Nat.Coprime a b) : Gaps b (edge P a b) := by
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

theorem reduce_level (hx : 0 < w 0) (hy : 0 < w 1) (hp : Level w P 42) :
    ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧
      w 0 = c*b ∧ w 1 = c*a ∧ Level (dir b a) P 42 ∧
      faceCol w (42*w 1) P = edge P a b := by
  obtain ⟨a,b,c,ha,hb,hc,hco,h₁,h₂⟩ := reduce_pair hy hx
  have hw (m : Exponent) : wt w m = c*wt (dir b a) m := by
    rw [wt_pair,wt_dir,h₁,h₂]; ring
  have he : 42*w 1 = c*(42*(a:ℤ)) := by rw [h₁]; ring
  refine ⟨a,b,c,ha,hb,hc,hco,h₂,h₁,?_,?_⟩
  · intro d hd
    have hh := hp d hd
    rw [hw,Nat.cast_ofNat,he] at hh
    exact le_of_mul_le_mul_left hh hc
  rw [faceCol,rescale_face hc.ne' hw he]
  rfl

/-- The only proper exterior slopes above zero radial degree. -/
def Allowed (a b : ℕ) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
  (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 5)

theorem allowed (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hl : 2*b < 7*a)
    (hu : a < 2*b) (hk : 0 < k) (hm : k < 7) (hs : b+k ≤ 7 ∨ b*k ≤ 7)
    (hd : 7*a-2*b ∣ (2*b-a)*k) : Allowed a b := by
  have hw : b ≤ 7 := by have := Nat.le_mul_of_pos_right b hk; omega
  have ht : ∀ a : Fin 14, ∀ b : Fin 8, ∀ k : Fin 7, 0 < a.val → 0 < b.val →
      a.val.Coprime b.val → 2*b.val < 7*a.val → a.val < 2*b.val → 0 < k.val →
      (b.val+k.val ≤ 7 ∨ b.val*k.val ≤ 7) →
      7*a.val-2*b.val ∣ (2*b.val-a.val)*k.val → Allowed a.val b.val := by
    unfold Allowed
    decide +kernel
  exact ht ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,hm⟩ ha hb hc hl hu hk hs hd

structure Frame (P : Plane K) (a b : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  cop : a.Coprime b
  level : Level (dir b a) P 42
  ne : edge P a b ≠ 0
  degree : (edge P a b).natDegree = 42
  step : ∀ z : K, 6 ∣ (edge P a b).rootMultiplicity z

namespace Column

variable (h : Column 21 γ P Q R H J)
include h

theorem vertex : idx 0 42 ∈ P.support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← border_coeff,h.first,show 42 = 2*21 by rfl,← h.degree,← natDegree_pow,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (h.monic.pow _).ne_zero

theorem tall : Tall P 12 2 (H^2) := by
  have hn := h.monic.pow 2
  refine ⟨by decide,by decide,layer_border h.first hn.ne_zero _,
    not_full_of_order hn.ne_zero (z := 0) ?_ ?_,?_⟩
  · rw [order_pow h.monic.ne_zero,h.root]; decide
  · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; decide
  rw [natDegree_pow,h.degree]; decide

variable [CharZero K] [IsAlgClosed K]

theorem frame (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hl : 2*b < 7*a) (hp : Level (dir b a) P 42) : Frame P a b := by
  obtain ⟨_,ho⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 18)
    h.jn (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation
  have hx : 0 < dir b a 0 := by simpa
  have hy : 0 < dir b a 1 := by simpa
  have ht : Top (dir b a) P (42*(a:ℤ)) := top_of_mem hp h.vertex (by simp [wt_idx])
  refine ⟨ha,hb,hc,hp,ht.faceCol_ne hx.ne',hp.faceCol_degree h.vertex hx hy,?_⟩
  intro z
  have hh := (ho hy hx.ne' (by rw [dir_zero]; omega : dir b a 0*12 < 42*(a:ℤ)) ht z).2
  unfold edge
  omega

theorem guide (ha : 0 < a) (hl : 2*b < 7*a) (hp : Level (dir b a) P 42) :
    Level (dir b a) Q 63 := by
  obtain ⟨hg,_⟩ := h.tall.outer (layer_border h.second (h.monic.pow 3).ne_zero 18)
    h.jn (by decide : ((28:ℕ):ℤ) = 12+18-2) h.equation
  have hq : Q ≠ 0 := fun he => (h.monic.pow 3).ne_zero (by rw [← h.second,he,map_zero])
  obtain ⟨t,ht⟩ := top_exists (dir b a) hq
  have hv := hg (by simpa : 0 < dir b a 1)
    (by rw [dir_zero]; omega : dir b a 0*12 < 42*(a:ℤ))
    (top_of_mem hp h.vertex (by simp [wt_idx])) ht
  apply ht.bound.mono
  rw [dir_zero] at hv
  rw [dir_one]; omega

end Column

theorem Column.slopes [CharZero K] [IsAlgClosed K] (h : Column 21 γ P Q R H J)
    (r : Frame P a b) (hl : 2*b < 7*a)
    (hs : ∀ z, (edge P a b).rootMultiplicity z ≠ 42) :
    Allowed a b ∧ ∃ z, 0 < (edge P a b).rootMultiplicity z ∧
      42*a-12*b ∣ (2*b-a)*(edge P a b).rootMultiplicity z := by
  have hx : 0 < dir b a 0 := by simpa using r.bp
  have hy : 0 < dir b a 1 := by simpa using r.ap
  have hp : ¬∃ z, PureRow (dir b a) P 42 z := by
    rintro ⟨z,c,hc,he⟩
    apply hs z
    change edge P a b = _ at he
    rw [he,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
      (pow_ne_zero _ (X_sub_C_ne_zero _))),rootMultiplicity_C,zero_add,
      rootMultiplicity_X_sub_C_pow]
  obtain ⟨hu,z,hz,he⟩ := outer_pole (E := 12) (F := 18) (n := 28) h.equation h.jn
    (c := 2) rfl h.vertex (by decide) (by decide) hx hy (by rw [dir_zero,dir_one]; omega)
    r.level hp
  change 0 < (edge P a b).rootMultiplicity z at hz
  change 42*(a:ℤ)-b*12 ∣ ((b:ℤ)*2-a)*↑((edge P a b).rootMultiplicity z) at he
  rw [dir_zero,dir_one] at hu
  have hd : 42*a-12*b ∣ (2*b-a)*(edge P a b).rootMultiplicity z := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub (by omega),Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul]
    convert he using 1 <;> push_cast <;> ring
  refine ⟨?_,z,hz,hd⟩
  obtain ⟨k,hk⟩ := r.step z
  have hlt : (edge P a b).rootMultiplicity z < 42 :=
    lt_of_le_of_ne ((order_le_degree _ z).trans_eq r.degree) (hs z)
  apply allowed (k := k) r.ap r.bp r.cop hl (by omega) (by omega) (by omega)
  · have hg := primitive_gaps (P := P) r.cop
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
  rw [hk,mul_left_comm,show 42*a-12*b = 6*(7*a-2*b) by omega] at hd
  exact (mul_dvd_mul_iff_left (by decide : (6:ℕ) ≠ 0)).mp hd

end J2.Seventeen
