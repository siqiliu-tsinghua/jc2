module

public import J2.TwoEighty.Weight
public import J2.OneForty.Positions
public import J2.Residue.WeightedKill

/-! # The order-22 moment shared by the 2:5 and 4:5 branches -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open MvPolynomial Cover Residue Sixfold

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}

structure Frame (r p k : ℕ) (P Q : Plane K) (f : Polynomial K) (J a c d : K) : Prop where
  data : Data r 5 14 5 2 P Q f J
  base : f.rootMultiplicity 0 = 2
  nonzero : a ≠ 0
  orbit : ∀ z : K, z^2 = a^2 → f.rootMultiplicity z = k
  rest : ∀ z : K, z ≠ 0 → z^2 ≠ a^2 → f.rootMultiplicity z ≤ 1
  regP : Regular (P^p) 4 c d
  regQ : Regular Q 5 c d
  power : p*r = 4
  size : 5 ≤ k

variable [CharZero K] [IsAlgClosed K]

open Polynomial in
theorem frame (h : Branch P Q H z 56 r 5 42 14 7 2 14 5 k)
    (hr : r = 2 ∨ r = 4) (hp : p*r = 4) (hk : 5 ≤ k) (hu : k ≤ 6) :
    ∃ (U V : Plane K) (F : Polynomial K) (J a c d : K), Frame r p k U V F J a c d := by
  obtain ⟨U,V,J,g,c,d,h₁,h₂⟩ := input_keep h (by decide) rfl (by omega) (by decide)
    (by rcases hr with rfl|rfl <;> norm_num <;> intros <;> omega)
    (R := fun F G => ∃ c d, Regular F r c d ∧ Regular G 5 c d)
    (fun b d => ⟨0,0,original h.leading_left.bound b,original h.leading_right.bound d⟩)
    (by
      rintro F G l w hl ⟨c,d,hF,hG⟩ hw
      exact ⟨_,_,hF.shift hl hw,hG.shift hl hw⟩)
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit h
  obtain ⟨L,κ,hL,hz⟩ := h.positions
  have ht := h.column_positions hL
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have hz' : (GD.unitLeading (col H)).rootMultiplicity 0 = 14-2*L.natDegree := by
    rw [ht.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      ((expand_ne_zero ht.pp).mpr ht.ne)),order_pow X_ne_zero,row_order_zero,natTrailingDegree_X,mul_one,
      rootMultiplicity_eq_zero (by simp [IsRoot,expand_eq_comp_X_pow,ht.nz]),add_zero]
  refine ⟨U,V,_,J,a,c,d,g,by omega,ha,ho,?_,?_,h₂,hp,hk⟩
  · intro b hb hne
    have := ht.other_order (ho a rfl) ha hb hne
    omega
  unfold Regular RegularAt at h₁ ⊢
  rw [map_pow]
  exact (h₁.pow p).mono (by rw [mul_neg,← Nat.cast_mul,← mul_assoc,hp])

theorem Frame.moment (h : Frame r p k P Q f J a c d) (t u b w l m : K) :
    Vanishes (center a (P^p)) (center a (extended a t u b w l m*Q)) (4*k) 200 22 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro he; have := h.power; simp [he] at this)
  have hs : Source P Q (r*14) (5*14) 5 := by
    refine ⟨J,?_⟩
    rw [show (5:ℤ) = ↑(5:ℕ) from rfl,← Nat.cast_add,← add_mul,← Nat.cast_sub (by omega : 5 ≤ (r+5)*14),
      Int.toNat_natCast,h.data.axis.equation]
  have hv := ((hs.multiple (extended a t u b w l m)).denominator hp)
  have hm := h.data.first_monic.pow p
  have hb := level_pow (diag h.data.first) p
  rw [← mul_assoc,h.power] at hm hb hv
  obtain ⟨R,hw,hR⟩ := Poles.Data.diagonal_test hm (by decide) hb (diag h.data.second)
    (extended_bound a t u b w l m) (N := 200) (i := 22) (by decide)
  have he : border (P^p) = f^4 := by rw [map_pow,h.data.axis.first,← pow_mul,mul_comm,h.power]
  have h₀ := (Polynomial.rootMultiplicity_pos h.data.monic.ne_zero).mp
    (show 0 < f.rootMultiplicity 0 by rw [h.base]; decide)
  refine Cover.orbit_zero hw he h.data.monic h.data.degree h₀ (by decide)
    ((even_action h.data.left).pow p) (extended_action h.data.right _ _ _ _ _ _ _)
    (by decide) (a := 1) (by decide) (by simp [Nat.ModEq]) (by have := h.size; omega)
    (by decide) h.nonzero (h.orbit _ rfl) h.orbit ?_ hR
  intro x hx hne v hv'
  by_cases hz : x = 0
  · subst x
    rw [h.base] at hv'
    simp only [center,map_zero,add_zero,subst_id] at hv'
    exact origin h.regP h.regQ _ _ _ _ _ _ _ hv'
  obtain ⟨B,T,hT,hB,ht⟩ := hv'
  have hl : f.rootMultiplicity x = 1 := (h.rest _ hz hne).antisymm hx
  rw [hl] at hT hB ht
  by_contra hn
  have := hT.rational_weight (by decide) hB (by decide) (ht ▸ hn) (hv.centered x) (by decide)
  omega

theorem Frame.test (h : Frame r p k P Q f J a c d) (t u b w : K) :
    Vanishes (center a (P^p)) (center a (weight a t u b w*Q)) (4*k) 200 22 := by
  simpa [extended] using h.moment t u b w 0 0

end J2.TwoEighty
