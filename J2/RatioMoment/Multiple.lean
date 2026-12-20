module

public import J2.RatioMoment.Control

/-! # Simultaneous rational moment tests at several heavy horizontal places -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder PairColumns

variable {K : Type*} [Field K] {P Q T U V : Plane K} {t : K}
    {r s A B M u v D E L e N n p j i m : ℕ}

/-- The local estimates needed up to a prescribed index, independent
of all tests at the other horizontal places. -/
structure LocalTests (U V : Plane K) (m N E L i : ℕ) : Prop where
  monic : (border U).Monic
  degree : (border U).natDegree = m
  sparse : ∀ j ≤ i, (∀ d < j, Quiet U V N d) → Sparse U V m N E L j

theorem read_translated (h : Series (translateX t P) (translateX t Q) U V m u v e)
    (hr : NullResidue P (y K^j*Q) m) (hv : 0 < v)
    (hd : slice P m ≠ 0) (hi : i < N) : AtIndex U (y K^j*V) m N i 0 := by
  obtain ⟨A,R,hA,hr,he⟩ := hr
  obtain ⟨_,W,hp,hg⟩ := translated h hr (by omega : 0 < N)
  rw [he,zero_comp,map_zero] at hg
  have hc := zero hg ((expand_ne_zero hv).mpr (mt comp_X_add_C_eq_zero_iff.mp
    (mul_ne_zero hA hd)))
  exact ⟨_,W,hp,by rw [← slice_coeff]; exact X_pow_dvd_iff.mp hc i hi⟩

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 650000 in
/-- Vanishing of the earlier rows holds simultaneously at every heavy
place. This lets each of them pay only its own share of the pole bound. -/
theorem all_places (h : Horizontal P Q T r s A B) (ha : B ≤ A)
    (hM : (row T).rootMultiplicity 0 = M) (hp : 0 < p) (hn : 0 < n) (hv : 0 < v)
    (hb : D+v*M = u*B) (he : L+u = n*(r*D)+e)
    (ht : Series (P^n) (Q^p) U V (n*(r*B)) u v e)
    (hu : LocalTests U V (n*(r*B)) N (n*(r*D)) L i) (hi : i < N)
    (hs : ∀ t : K, t ≠ 0 → B < (row T).rootMultiplicity t →
      (row T).rootMultiplicity t = M ∧ ∃ U' V' : Plane K,
        Series (translateX t (P^n)) (translateX t (Q^p)) U' V' (n*(r*B)) u v e ∧
        LocalTests U' V' (n*(r*B)) N (n*(r*D)) L i) : Quiet U V N i := by
  have hm := Nat.mul_pos hn (Nat.mul_pos h.data.left_pos h.pos)
  have h₀ := ((h.minimal.horizontal h.left).bound.slice_pow n).trans_ne (pow_ne_zero n h.top_orders.1)
  let site (x : K) (Y Z : Plane K) := Series (translateX x (P^n)) (translateX x (Q^p))
    Y Z (n*(r*B)) u v e ∧ LocalTests Y Z (n*(r*B)) N (n*(r*D)) L i
  have base : site 0 U V := ⟨ht.at_zero, hu⟩
  suffices ∀ j ≤ i, ∀ x Y Z, site x Y Z → Quiet Y Z N j from this i le_rfl 0 _ _ base
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x Y Z hZ
    obtain ⟨μ,d,hμ,hd,hw⟩ := hZ.2.sparse j hj (fun l hl => ih l hl (by omega) x _ _ hZ)
    apply isolate hm (by omega : j < N) hZ.2.monic hZ.2.degree hμ hw
    intro a ha'
    apply read_translated hZ.1 _ hv h₀ (by omega)
    induction a using Nat.strong_induction_on with
    | h a iha =>
      have lower (x : K) (U' V' : Plane K) (hs' : site x U' V')
          {F W : Plane K} (hw' : Piece U' (y K^a*V') F W (n*(r*B)) N) :
          X^j ∣ slice W (n*(r*B)-1) := by
        refine X_pow_dvd_iff.mpr fun l hl => ?_
        exact (ih l hl (by omega) x U' V' hs').entry hm (by omega) hs'.2.monic hs'.2.degree hw'
      refine distributed h h.minimal.keller h.data.left h.data.left_pos
        (h.minimal.horizontal h.left).bound h.top_orders ha ?_ hM hp hn
        (Below.of_monomials fun b hb => iha b hb (by omega)) ht hv (by omega : j < N)
        ?_ (lower 0 U V base)
      · intro y hy hh
        obtain ⟨he,U',V',hs',hl⟩ := hs y hy hh
        exact ⟨he,U',V',hs',lower y U' V' ⟨hs',hl⟩⟩
      have hh := (Nat.add_le_add_left (Nat.mul_le_mul_right (n*(r*D)) ha') _).trans_lt
        (hd.resolve_left (by omega))
      apply Nat.lt_of_mul_lt_mul_left (a := n*r)
      zify at hh hb he ⊢
      linear_combination hh - n*r*B*he - n*r*(a+1)*hb

end J2.RatioMoment
