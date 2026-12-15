module

public import J2.FivePair.Kill

/-! # Cubic and quartic moment tests at the paired split -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

/-- Sufficient local conditions on a multiplier in the inverted chart. -/
inductive Aligned (P G : Plane K) (z : K) (i E : ℕ) : ℕ → Prop where
  | small {W : Plane K} (hp : Bound (inward 1 1) (center z P) (-(E:ℤ)))
      (hw : zoom 1 1 (center z G) = x K^1*W)
      (ha : ∀ t : K, (initialCol (center z P) 1 1 E).natDegree = E → 0 < E →
        (initialCol (center z P) 1 1 E).rootMultiplicity t = E → (border W).eval t = 0) :
      Aligned P G z i E E
  | large {W : Plane K} {a : K} (hp : Half (center z P) E a)
      (hw : zoom 1 2 (center z G) = x K^(i+2)*W) (ha : ∀ t : K, t^2 = a → (border W).eval t = 0) :
      Aligned P G z i E (2*E)

variable [CharZero K] [IsAlgClosed K] {q : ℕ} {u₀ : ℤ}

theorem test (h : Table P Q R m n 1) (hs : Source P Q E F u₀) (hh : 1 ≤ u₀)
    (hc : u₀ ≤ E+(F:ℤ)) (he : 0 < E) (hm : m = 3*E) (hn : n = 3*F)
    (hq : E+q = F) (hi : i ≤ 1) (hl : Level (dir 1 1) G (i+3))
    (hb : border G = X^(i+3)-C c*X^(i+2)) (hw : invert 1 (i+3) G = W)
    (ha : ∀ z k, 0 < k → (faceCol (dir 1 1) m P).rootMultiplicity z = k →
      Aligned (invert 1 m P) W z i E k) (N : ℕ) :
    Test P Q m N (q+2) (i+3) := by
  subst m n
  obtain ⟨S,g⟩ := table h.monic (by omega) (by decide : 0 < 1) h.first
    (n := i+3+3*F) (by rw [Nat.cast_add,add_mul]; exact hl.mul h.second)
  refine ⟨G,c,hb,by omega,_,_,g.forward N,?_⟩
  have hv := g.reverse (4*E+2*F+20)
  have hf : invert 1 (i+3+3*F) (G*Q) = W * invert 1 (3*F) Q := by
    rw [← hw]
    unfold invert
    unfold Level at hl
    rw [dir_one] at hl
    rw [Nat.cast_add,add_mul]
    exact hl.reindex_mul h.second 1
  rw [hf] at hv
  have hu := h.source hs (by omega) (E' := 2*E) (F' := 2*F) (by omega) (by omega)
  rw [← g.reverse_entry (u := 2*q+i+2) (by omega)]
  by_contra hne
  obtain ⟨z,k,U,V,hk,_,ho,ht,hB,hT⟩ := hv.pole (by omega) (by omega) hne
  have hd : border (invert 1 (3*E) P) = faceCol (dir 1 1) ↑(3*E:ℕ) P := by
    simpa only [invert,Nat.cast_one,mul_one] using! h.first.border_reindex (1 : Fin 2)
  rw [hd] at ho
  rw [map_mul] at ht
  cases ha z k hk ho with
  | small hp hw' ha' =>
    exact hT (small ht (hu.centered _) (by omega) he hq hi le_rfl hB hp hw' ha')
  | large hp hw' ha' =>
    exact hT (large ht (hu.centered _) (by omega) he hq hi le_rfl hB hp hw' ha')

theorem pair_test (h : Table P Q R m n 1) (hs : Source P Q E F u₀) (hh : 1 ≤ u₀)
    (hc : u₀ ≤ E+(F:ℤ)) (he : 0 < E) (hm : m = 3*E) (hn : n = 3*F)
    (hq : E+q = F) (hi : i ≤ 1) (hb : b ≠ 0)
    (h₀ : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E)
    (h₁ : (faceCol (dir 1 1) m P).rootMultiplicity b = E)
    (hp : Half (invert 1 m P) E a)
    (hp' : Bound (inward 1 1) (center b (invert 1 m P)) (-(E:ℤ))) (N : ℕ) :
    Test P Q m N (q+2) (i+3) := by
  obtain ⟨c,ha⟩ := align_root (initialCol (center b (invert 1 m P)) 1 1 E) E
  apply test h hs hh hc he hm hn hq hi (paired_level i a b c) (c := c) _
    (paired_invert i a b c) _ N
  · simp [paired,pow_add]
    ring
  intro z k hk ho
  by_cases hx : z = 0
  · subst z
    rw [h₀] at ho
    subst k
    refine .large (by simpa [center] using hp) (at_half i a b c) (a := a) ?_
    intro z hz
    simp [hz]
  have hz' : z = b := by
    by_contra h'
    have hv : idx 0 m ∈ P.support := MvPolynomial.mem_support_iff.mpr
      (by rw [← border_coeff,h.monic.border_top]; exact one_ne_zero)
    have hd : (faceCol (dir 1 1) m P).natDegree = m := by
      simpa using (show Level (dir 1 1) P m from h.first).faceCol_degree hv
        (by decide) (by decide)
    have := three_orders (show faceCol (dir 1 1) m P ≠ 0 by
      intro hz; rw [hz,natDegree_zero] at hd; omega) hx h' hb.symm
    omega
  subst z
  rw [h₁] at ho
  subst k
  refine .small hp' (at_small i a b c) ?_
  intro z hd hk hz
  rw [ha z hd hk hz]
  simp

end J2.FivePair
