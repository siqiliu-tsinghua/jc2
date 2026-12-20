module

public import J2.ThreeEightyNine.FivePower
public import J2.ThreeEightyNine.FiveReverse

/-! # The finite list of vanishing moments of powers of a quintic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K}

def Tests (T : ℕ → Plane K) (A : K) (H : K[X]) (z : K) : Prop :=
  ∀ r k j : ℕ, r ≤ 2 → k ≤ 3+r → j+2*k < 2+5*r → k ≤ j+r →
    difference T A H k (3+r) ((X-C z)^j) = 0

omit [CharZero K] [IsAlgClosed K] in
theorem pack_linear (z : K) (j : ℕ) : pack j ((X-C z)^j) = (y K-MvPolynomial.C z*x K)^j := by
  have he : pack 1 (X-C z) = y K-MvPolynomial.C z*x K := by
    have h : reindex (dir 1 1) 1 1 (y K) = y K := by simpa using reindex_ypow K (dir 1 1) 1
    unfold pack
    simp only [map_sub,vertical_X,vertical_C,Nat.cast_one,h,reindex_C]; simp
  simpa only [mul_one,he] using pack_pow (natDegree_X_sub_C z).le j

namespace Five

theorem vanish (g : Five P Q R T f J A) (hh : H.natDegree ≤ 5)
    (hb : Balanced T A H)
    (hz : Bound (inward 6 1) (subst (x K) (shiftY 1 z) (left5 P)) (-36)) :
    Tests T A H z := by
  intro r k j hr hk hu hv
  let l := 1900+j+5*k-5*r
  have hl : l+5*(3+r) = 1915+j+5*k := by unfold l; omega
  have hi : l+72 < 3000 := by omega
  have hf : ((X-C z)^j).natDegree ≤ j := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have ht := g.power hf hh (by omega) hk hl
  rw [pack_linear] at ht
  let G := (y K-MvPolynomial.C z*x K)^j * mark A H^k
  have hs : Sample (left5 P) (G * right5 Q) 66 3000 l
      (difference T A H k (3+r) ((X-C z)^j)) := ht
  by_contra hn
  obtain ⟨w,m,v,hm,he,hw,hv'⟩ := hs.pole (by decide) (by omega) hn
  by_cases h0 : w = 0
  · subst w
    rw [g.six] at he
    subst m
    simp only [center,map_zero,add_zero,subst_id] at hw
    have hw' := hw.shift (by decide) (by decide : 0 < 1) z
    rw [map_mul] at hw'
    have hd : x K^(6*j) ∣ zoom 6 1 (subst (x K) (shiftY 1 z) G) := by
      unfold G
      rw [map_mul,map_mul]
      apply dvd_mul_of_dvd_left
      rw [map_pow,map_pow,show subst (x K) (shiftY 1 z) (y K-MvPolynomial.C z*x K) = y K
        by simp [shiftY],show zoom 6 1 (y K) = x K^6*y K from subst_y _ _,mul_pow,← pow_mul]
      exact dvd_mul_right _ _
    have := hw'.terminal_weight hv' (by decide) (g.source.shear 1 z) (by decide) hi
      (by decide : 0 < 6) (by decide) hz hd
    omega
  obtain ⟨hw₀,hw₁⟩ := g.outer w h0 (he.symm ▸ hm)
  obtain rfl : m = 12 := he.symm.trans hw₁
  obtain ⟨c,d,hd⟩ := g.depth hw₀
  have hg : x K^(3*k) ∣ chart w c d G := by
    unfold G
    rw [map_mul,map_pow,map_pow,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (g.third_order hh hb hw₀ hd) _) _
  have := g.weight hd hw hv' hi hg
  omega

theorem tests (g : Five P Q R T f J A) (h : Mother f F L W r) :
    ∃ (M : K[X]) (z : K), M.Monic ∧ M.natDegree = 2 ∧ Tests T A (F*M) z := by
  obtain ⟨M,hm,hd,hb⟩ := g.choose h
  obtain ⟨z,hz⟩ := g.central
  exact ⟨M,z,hm,hd,g.vanish (natDegree_mul_le.trans (by rw [h.three,hd])) hb hz⟩

end Five

end J2.ThreeEightyNine.Eights
