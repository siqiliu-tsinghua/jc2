module

public import J2.Moment.Estimate
public import J2.Residue.Linear
public import J2.Residue.Dilate
public import J2.Residue.Select

/-! # The unique possible contributor to a low first moment -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B D R S : Plane K} {m k E F i N : ℕ} {c : ℤ}

open MvPolynomial in
theorem replace_factor {T : Plane K} (h : Piece P Q B R m N) (g : Piece P S D T m N)
    (he : border B = border D) : Piece P Q D R m N := by
  have hz : Piece P 0 D 0 m N := by
    obtain ⟨V,_,L,_,hc,hp,_⟩ := g.data
    exact ⟨g.monic,by simp [Low,Bound],V,0,L,0,hc,hp,by simp⟩
  simpa using hz.plus h he.symm

open MvPolynomial in
private theorem scaled (h : Piece P Q B R m N) (z : K) :
    Piece P (C z*Q) B (C z*R) m N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  refine ⟨h.monic,h.low.C_mul _,V,C z*H,Z,C z*T,hc,hp,?_⟩
  linear_combination C z*hq

theorem shrink_two (h : ((E:ℤ)+i-F)*m < 2*E) (hk : 0 < k)
    (hm : k ≤ m) : ((E:ℤ)+i-F)*k < 2*E := by
  rcases le_or_gt 0 ((E:ℤ)+i-F) with ht|ht
  · exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm) ht).trans_lt h
  exact (mul_neg_of_neg_of_pos ht (Int.natCast_pos.mpr hk)).trans_le (by omega)

variable [CharZero K] [IsAlgClosed K]

open Polynomial in
private theorem at_large {z : K} (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity z = k) (hk : 0 < k) (hm : k ≤ m) (hl : m < 2*k)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ∀ l : ℕ, 0 < l → 2*l < m → ((E:ℤ)+i-F)*l < E) (h₀ : entry R i (m-1) = 0) :
    Value (center z P) (center z Q) k N i 0 := by
  rw [← h₀]
  rcases hm.eq_or_lt with rfl|hu
  · have hp := pow_rootMultiplicity_dvd (border B) z
    rw [hz] at hp
    exact h.centered hk (eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C z).pow _)
      h.monic.border_monic hp (by rw [h.monic.border_degree]; simp)) i
  have h' : Piece P Q B R (1*m) N := by simpa
  obtain ⟨f,U,V,v,hf,hd,_,_,hw,_,hv,he⟩ := h'.at_root (f := border B) (pow_one _).symm
    h.monic.border_monic h.monic.border_degree hz (by decide) hk hu (by omega : i < N)
  simp only [one_mul] at hw hv he
  have hx : entry V i (m-k-1) = 0 := by
    by_contra hn
    obtain ⟨a,l,A,W,ha,hm',_,ht,hA,hW⟩ := hw.pole (by omega) (by omega : i < N) hn
    have hw' := Ratio.weight ht ha hA hi hW (hs.centered a) (less_count hc (by omega))
    exact (hh l ha (by omega)).not_ge hw'
  rwa [he,hx,add_zero]

/-- Subtract the location of the only possible large component. All
coefficients of the ordinary residue through order i still vanish there. -/
theorem second_point_of_small (h : Piece P Q B R m N) (g : Piece P (y K*Q) B S m N)
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ∀ l : ℕ, 0 < l → 2*l < m → ((E:ℤ)+i-F)*l < E)
    (hsplit : ∀ z : K, 2*(border P).rootMultiplicity z = m →
      ((E:ℤ)+i-F)*((border P).rootMultiplicity z:ℤ) < E)
    (h₀ : ∀ j ≤ i, entry R j (m-1) = 0) (h₁ : entry S i (m-1) ≠ 0) :
    ∃ (z : K) (k : ℕ) (T U V : Plane K), 0 < k ∧ k ≤ m ∧
      (border B).rootMultiplicity z = k ∧ (border P).rootMultiplicity z = k ∧
      Piece (center z P) (center z Q) T U k N ∧
      Piece (center z P) (y K*center z Q) T V k N ∧ border T = Polynomial.X^k ∧
      (∀ j ≤ i, entry U j (k-1) = 0) ∧ entry V i (k-1) ≠ 0 := by
  obtain ⟨z,k,T,W,hk,hkm,hz,hp,hw,hT,hW⟩ := g.local_pole hm (by omega : i < N) h₁
  have hl : m < 2*k := by
    by_contra! he
    have hv := Ratio.weight hw hk hT hi hW ((hs.multiply _).centered z) (less_count hc hkm)
    apply hv.not_gt
    rcases he.eq_or_lt with h|h
    · simpa only [hp] using hsplit z (by rwa [hp])
    exact hh k hk h
  have hu (j : ℕ) (hj : j ≤ i) : Value (center z P) (center z Q) k N j 0 := by
    refine at_large h hz hk hkm hl hs hc (by omega) ?_ (h₀ j hj)
    intro l hl hlt
    exact (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)).trans_lt (hh l hl hlt)
  obtain ⟨D,U,hU,hD,_⟩ := hu i le_rfl
  have hU' := replace_factor hU hw (hD.trans hT.symm)
  have hz' (j : ℕ) (hj : j ≤ i) : entry U j (k-1) = 0 :=
    Value.unique ⟨T,U,hU',hT,rfl⟩ (hu j hj) (by omega)
  have hw' := hw.plus (scaled hU' (-z)) rfl
  have he : center z (y K*Q) + MvPolynomial.C (-z)*center z Q = y K*center z Q := by
    rw [center,map_mul,subst_y,map_neg]; ring
  rw [he] at hw'
  refine ⟨z,k,T,U,_,hk,hkm,hz,hp,hU',hw',hT,hz',?_⟩
  rw [entry_add,entry_scale,hz' i le_rfl,mul_zero,add_zero]
  exact hW

/-- Subtract the location of the only possible large component. All
coefficients of the ordinary residue through order i still vanish there. -/
theorem second_point (h : Piece P Q B R m N) (g : Piece P (y K*Q) B S m N)
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*m < 2*E)
    (h₀ : ∀ j ≤ i, entry R j (m-1) = 0) (h₁ : entry S i (m-1) ≠ 0) :
    ∃ (z : K) (k : ℕ) (T U V : Plane K), 0 < k ∧ k ≤ m ∧
      (border B).rootMultiplicity z = k ∧ (border P).rootMultiplicity z = k ∧
      Piece (center z P) (center z Q) T U k N ∧
      Piece (center z P) (y K*center z Q) T V k N ∧ border T = Polynomial.X^k ∧
      (∀ j ≤ i, entry U j (k-1) = 0) ∧ entry V i (k-1) ≠ 0 := by
  have hw (l : ℕ) (hl : 0 < l) (he : 2*l ≤ m) : ((E:ℤ)+i-F)*l < E := by
    have ht := shrink_two hh (k := 2*l) (by omega) he
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm] at ht
    omega
  exact second_point_of_small h g hm hs hc hi (fun l hl he => hw l hl he.le)
    (fun _ he => hw _ (by omega) he.le) h₀ h₁

end J2.Moment
