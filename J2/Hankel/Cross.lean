module

public import J2.Hankel.Split

/-! # The order of a product of residues at distinct groups of roots -/

@[expose] public section
noncomputable section
namespace J2.Hankel
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T U V Z : Plane K}
    {i j k m n N E F a b l : ℕ} {c : ℤ} {z : K}
    {f g h p q r u v w : K[X]}

theorem shrink (h : (2*(E:ℤ)+i-2*F)*m < 4*E) (hk : 0 < k)
    (hm : k ≤ m) : (2*(E:ℤ)+i-2*F)*k < 4*E := by
  rcases le_or_gt 0 (2*(E:ℤ)+i-2*F) with ht|ht
  · exact (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm) ht).trans_lt h
  exact (mul_neg_of_neg_of_pos ht (Int.natCast_pos.mpr hk)).trans_le (by omega)

theorem two_weights (hk : 0 < k) (hl : 0 < l)
    (hu : (E:ℤ) ≤ ((E:ℤ)+i-F)*k) (hv : (E:ℤ) ≤ ((E:ℤ)+j-F)*l) :
    4*(E:ℤ) ≤ (2*(E:ℤ)+↑(i+j:ℕ)-2*F)*↑(k+l:ℕ) := by
  push_cast
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (k:ℤ)*l by positivity)
  have hd := mul_nonneg (sq_nonneg ((k:ℤ)-l)) (Int.natCast_nonneg E)
  linear_combination ((k:ℤ)+l)*l*hu + ((k:ℤ)+l)*k*hv + hd

variable [CharZero K] [IsAlgClosed K]

theorem Read.weight (t : Read P Q B m N f) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N) (hn : f.coeff i ≠ 0) :
    (E:ℤ) ≤ ((E:ℤ)+i-F)*m := by
  obtain ⟨R,t,rfl⟩ := t
  rw [slice_coeff] at hn
  obtain ⟨z,l,U,W,hl,hlm,_,s,e,r⟩ := t.pole hm (by omega : i < N) hn
  by_contra! he
  exact (shrink_weight he hl hlm).not_ge
    (Ratio.weight s hl e hi r (hs.centered z) (less_count hc hlm))

theorem Read.cross (t : Read P Q B k N f) (d : Read P U D l N g) (hk : 0 < k)
    (hl : 0 < l) (hs : Ratio P Q E F c) (ht : Ratio P U E F c)
    (hc : c*↑(k+l:ℕ) ≤ E) (hi : i+2*E < N)
    (hh : (2*(E:ℤ)+i-2*F)*↑(k+l:ℕ) < 4*E) :
    (f*g).coeff i = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨j,n⟩ hj
  have he : j+n = i := Finset.mem_antidiagonal.mp hj
  by_cases h₀ : f.coeff j = 0
  · rw [h₀,zero_mul]
  by_cases h₁ : g.coeff n = 0
  · rw [h₁,mul_zero]
  have ha := t.weight hk hs (less_count hc (by omega)) (by omega) h₀
  have hb := d.weight hl ht (less_count hc (by omega)) (by omega) h₁
  rw [← he] at hh
  exact (hh.not_ge (two_weights hk hl ha hb)).elim

theorem Triple.endpoint (t : Triple P Q B m N f g h) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) (hn : (det f g h).coeff i ≠ 0) : 0 < E := by
  by_contra! he
  have e : E = 0 := by omega
  have hh' : (2*(E:ℤ)+i-2*F)*↑(m+m:ℕ) < 4*E := by rw [Nat.cast_add,mul_add]; omega
  have hc' : c*↑(m+m:ℕ) ≤ E := by rw [Nat.cast_add,mul_add]; omega
  exact hn (by rw [det,coeff_sub,t.zero.cross t.two hm hm hs
    ((hs.multiply _).multiply _) hc' hi hh',t.one.cross t.one hm hm
      (hs.multiply _) (hs.multiply _) hc' hi hh',sub_self])

/-- A coefficient below the two-point bound can come only from two
copies in one root group. -/
theorem Triple.detect (t : Triple P Q B m N f g h) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) (hn : (det f g h).coeff i ≠ 0) :
    ∃ z : K, ∃ k D p q r, 0 < k ∧ k ≤ m ∧ (border P).rootMultiplicity z = k ∧
      border D = X^k ∧ Triple (center z P) (center z Q) D k N p q r ∧
      (det p q r).coeff i ≠ 0 := by
  induction m using Nat.strong_induction_on generalizing B f g h with
  | h m ih =>
    obtain ⟨R,d,_⟩ := t.zero
    rcases factor_or_pure hm d.monic with ⟨z,e⟩|⟨k,l,u,v,rfl,hk,hl,hu,hu',hv,hv',he,hcop⟩
    · obtain ⟨g',h',t',he⟩ := t.centered hm z
      refine ⟨z,_,_,_,_,_,hm,le_rfl,d.order hm e (by omega),?_,t',he.symm ▸ hn⟩
      rw [border_center,e,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    obtain ⟨D,U,f₁,f₂,g₁,g₂,h₁,h₂,a,b,ha⟩ :=
      t.split hk hl hu hu' hv hv' he hcop (by omega : i < N)
    rw [a.zero.cross b.two hk hl hs ((hs.multiply _).multiply _) hc hi hh,
      a.two.cross b.zero hk hl ((hs.multiply _).multiply _) hs hc hi hh,
      a.one.cross b.one hk hl (hs.multiply _) (hs.multiply _) hc hi hh,
      add_zero,add_zero,sub_zero,sub_zero] at ha
    by_cases hd : (det f₁ g₁ h₁).coeff i = 0
    · rw [hd,zero_add] at ha
      obtain ⟨z,j,R',p,q,r,hj,hjl,hr⟩ := ih l (by omega) b hl (less_count hc (by omega))
        (shrink hh hl (by omega)) (ha ▸ hn)
      exact ⟨z,j,R',p,q,r,hj,by omega,hr⟩
    obtain ⟨z,j,R',p,q,r,hj,hjk,hr⟩ := ih k (by omega) a hk (less_count hc (by omega))
      (shrink hh hk (by omega)) hd
    exact ⟨z,j,R',p,q,r,hj,by omega,hr⟩

end J2.Hankel
