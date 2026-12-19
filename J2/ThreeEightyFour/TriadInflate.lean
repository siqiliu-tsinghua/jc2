module

public import J2.ThreeEightyFour.TriadReverse
public import J2.ThreeEightyFour.TriadReflection
public import J2.Cover.Original
public import J2.Cover.Orbit
public import J2.Local.DeflateX

/-! # Matching the ordinary reverse substitution to the cubic cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

def liftV (G : K[X]) := inflateX 3 (moveY G)

def outer (E : ℕ) (P : Plane K) := reindex (mixed 8 3) E 1 P

omit [CharZero K] [IsAlgClosed K] in
theorem outer_top {L : ℤ} (h : Bound (mixed 8 3) P n) (hr : Bound (dir 1 (-2)) P L)
    (hm : idx i j ∈ P.support) (he : (i:ℤ)-2*j = L) :
    Top (dir 1 2) (outer n P) (n+3*L) := by
  have hu := h _ hm
  have hd : 0 < (3:ℕ) := by decide
  have hx : idx ((n:ℤ)-wt (mixed 8 3) (idx i j)).toNat (idx i j 1) ∈ (outer n P).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← entry,outer]
    apply ne_of_eq_of_ne (Cover.mixed_entry (u := 8) h hd hm)
    exact MvPolynomial.mem_support_iff.mp hm
  apply top_of_mem _ hx
  · rw [wt_dir,idx_left,idx_right]
    rw [wt_mixed,idx_left,idx_right] at hu
    rw [wt_mixed,idx_left,idx_right]
    omega
  intro d hd
  obtain ⟨m,hm',rfl⟩ := reindex_hit hd
  have h₁ := hr m hm'
  have h₂ := h m hm'
  rw [wt_dir] at h₁
  rw [wt_mixed] at h₂
  rw [wt_dir,idx_left,idx_right,wt_mixed]
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem inflate_mirror {L : ℤ} (h : Bound (mixed 8 3) P n) (G : K[X]) :
    turn (liftV G) (n+3*L) (outer n P) = inflateX 3 (mirror G L P) := by
  have he : reindex (dir 1 2) (n+3*L) 1 (outer n P) =
      inflateX 3 (reindex (dir 1 (-2)) L 1 P) := by
    unfold outer
    rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hh := h m hm
    rw [wt_mixed] at hh
    rw [reindex_monomial,reindex_monomial,reindex_monomial,inflateX_monomial,wt_dir,
      wt_dir,idx_left,idx_right,wt_mixed,idx_left,idx_right]
    have he : ((n:ℤ) + 3 * L - (↑((n:ℤ)-(8*↑(m 1) - 3*↑(m 0))).toNat*1 + m 1*2)).toNat =
        3*(L-(↑(m 0)*1 + m 1*(-2))).toNat := by omega
    rw [he]
  rw [turn,he]
  simp [mirror,liftV,inflateX,subst_subst]

omit [CharZero K] [IsAlgClosed K] in
theorem inflate_hit {d : Exponent} (h : d ∈ (inflateX 3 P).support) :
    ∃ m ∈ P.support, d = idx (3*m 0) (m 1) := by
  by_contra! hbad
  apply MvPolynomial.mem_support_iff.mp h
  rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun m hm => by
    rw [inflateX_monomial,MvPolynomial.coeff_monomial,ite_eq_right (Ne.symm (hbad m hm))]

omit [CharZero K] [IsAlgClosed K] in
theorem inflate_grid (P : Plane K) : Grid (inflateX 3 P) 0 3 0 := by
  intro d hd
  obtain ⟨m,_,rfl⟩ := inflate_hit hd
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem inflate_gap (hh : X^3 ∣ slice P 47) :
    ∀ t ∈ (inflateX 3 P).support, t 1 = 47 → 9 ≤ t 0 := by
  intro t ht ht'
  obtain ⟨d,hd,rfl⟩ := inflate_hit ht
  rw [idx_right] at ht'
  rw [idx_left]
  by_contra! hl
  have hv := X_pow_dvd_iff.mp hh (d 0) (by omega)
  rw [slice_coeff,entry,← ht',idx_eta] at hv
  exact MvPolynomial.mem_support_iff.mp hd hv

omit [CharZero K] [IsAlgClosed K] in
theorem inflate_border (P : Plane K) : border (inflateX 3 P) = border P := by
  ext i
  rw [border_coeff,border_coeff,← entry,← entry]
  simpa using entry_inflateX (by decide : 0 < 3) P 0 i

omit [CharZero K] [IsAlgClosed K] in
theorem liftV_border (G : K[X]) : border (liftV G) = X+C (-G.eval 0) := by
  rw [liftV,inflate_border,moveY,map_sub,border_y,border_along]
  simp [sub_eq_add_neg]

omit [CharZero K] [IsAlgClosed K] in
theorem liftV_derivative (G : K[X]) : MvPolynomial.pderiv 1 (liftV G) = 1 := by
  have he : liftV G = moveY (expand K 3 G) := by
    unfold liftV inflateX moveY
    rw [map_sub,subst_y]
    congr 1
    induction G using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | monomial i z => simp [← C_mul_X_pow_eq_monomial]
  rw [he,moveY,map_sub,along_dy,sub_zero]
  exact MvPolynomial.pderiv_X_self _

end J2.ThreeEightyFour.Triad
