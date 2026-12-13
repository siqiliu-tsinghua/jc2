module

public import J2.Approx.Row

/-!
# Passing an approximate square through a ramified change of variables

Only two indices of the error survive in the estimates. The old initial
order bounds the new X-order from above, and this X-order in turn bounds
the entire new coefficient's Y-degree.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P T : Plane K} {m a b q k : ℕ} {f g : Polynomial K}

theorem Bound.next_row (hp : Bound (inward a b) (x K^q*T) (-((a:ℤ)*k)))
    (hb : 0 < b) (ht : border T ≠ 0) :
    ∃ u : ℕ, ∃ U : Plane K, reindex (inward a b) (-((a:ℤ)*k)) 1 (x K^q*T) = x K^u*U ∧
      border U ≠ 0 ∧ b*q+a*(border U).natDegree ≤ u+a*k ∧
      u+a*k ≤ b*q+a*(border T).natTrailingDegree := by
  have he := (entry_zoom a hb (x K^q*T) q (border T).natTrailingDegree).trans_ne
    ((entry_row T q _).trans_ne (Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht))
  rw [← Nat.cast_mul] at hp ⊢
  rw [zoom_eq hp] at he
  have hn : reindex (inward a b) (-↑(a*k:ℕ)) 1 (x K^q*T) ≠ 0 := by
    intro hh
    apply he
    rw [hh,mul_zero]; simp [entry]
  obtain ⟨u,U,hu,hn'⟩ := first_nonzero_row hn
  refine ⟨u,U,hu,hn',?_,?_⟩
  · have hv : (border U).coeff (border U).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hn'
    have hh := (entry_row U u _).trans_ne hv
    rw [← hu] at hh
    obtain ⟨d,hd,hj⟩ := reindex_hit (mem_support_iff.mpr hh)
    have hx := Nat.mul_le_mul_left b (x_order_le (dvd_mul_right _ _) hd)
    rw [idx_eq_iff,wt_inward,← Nat.cast_mul,← Nat.cast_mul] at hj
    rw [hj.2]
    omega
  · rw [hu,← mul_assoc,← pow_add] at he
    rw [add_comm u]
    exact le_of_not_gt fun hn => he (entry_x_pow_mul hn _ _)

variable [CharZero K] [IsAlgClosed K]

theorem ErrorRow.descend (h : ErrorRow P q f) (hm : 0 < m) (hp : Starts P (2*m))
    (hb : Bound (inward a b) P (-((a:ℤ)*↑(2*m:ℕ)))) (hb' : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (reindex (inward a b) (-((a:ℤ)*↑(2*m:ℕ))) 1 P) = g^2) :
    ∃ (u : ℕ) (L : Polynomial K),
      ErrorRow (reindex (inward a b) (-((a:ℤ)*↑(2*m:ℕ))) 1 P) u L ∧
      b*q+a*L.natDegree ≤ u+a*(2*m) ∧ u+a*(2*m) ≤ b*q+a*f.natTrailingDegree := by
  obtain ⟨S,T,he,hd⟩ := h.repr
  have hs := (starts_sq hp he h.pos).square_bound hp hm hb ⟨T,he⟩ ht.le h.pos
  have ha : (↑(2:ℕ):ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(2*m:ℕ)) := by push_cast; ring
  have hw := hs.pow 2
  rw [ha] at hw
  have hh := hb.sub hw
  rw [he] at hh
  obtain ⟨u,U,hu,hn,hl,hd'⟩ := Bound.next_row hh hb' (hd.trans_ne h.nz)
  rw [← he,map_sub,← ha,hs.reindex_pow,ha] at hu
  rw [hd] at hd'
  refine ⟨u,border U,⟨?_,hn,_,_,hu,rfl⟩,hl,hd'⟩
  by_contra! hu'
  have hb₀ := congrArg border hu
  rw [show u = 0 by omega,pow_zero,one_mul,map_sub,map_pow,hsq] at hb₀
  have hl' : (border U).natDegree < m := by
    rw [two_mul,mul_add] at hl
    by_contra! hn'
    have := Nat.mul_le_mul_left a hn'
    omega
  rw [← hb₀] at hl'
  rcases low_square hg hl' with he'|he' <;>
    apply hn <;> rw [← hb₀,he'] <;> ring

end J2
