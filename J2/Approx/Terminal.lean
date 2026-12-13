module

public import J2.Approx.Lift
public import J2.Poles.EndForm

/-! # Terminal coefficients forced to vanish by an approximation -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q U V S : Plane K} {m a b q k r s c l n i : ℕ}
  {z : K}

theorem Shifts.power {P' : Plane K}
    (path : Shifts r s c l (center z P') Q U V) (hd : x K^q ∣ P'-S^n) :
    ∃ T : Plane K, x K^q ∣ U-T^n := by
  have step (P U W : Plane K) (hd : x K^q ∣ P-U^n) :
      x K^q ∣ (subst (x K) W) P-((subst (x K) W) U)^n := by
    rw [← map_pow,← map_sub]
    simpa only [map_pow,subst_x] using map_dvd (subst (x K) W) hd
  suffices ∀ {A B : Plane K}, Shifts r s c l A Q U V →
      x K^q ∣ A-B^n → ∃ T : Plane K, x K^q ∣ U-T^n by
    exact this path (step _ _ _ hd)
  clear path
  intro A B h
  induction h generalizing B with
  | refl => exact fun hd => ⟨_,hd⟩
  | push _ _ _ _ _ ih =>
    intro hd
    obtain ⟨T,hT⟩ := ih hd
    exact ⟨_,step _ _ _ hT⟩

theorem Bound.initial_equal (hp : Bound (inward a b) P (-((a:ℤ)*k)))
    (hs : Bound (inward a b) S (-((a:ℤ)*k))) (hd : x K^q ∣ P-S)
    (hi : a*k < b*q+a*i) :
    (initialCol P a b k).coeff i = (initialCol S a b k).coeff i := by
  rw [← sub_eq_zero,← Polynomial.coeff_sub,initialCol,initialCol,
    ← map_sub,← map_sub,(hp.sub hs).border_reindex]
  by_contra hn
  obtain ⟨d,h,he⟩ := profile_hit (i := 1) hn
  have hh := inward_term h
  rw [he] at hh
  have h₁ := Nat.mul_le_mul_left b (x_order_le hd (mem_face_iff.mp h).1)
  omega

open Polynomial in
theorem Shifts.vanish [CharZero K] [IsAlgClosed K] {P' : Plane K}
    (path : Shifts r s c l (center z P') Q U V) (hd : x K^q ∣ P'-S^n)
    (hp : Starts U (n*m)) (hb : Bound (inward a b) U (-((a:ℤ)*↑(n*m:ℕ))))
    (hc : a.Coprime b) (ha : 0 < a) (hn : 1 < n) (hm : 0 < m)
    (hl : m < b) (ht : a*m ≤ b*q) (hi : a*(n*m) < b*q+a*i) (hne : i ≠ n*m) :
    (initialCol U a b (n*m)).coeff i = 0 := by
  obtain ⟨T,A,hA⟩ := path.power hd
  have hq : 0 < q := Nat.pos_of_mul_pos_left ((Nat.mul_pos ha hm).trans_le ht)
  have hs := starts_pow hp hA hq (by omega)
  have hT := hs.power_bound hp hm hn hb ⟨A,hA⟩ ht hq
  have h₁ : (n:ℤ)*-((a:ℤ)*m) = -((a:ℤ)*↑(n*m:ℕ)) := by push_cast; ring
  have h₂ := hT.pow n
  rw [h₁] at h₂
  rw [hb.initial_equal h₂ ⟨A,hA⟩ hi,initialCol,← h₁,hT.reindex_pow,map_pow]
  have h₃ : 0 < b := by omega
  have he : initialCol T a b m =
      Polynomial.C ((initialCol T a b m).coeff m)*Polynomial.X^m := by
    apply polynomial_single
    intro j hj
    rcases lt_or_gt_of_ne hj with h|h
    · exact hT.initial_gap hc h.le (fun hdv => by
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdv
        omega)
    · exact coeff_eq_zero_of_natDegree_lt ((hs.column_degree ha h₃ hT).trans_lt h)
  change ((initialCol T a b m)^n).coeff i = 0
  rw [he,mul_pow,← pow_mul,← map_pow,mul_comm m,coeff_C_mul_X_pow,ite_eq_right hne]

end J2
