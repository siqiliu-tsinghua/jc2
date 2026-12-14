module

public import J2.Residue.Lead
public import J2.Local.Corrections
public import J2.Univariate.Orders
public import J2.Coefficients.Horizontal

/-! # When a truncated quotient agrees with the square root -/

@[expose] public section
noncomputable section
namespace J2.GD
open MvPolynomial

variable {K : Type*} [Field K] {P Q Z : Plane K} {f : Polynomial K} {z : K}
    {D N i : ℕ} {E F : ℤ}

theorem bracket_dvd (h : x K^N ∣ Q) (P : Plane K) (E F : ℤ) :
    x K^N ∣ localJac E F P Q := by
  obtain ⟨U,rfl⟩ := h
  have he := localJac_pad (show F-N ≤ F by omega) E P U
  rw [sub_sub_cancel,Int.toNat_natCast] at he
  rw [he]
  exact dvd_mul_right _ _

theorem bracket_order (h : x K^N ∣ localJac E F P (x K^i*Q)) (hi : i < N) :
    RowRel E (F-i) (border P) (border Q) := by
  have he := localJac_pad (show F-i ≤ F by omega) E P Q
  rw [sub_sub_cancel,Int.toNat_natCast] at he
  rw [he] at h
  have hz := coeffX_vanish h (show i+0 < N by omega)
  rw [coeffX_pad _ i 0,coeffX_zero,border_localJac,sub_eq_zero] at hz
  rw [RowRel,hz,mul_comm (Polynomial.derivative _)]

theorem bracket_step [CharZero K] (h : x K^N ∣ localJac D F P Q)
    (hd : 0 < D) (hf : border P = f) (hn : f ≠ 0) (hm : 0 < f.natDegree)
    (hh : x K^i ∣ Q) (hi : i < N)
    (hgap : ∀ k : ℕ, (D:ℤ)*k ≠ (F-i)*f.rootMultiplicity z) :
    x K^(i+1) ∣ Q := by
  obtain ⟨T,rfl⟩ := hh
  have he := bracket_order h hi
  rw [hf] at he
  rw [pow_succ]
  apply mul_dvd_mul_left
  apply x_dvd
  by_contra ht
  exact hgap _ (he.orders (by omega) hn ht hm z)

/-- Away from the first possible resonance the polynomial quotient
Q/P gives the square root of P to the same precision. -/
theorem quotient_square [CharZero K] (hd : 0 < D) (hn : 0 < N)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hp : border P = f^2) (hq : border Q = f^3)
    (hj : x K^N ∣ localJac ((D:ℤ)+D) ((D:ℤ)+D+D) P Q)
    (hc : x K^N ∣ Q-P*Z)
    (hgap : ∀ i : ℕ, 0 < i → i < N → ∀ k : ℕ, (D:ℤ)*k ≠ (D+D-i)*f.rootMultiplicity z) :
    border Z = f ∧ x K^N ∣ P-Z^2 := by
  have hb := coeffX_vanish hc hn
  rw [coeffX_zero,map_sub,map_mul,hp,hq,pow_succ f 2,sub_eq_zero] at hb
  have hz := mul_left_cancel₀ (pow_ne_zero 2 hf) hb.symm
  have h₁ := hj.sub (bracket_dvd hc P ((D:ℤ)+D) ((D:ℤ)+D+D))
  rw [localJac_sub,sub_sub_cancel,localJac_mul,
    show localJac (D+D) (D+D) P P = 0 by unfold localJac; ring,zero_mul,zero_add] at h₁
  have h₂ : x K^N ∣ localJac D ((D:ℤ)+D) Z (P-Z^2) := by
    convert (x_pow_cancel (by rw [hp]; exact pow_ne_zero 2 hf) h₁).neg_right using 1
    rw [localJac_sub,pow_two,localJac_mul]
    unfold localJac
    ring
  refine ⟨hz,?_⟩
  suffices ∀ j : ℕ, 0 < j → j ≤ N → x K^j ∣ P-Z^2 from this N hn le_rfl
  intro j hj hl
  induction j,hj using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact x_dvd (by rw [map_sub,map_pow,hz,hp,sub_self])
  | succ j hj ih =>
    exact bracket_step h₂ hd hz hf hm (ih (by omega)) hl (hgap j hj hl)

end J2.GD
