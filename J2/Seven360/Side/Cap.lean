module

public import J2.Seven360.Side.Budget
public import J2.RationalMinors.Crossing

/-! # The sharp upper bound with a unique horizontal component -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open RationalMinors Minors

variable {r₀ s₀ g p q A₀ D₀ u v c j₀ h : ℕ} {α β : K}

theorem above (p₀ : PositiveSide P Q H r₀ s₀ (A₀+b) A₀ b p q u v j₀ D₀ c)
    (g₀ : Centered P Q r₀ s₀ A₀ b A₀) (hk : k*b = A₀) (hk' : 0 < k)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (t : Face r₀ s₀ D₀ c b
      (MvPolynomial.C α*reindex (mixed u v) (↑(r₀*D₀:ℕ)) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) (↑(s₀*D₀:ℕ)) 1 Q) f J)
    (hpos : 0 < h) (hh : h ≤ d+1) (hl : h*(s₀*D₀)+h*h*u < h*(r₀*D₀)+h*h*(k*v)+l)
    (high : ∀ {B L}, Minors.Table
      (MvPolynomial.C α*reindex (mixed u v) (↑(r₀*D₀:ℕ)) 1 P)
      (MvPolynomial.C β*reindex (mixed u v) (↑(s₀*D₀:ℕ)) 1 Q)
      B (r₀*b) n d L → X^l ∣ (principal L h).det ∧ (principal L h).det.coeff l ≠ 0) :
    False := by
  obtain ⟨T,ht⟩ := g₀.toNormal.horizontal_data
  obtain ⟨hn,hd,ho⟩ := ht.top_orders
  have hy := (ht.minimal.horizontal ht.left).bound.C_mul α
  have hm := Nat.mul_pos p₀.degrees.left_pos ht.pos
  have hw : J2.mixed u v = dir (-↑v) u := by funext i; fin_cases i <;> simp
  have hp := p₀.first.bound.C_mul α
  have hq := p₀.second.bound.C_mul β
  simp only [hw,← reindex_C_mul] at high t hp hq
  have hu : (slice (reindex (dir (-↑v) u) (↑(r₀*D₀:ℕ)) 1 (MvPolynomial.C α*P))
      (r₀*b)).eval 0 = 1 := by
    rw [slice_border,t.first,← show (f^r₀).natDegree = r₀*b by rw [natDegree_pow,t.degree],
      coeff_natDegree]
    exact (t.monic.pow _).leadingCoeff
  have h₁ : slice (MvPolynomial.C α*P) (r₀*b) ≠ 0 := by
    rw [slice_scale]; exact mul_ne_zero (C_ne_zero.mpr ha) hn
  obtain ⟨A,M,hA,t₀⟩ := rows (Q := MvPolynomial.C β*Q) hy hm h₁ d
  have hh' := mul_ne_zero hA h₁
  obtain ⟨hne,hord⟩ := order t₀ (Nat.cast_pos.mpr p₀.vp') hy hm hp hq hu hh' hh
    (n := n) (l := l) (fun g _ => high g)
  have hJ : Keller (MvPolynomial.C α*P) (MvPolynomial.C β*Q) := by
    obtain ⟨a,he,hj⟩ := p₀.minimal.keller
    exact ⟨α*(β*a),mul_ne_zero ha (mul_ne_zero hb he),
      by rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
  have hdeg : (slice (MvPolynomial.C α*P) (r₀*b)).natDegree = k*(r₀*b) := by
    rw [slice_scale,natDegree_mul (C_ne_zero.mpr ha) hn,natDegree_C,zero_add,hd,
      mul_left_comm k r₀ b,hk]
  have h₀ : (slice (MvPolynomial.C α*P) (r₀*b)).rootMultiplicity 0 = k*(r₀*b) := by
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,ho,ht.order_zero g₀,mul_left_comm k r₀ b,hk]
  have he (x : K) (hx : x ≠ 0) :
      (slice (MvPolynomial.C α*P) (r₀*b)).rootMultiplicity x < r₀*b := by
    rw [slice_scale,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha) hn),
      rootMultiplicity_C,zero_add,ho]
    have hh₁ := Cover.two_orders ht.ne hx
    rw [ht.degree,ht.order_zero g₀] at hh₁
    have := ht.pos
    exact Nat.mul_lt_mul_of_pos_left (by omega) p₀.degrees.left_pos
  have hz := t₀.budget hJ hy hm hh' hh hne hdeg hk' (total_bound p₀.degrees.left |>.C_mul α)
    (by exact_mod_cast (show k*(r₀*b)+r₀*b*1 = r₀*(A₀+b) by rw [mul_left_comm k r₀ b,hk,mul_add,mul_one])) he (n := h*h*k-1)
  have hbound : h*(A*slice (MvPolynomial.C α*P) (r₀*b)).rootMultiplicity 0 <
      (principal M h).det.rootMultiplicity 0+h*h*k := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le v)
    zify at hl ⊢
    push_cast at hord
    linear_combination hl + hord
  have h₃ := hz (by omega)
  rw [h₀,← mul_assoc] at h₃
  exact (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide : 0 < 1)) hm).not_ge h₃

end Side

end J2.Seven360
