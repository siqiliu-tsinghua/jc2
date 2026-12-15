module

public import J2.Octic.Source
public import J2.Octic.Contact
public import J2.TwoTwentyFour.Seventh.Border
public import J2.Univariate.Orders
public import J2.Local.Right
public import J2.Univariate.Valuation

/-! # Two quadruple roots on the border and divisibility of the first error row -/

@[expose] public section
noncomputable section
namespace J2.Octic
open MvPolynomial Residue Sixfold.Last
open TwoTwentyFour.Seventh (start monic scale)

variable {K : Type*} [Field K] {P Q : Plane K} {n : ℕ} {z : K}

structure Normal (P Q : Plane K) : Prop extends Raw P Q where
  p : MonicY P 8
  q : MonicY Q 10

theorem normalize (h : Raw P Q) : ∃ U V : Plane K, Normal U V := by
  let a := (entry P 0 8)⁻¹
  let b := (entry Q 0 10)⁻¹
  have ha : a ≠ 0 := inv_ne_zero h.left.last
  have hb : b ≠ 0 := inv_ne_zero h.right.last
  have hp := scale h.left a ha
  have hq := scale h.right b hb
  refine ⟨_,_,⟨hp,hq,?_,?_⟩,monic hp ?_,monic hq ?_⟩
  · obtain ⟨δ,hh⟩ := h.deep
    exact ⟨δ,by rw [map_mul,subst_C]; exact hh.C_mul a⟩
  · obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
    refine ⟨a*b*j,A,B,t,c,d,mul_ne_zero (mul_ne_zero ha hb) hn,hA,?_⟩
    rw [localJac_scale,he,map_mul C (a*b) j,mul_assoc]
  · rw [entry_scale]
    exact inv_mul_cancel₀ h.left.last
  · rw [entry_scale]
    exact inv_mul_cancel₀ h.right.last

theorem unit (h : Raw P Q) (hz : z ≠ 0) : UnitSource (center z P) (center z Q) := by
  obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
  refine ⟨C j*(x K^11+C B*x K^10+C A*(center z (drift t c d))^2),?_,?_⟩
  · simp only [center,localJac_subst_y,he,map_mul,map_add,map_pow,subst_C,subst_x]
    rw [show pderiv 1 (y K) + pderiv 1 (C z) = 1 by simp [y]]
    ring
  · simp [center,drift,Polynomial.coeff_zero_eq_eval_zero,hz,hA,hn]

variable [CharZero K] [IsAlgClosed K]

theorem roots (h : Normal P Q) : ∃ z : K, z ≠ 0 ∧
    border P = (Polynomial.X*(Polynomial.X-Polynomial.C z))^4 ∧
    Starts (center z P) 4 ∧ Starts (center z Q) 5 := by
  have rel : RowRel 16 20 (border P) (border Q) := by
    obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
    have hh := congrArg border he
    rw [border_localJac] at hh
    unfold RowRel
    rw [mul_comm ((20:ℤ):Polynomial K) (border Q)]
    simpa [sub_eq_zero,mul_comm,mul_left_comm,mul_assoc] using hh
  have gap : Gaps 1 (border P) := fun _ _ _ _ hi => hi
  have h₀ : (border P).rootMultiplicity 0 = 4 := by rw [row_order_zero]; exact (start h.left).ord
  obtain ⟨z,hz,hp,hu⟩ := gap.order_at_zero h.p.border_ne (by rw [h₀,h.p.border_degree]; decide)
  have he := rel.orders (by decide) h.p.border_ne h.q.border_ne (by rw [h.p.border_degree]; decide) z
  rw [h₀,h.p.border_degree] at hu
  have hp' : (border P).rootMultiplicity z = 4 := by omega
  refine ⟨z,hz,?_,row_center_starts h.p.border_ne hp',row_center_starts h.q.border_ne (by omega)⟩
  rw [mul_pow]
  exact two_roots h.p.border_monic hz h.p.border_degree h₀ hp'

theorem test (h : Normal P Q) {k : ℕ} {f : Polynomial K} (hk : k < 7)
    (he : PowerRow 4 P k f) (hz : z ≠ 0) (hp : Starts (center z P) 4)
    (hq : Starts (center z Q) 5) :
    (Polynomial.X*(Polynomial.X-Polynomial.C z))^3 ∣ f := by
  obtain ⟨δ,hh⟩ := h.deep
  have hs : Starts (subst (x K) (shiftY 3 δ) P) (4*1) :=
    (start h.left).shift (by simp [shiftY])
  have ht := (he.shift (by decide : 0 < 3) δ).initial_order (by decide) (by decide)
    hs (a := 11) (b := 3) hh (by decide)
  have hv : 3 ≤ f.rootMultiplicity z := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact contact hp hq (unit h.toRaw hz) (he.at_center z) hk
  have hc := Residue.coprime_linear (v := (Polynomial.X-Polynomial.C z)) (z := 0) (by simp [hz])
  rw [map_zero,sub_zero] at hc
  rw [mul_pow]
  exact hc.pow.mul_dvd (dvd_of_xt (by omega))
    ((pow_dvd_pow _ hv).trans (Polynomial.pow_rootMultiplicity_dvd f z))

end J2.Octic
