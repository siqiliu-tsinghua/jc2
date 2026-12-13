module

public import J2.TwoTwentyFour.Seventh.Source
public import J2.TwoTwentyFour.Seventh.Contact
public import J2.Univariate.Orders
public import J2.Local.Right
public import J2.Univariate.Valuation

/-! # Two triple roots on the border and divisibility of the first error row -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open MvPolynomial Residue Sixfold.Last

variable {K : Type*} [Field K] {P Q : Plane K} {n : ℕ} {z : K}

theorem start (h : Shape P n) : Starts P n := by
  have hn : (border P).coeff n ≠ 0 := by rw [border_coeff]; exact h.first
  have he : border P ≠ 0 := fun e => hn (by rw [e,Polynomial.coeff_zero])
  refine ⟨he,le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hn) ?_⟩
  have ht := Polynomial.coeff_natTrailingDegree_ne_zero.mpr he
  rw [border_coeff] at ht
  have hw := h.low _ (mem_support_iff.mpr ht)
  rw [wt_inward,idx_left,idx_right] at hw
  omega

theorem scale (h : Shape P n) (a : K) (ha : a ≠ 0) : Shape (C a*P) n :=
  ⟨h.low.C_mul a,h.high.C_mul a,by rw [entry_scale]; exact mul_ne_zero ha h.first,
    by rw [entry_scale]; exact mul_ne_zero ha h.last⟩

theorem monic (h : Shape P n) (ha : entry P 0 (n*2) = 1) : MonicY P (n*2) := by
  constructor
  · intro m hm
    have ht := h.high _ hm
    rw [wt_dir] at ht
    rw [wt_axis]
    omega
  ext i
  rw [slice_coeff,Polynomial.coeff_one]
  split
  · subst i; exact ha
  · by_contra he
    have hh := h.high _ (mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at hh
    omega

structure Normal (P Q : Plane K) : Prop extends Raw P Q where
  p : MonicY P 6
  q : MonicY Q 8

theorem normalize (h : Raw P Q) : ∃ U V : Plane K, Normal U V := by
  let a := (entry P 0 6)⁻¹
  let b := (entry Q 0 8)⁻¹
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
    border P = (Polynomial.X*(Polynomial.X-Polynomial.C z))^3 ∧
    Starts (center z P) 3 ∧ Starts (center z Q) 4 := by
  have rel : RowRel 12 16 (border P) (border Q) := by
    obtain ⟨j,A,B,t,c,d,hn,hA,he⟩ := h.source
    have hh := congrArg border he
    rw [border_localJac] at hh
    unfold RowRel
    rw [mul_comm ((16:ℤ):Polynomial K) (border Q)]
    simpa [sub_eq_zero,mul_comm,mul_left_comm,mul_assoc] using hh
  have gap : Gaps 1 (border P) := fun _ _ _ _ hi => hi
  have h₀ : (border P).rootMultiplicity 0 = 3 := by rw [row_order_zero]; exact (start h.left).ord
  obtain ⟨z,hz,hp,hu⟩ := gap.order_at_zero h.p.border_ne (by rw [h₀,h.p.border_degree]; decide)
  have he := rel.orders (by decide) h.p.border_ne h.q.border_ne (by rw [h.p.border_degree]; decide) z
  rw [h₀,h.p.border_degree] at hu
  have hp' : (border P).rootMultiplicity z = 3 := by omega
  refine ⟨z,hz,?_,row_center_starts h.p.border_ne hp',row_center_starts h.q.border_ne (by omega)⟩
  rw [mul_pow]
  exact two_roots h.p.border_monic hz h.p.border_degree h₀ hp'

theorem test (h : Normal P Q) {k : ℕ} {f : Polynomial K} (hk : k < 7)
    (he : PowerRow 3 P k f) (hz : z ≠ 0) (hp : Starts (center z P) 3)
    (hq : Starts (center z Q) 4) :
    (Polynomial.X*(Polynomial.X-Polynomial.C z))^2 ∣ f := by
  obtain ⟨δ,hh⟩ := h.deep
  have hs : Starts (subst (x K) (shiftY 3 δ) P) (3*1) :=
    (start h.left).shift (by simp [shiftY])
  have ht := (he.shift (by decide : 0 < 3) δ).initial_order (by decide) (by decide)
    hs (a := 7) (b := 2) hh (by decide)
  have hv : 2 ≤ f.rootMultiplicity z := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact contact hp hq (unit h.toRaw hz) (he.at_center z) hk
  have hc := Residue.coprime_linear (v := (Polynomial.X-Polynomial.C z)) (z := 0) (by simp [hz])
  rw [map_zero,sub_zero] at hc
  rw [mul_pow]
  exact hc.pow.mul_dvd (dvd_of_xt (by omega))
    ((pow_dvd_pow _ hv).trans (Polynomial.pow_rootMultiplicity_dvd f z))

end J2.TwoTwentyFour.Seventh
