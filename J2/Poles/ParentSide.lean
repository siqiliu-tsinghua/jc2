module

public import J2.Poles.NestedCap
public import J2.Poles.MonicChart
public import J2.Path.SideOrders
public import J2.Cover.Full

/-! # A heavy endpoint and light nonzero roots on an intermediate side -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K}
    {r s g M B p k u v l c γ : ℕ}

theorem side_parent_at (h : PositiveSide P Q H r s g M B p k u v l B c)
    (hγ : γ = u+v) (he : B+v*g = B*γ) (hc : 1 < c) (hh : B < c*k) (hl : c*l ≤ B) :
    ∃ (U V : Plane K) (a : K), a ≠ 0 ∧
      U = C a*reindex (mixed u v) (↑(r*B:ℕ)) 1 P ∧
      V = reindex (mixed u v) (↑(s*B:ℕ)) 1 Q ∧
      ParentColumn U V (r*B) (s*B) (r*k) c γ ∧ Chart U V r s B c k := by
  let U := reindex (mixed u v) (↑(r*B:ℕ)) 1 P
  let V := reindex (mixed u v) (↑(s*B:ℕ)) 1 Q
  have h₀ : Chart U V r s B c k := by
    have hid : subst (x K) (y K+C 0) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp
    simpa only [centerFace,hid,AlgHom.id_apply] using
      h.chart (b := 1) h.col_ne h.col_zero hh
  obtain ⟨α,_,hα,_,hf,_⟩ := h.powers
  have hu : border U = Polynomial.C α*(col H)^r := by
    rw [h.first.bound.border_reindex,hf]
    change col _ = _
    rw [map_mul,col_C,map_pow]
  have hd : (border U).natDegree = r*B := by
    rw [hu,Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero _ h.col_ne),
      Polynomial.natDegree_C,Polynomial.natDegree_pow,h.col_degree,zero_add]
  obtain ⟨a,ha,t,hm⟩ := h₀.make_monic hd
  have hg : 0 < γ := by have := h.up'; omega
  have hU := (Cover.level hγ he h.degrees.left h.first.bound).C_mul a
  have hV := Cover.level hγ he h.degrees.right h.second.bound
  have hw : MonicY (C a*U) (r*B) := by
    refine ⟨hU.axis_of_level (by simpa using hg),?_⟩
    change Bound (dir 1 γ) _ ((↑(r*B:ℕ))*(γ:ℤ)) at hU
    rw [hU.slice_corner,hm,map_one]
  have hj := t.equation
  have hb := t.bound
  rw [Nat.add_mul] at hj hb
  have hk : k < B := by rw [h.rise]; exact Nat.lt_add_of_pos_right (Nat.mul_pos h.vp' h.pos)
  refine ⟨C a*U,V,a,ha,rfl,rfl,⟨Nat.mul_pos t.rp t.kp,Nat.mul_lt_mul_of_pos_left hk t.rp,hc,hb,hg,
    table hw (Nat.mul_pos t.rp t.dp) hg hU hV,t.second.ne,by rw [row_order_zero,t.first.ord],
    ?_,hj⟩,t⟩
  intro z hz
  rw [map_mul,border_C,Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) h₀.first.ne),Polynomial.rootMultiplicity_C,
    zero_add,hu,Polynomial.rootMultiplicity_mul (hu ▸ h₀.first.ne),
    Polynomial.rootMultiplicity_C,zero_add,order_pow h.col_ne,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (h.col_order_le hz)).trans hl)

theorem side_parent (h : PositiveSide P Q H r s g M B p k u v l B c)
    (hγ : γ = u+v) (he : B+v*g = B*γ) (hc : 1 < c) (hh : B < c*k) (hl : c*l ≤ B) :
    ∃ U V : Plane K, ParentColumn U V (r*B) (s*B) (r*k) c γ ∧ Chart U V r s B c k := by
  obtain ⟨U,V,_,_,_,_,h₁,h₂⟩ := side_parent_at h hγ he hc hh hl
  exact ⟨U,V,h₁,h₂⟩

end J2.Poles
