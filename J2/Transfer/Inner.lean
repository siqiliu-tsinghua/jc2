module

public import J2.Transfer.Arc

/-! # The Jacobian gap after an outer reindexing and an arbitrary translation -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K}

namespace Arc
variable {τ : ℤ} {v : Arc K τ} {k : ℕ} {u : ℤ}

theorem chart_jac (hp : Bound v.outer P r) (hq : Bound v.outer Q t) (E F : ℤ) :
    localJac (r-v.s*E) (t-v.s*F) (v.chart r P) (v.chart t Q) =
      (-v.s:ℤ) * v.chart (r+t-τ) (localJac E F P Q) := by
  have hw : inward (-τ) (-v.s) = v.outer := by ext i; fin_cases i <;> simp
  have he := reindex_inward (show Bound (inward (-τ) (-v.s)) P r by rwa [hw])
    (show Bound (inward (-τ) (-v.s)) Q t by rwa [hw]) E F
  rw [hw,neg_mul,neg_mul,neg_add_eq_sub,neg_add_eq_sub,← sub_eq_add_neg,
    reindex_int_mul] at he
  simp only [chart,localJac_subst_y,v.derivative,mul_one,he,map_mul,map_intCast]

theorem Estimate.gap (h : v.Estimate E A (localJac E F P Q) (E+F-c) (L-c))
    (hp : Top v.outer P r) (hq : Top v.outer Q t)
    (hE : 0 < E) (hA : 0 < A) (hc : 0 < c) (hl : L ≤ E+B)
    (hU : B*A ≤ E*u) (hh : τ ≤ v.s*c) :
    ∃ D, Bound v.inner (localJac (r-v.s*E) (t-v.s*F) (v.chart r P) (v.chart t Q)) D ∧
      D+v.b*((r-v.s*E)+(t-v.s*F)) < A+u+v.a := by
  obtain ⟨i,d,hi,hb,he⟩ := h.bound
  have hle := hi.le (hp.bound.localJac hq.bound E F)
  rw [v.right] at hle
  refine ⟨-v.b*(r+t-τ-i)+d,?_,?_⟩
  · rw [chart_jac hp.bound hq.bound,← map_intCast (C : K →+* Plane K)]
    apply Bound.C_mul
    rw [chart,hi.bound.reindex_raise hle,map_mul,map_pow,subst_x]
    have hx := (bound_x K v.inner).pow (r+t-τ-i).toNat
    rw [Int.toNat_of_nonneg (by omega),mul_comm] at hx
    exact hx.mul hb
  · apply lt_of_mul_lt_mul_left _ hE.le
    have hd : 0 < E*v.a := mul_pos hE v.ap
    have hv := v.bp
    have hcA : 0 ≤ c*A := by positivity
    linear_combination he + hU + A*hl + E*v.b*hh + hd + hcA

theorem layer_bounds {H : Polynomial K} (hk : Starts Q k)
    (ht : Layer v.a v.b F Q u H) :
    v.b*F-v.a*k ≤ u ∧ (H.natDegree:ℤ) ≤ k := by
  have hh := ht.top.bound _ hk.mem
  rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero] at hh
  obtain ⟨d,_,he,hd⟩ := ht.top.faceCol_term (show inward v.a v.b 0 ≠ 0 from neg_ne_zero.mpr v.bp.ne')
  rw [faceCol,ht.row] at hd
  rw [wt_inward,hd] at he
  have := mul_nonneg v.bp.le (Int.natCast_nonneg (d 0))
  exact ⟨by omega,le_of_mul_le_mul_left (by omega) v.ap⟩

structure Focus (v : Arc K τ) (P : Plane K) (E r A : ℤ) (f : Polynomial K) : Prop where
  outerTop : Top v.outer P r
  outerPos : v.s*E < r
  innerTop : Layer v.a v.b (r-v.s*E) (v.chart r P) A f
  innerPos : 0 < A
  degPos : 0 < f.natDegree
  degEq : f.natDegree = (faceCol v.outer r P).rootMultiplicity v.z
  height : A = v.b*(r-v.s*E)-v.a*f.natDegree

theorem Focus.follows [CharZero K]
    (h : v.Focus P E r A f) (hq : Top v.outer Q t) (hE : 0 < E) (hc : 0 < c)
    (hr : RowRel (r-v.s*E) (t-v.s*F) (faceCol v.outer r P) (faceCol v.outer t Q))
    (ht : E*(t-v.s*F) = B*(r-v.s*E)) (hl : L ≤ E+B)
    (hj : v.Estimate E A (localJac E F P Q) (E+F-c) (L-c)) (hw : τ ≤ v.s*c) :
    v.Estimate E A Q F B ∧ ∀ x : K, E ∣ B*(f.rootMultiplicity x:ℤ) := by
  have hs := v.starts hq
  let k := (faceCol v.outer t Q).rootMultiplicity v.z
  have hd : 0 < (faceCol v.outer r P).natDegree :=
    h.degPos.trans_le (h.degEq.le.trans (order_le_degree _ _))
  have hu : E*k = B*f.natDegree := by
    have he := hr.orders (sub_pos.mpr h.outerPos) (h.outerTop.faceCol_ne v.sp.ne')
      (hq.faceCol_ne v.sp.ne') hd v.z
    apply mul_left_cancel₀ (sub_pos.mpr h.outerPos).ne'
    rw [h.degEq]
    unfold k
    linear_combination E*he + ((faceCol v.outer r P).rootMultiplicity v.z:ℤ)*ht
  obtain ⟨u,H,hH⟩ := layer_exists v.a v.b (t-v.s*F) hs.nonzero
  obtain ⟨h₁,h₂⟩ := layer_bounds hs hH
  have hle : B*A ≤ E*u := by
    rw [h.height]
    change v.b*(t-v.s*F)-v.a*k ≤ u at h₁
    linear_combination E*h₁ - v.b*ht + v.a*hu
  obtain ⟨d,hd,hd'⟩ := hj.gap h.outerTop hq hE h.innerPos hc hl hle hw
  have hh : RowRel A u f H := by
    have hx := h.innerTop.bracket hH
    unfold inner at hd
    rw [hd.face_zero (by omega),map_zero,mul_zero,sub_eq_zero] at hx
    exact hx
  have hfn := h.innerTop.ne v.bp
  have hgn := hH.ne v.bp
  have he : E*u = B*A := by
    refine le_antisymm ?_ hle
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr h.degPos)
    have hdg := hh.degrees h.innerPos hfn hgn h.degPos
    change (H.natDegree:ℤ) ≤ k at h₂
    have ha := h.innerPos
    linear_combination A*E*h₂ - E*hdg + A*hu
  refine ⟨⟨t,_,hq,hH.top.bound,?_⟩,fun x => ?_⟩
  · rw [sub_add_cancel,he]
  · refine ⟨H.rootMultiplicity x,?_⟩
    have hor := hh.orders h.innerPos hfn hgn h.degPos x
    apply mul_left_cancel₀ h.innerPos.ne'
    linear_combination -E*hor - (f.rootMultiplicity x:ℤ)*he

end Arc
end J2
