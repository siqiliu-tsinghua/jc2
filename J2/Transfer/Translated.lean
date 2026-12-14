module

public import J2.Transfer.Inner

/-! # Inherited divisibility at an arbitrary translated outer point

As long as the shifted height is positive, the original two divisors
survive on the new leading row. This prevents a group of exactly one
inherited step from splitting early.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A B D L r t c : ℤ} {n : ℕ} {z : K} {f g j : Polynomial K}
namespace Arc
variable {τ : ℤ} {v : Arc K τ} {p : Polynomial K}

variable [CharZero K] [IsAlgClosed K]

theorem Focus.transfer (hv : v.Focus P E r A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q B g) (l : Layer 0 1 (E+F) (localJac E F P Q) L j)
    (hr : RowRel E (L-c) f j)
    (hj : Guides P E (localJac E F P Q) (E+F-c) (L-c))
    (hs : v.Estimate E A (localJac E F P Q) (E+F-c) (L-c))
    (hτ : 0 < τ) (hw : τ ≤ v.s*c)
    (x : K) (hz : E ∣ (L-c)*(p.rootMultiplicity x:ℤ)) :
    E ∣ c*(p.rootMultiplicity x:ℤ) := by
  induction hn : (E+B-L).toNat using Nat.strong_induction_on generalizing Q F B g L j with
  | h n ih =>
    have hq := h.guide k l hr hj
    obtain ⟨t,ht⟩ := top_exists v.outer k.top.nonzero
    have hy : 0 < v.outer 1 := hτ
    have he := hq hy hv.outerPos hv.outerTop ht
    have hl := l.top.le (h.first.jac_bound k)
    obtain ⟨i,hi,hi'⟩ := h.gap hj l.top.nonzero (by omega) hy hv.outerPos hv.outerTop ht he
    obtain ⟨hq',hord⟩ := hv.follows ht h.pos h.defect (hv.outerTop.localRel ht hi hi') he
      (by omega) hs hw
    have hd := hord x
    rcases (show L ≤ E+B by omega).eq_or_lt with heq|hlt
    · have hr' := dvd_add (dvd_mul_right E (p.rootMultiplicity x:ℤ)) hd
      rw [← add_mul,← heq] at hr'
      rw [sub_mul] at hz
      exact (dvd_sub_right hr').mp hz
    · rw [← sub_zero L] at hr
      obtain ⟨V,T,B',L',g',j',k',l',hr',hdrop,u,d,ht',hL,he'⟩ :=
        local_improve h.first k l (by decide) h.pos h.up hr (by omega)
      rw [sub_zero] at hr'
      refine ih (E+B'-L').toNat (by omega) k' l' hr' ?_ ?_ ?_ rfl
      · intro w M D hw hw' hP hD
        rw [he'] at hD
        have hd' : d ≠ 0 := fun hz => hD.nonzero (by simp [hz])
        obtain ⟨a,ha⟩ := top_exists w k.top.nonzero
        obtain ⟨b,hb⟩ := top_exists w l.top.nonzero
        have hx : Top w (J2.x K) (w 0) :=
          top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
        have hdv := hD.unique ((hx.pow (T-((u:ℤ)+1)*F).toNat).mul
          (((ha.pow u).mul hb).C_mul hd'))
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr ht')] at hdv
        rw [hdv,hL]
        linear_combination (u:ℤ)*hq hw hw' hP ha + hj hw hw' hP hb
      · have hd' : d ≠ 0 := fun hz => l'.top.nonzero (by rw [he']; simp [hz])
        have hh := (((hq'.pow u).mul hs).scale hd').pad (F' := E+T-c) (by linarith)
        rwa [show E+T-c-(u*F+(E+F-c)) = T-((u:ℤ)+1)*F by ring,
          ← he',← add_sub_assoc,← hL] at hh
      · rw [hL,add_sub_assoc,add_mul,mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right hd _) hz

theorem Focus.orders_at (hv : v.Focus P E r A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (hτ : 0 < τ) (hw : τ ≤ v.s*c) (x : K) :
    E ∣ c*(p.rootMultiplicity x:ℤ) := by
  have l : Layer 0 1 (E+F) (localJac E F P Q) c (Polynomial.C z) := by
    rw [he]
    have ht := (layer_border (P := C z) (f := Polynomial.C z) (by simp)
      (Polynomial.C_ne_zero.mpr hz) c).pad (L := E+F) (by omega)
    rw [← hn,Int.toNat_natCast,mul_comm] at ht
    exact ht
  have hj : Guides P E (localJac E F P Q) (E+F-c) (c-c) := by
    intro w a b _ _ _ hq
    rw [he] at hq
    have hx : Top w (J2.x K) (w 0) :=
      top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)
    rw [hq.unique ((hx.pow n).C_mul hz),hn]
    ring
  refine hv.transfer h k l (by rw [sub_self]; exact rowRel_C _ _ _) hj ?_ hτ hw x (by simp)
  rw [he,sub_self,← hn]
  exact (Estimate.unit n v).scale hz

theorem Focus.orders {v : Arc K} (hv : v.Focus P E r A p) (h : Tall P E c f)
    (k : Layer 0 1 F Q F g) (hz : z ≠ 0) (hn : (n:ℤ) = E+F-c)
    (he : localJac E F P Q = C z*x K^n) (x : K) :
    E ∣ c*(p.rootMultiplicity x:ℤ) :=
  hv.orders_at h k hz hn he (by decide) (mul_pos v.sp h.defect) x

omit [CharZero K] [IsAlgClosed K] in
theorem focus {k : ℕ} (hp : Top v.outer P r) (hE : v.s*E < r) (hk : 0 < k)
    (hz : (faceCol v.outer r P).rootMultiplicity v.z = k)
    (hb : Bound v.inner (v.chart r P) (-(v.a*k)))
    (ha : 0 < v.b*(r-v.s*E)-v.a*k) :
    v.Focus P E r (v.b*(r-v.s*E)-v.a*k)
      (col (face v.inner (-(v.a*k)) (v.chart r P))) := by
  have hs := v.starts hp
  rw [hz] at hs
  have ht : Top v.inner (v.chart r P) (-(v.a*k)) :=
    top_of_mem hb hs.mem (by simp [inner,wt_inward])
  have hh := layer_of_top (show Top (inward v.a v.b) _ _ from ht) (r-v.s*E)
  rw [← sub_eq_add_neg] at hh
  have he : (col (face v.inner (-(v.a*k)) (v.chart r P))).natDegree = k := by
    have h₁ := (layer_bounds hs hh).2
    have h₂ := ht.faceCol_order (show v.inner 0 ≠ 0 from neg_ne_zero.mpr v.bp.ne')
      hs.mem (by simp [inner,wt_inward])
    rw [idx_right] at h₂
    exact Nat.le_antisymm (Int.ofNat_le.mp h₁) h₂
  exact ⟨hp,hE,hh,ha,hk.trans_eq he.symm,he.trans hz.symm,by rw [he]⟩

end Arc
end J2
