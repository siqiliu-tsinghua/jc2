module

public import J2.SevenEight.Regular
public import J2.Local.Sector

/-! # One polynomial shift puts both outputs in degrees seven and eight -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w l : K}

def source (a b c t : K) (V : Plane K) :=
  C a*V^3 + C b*(x K^8*V) + C c*x K^12 + C t*x K^13

theorem source_degree (a b c t u v w : K) :
    Bound ordinary (source a b c t (moveY (bend u v w))) 13 := by
  have hx : Bound ordinary (x K) 1 := bound_x _ _
  have hy : Bound ordinary (moveY (bend u v w)) 4 := by
    simp only [moveY,bend,map_mul,map_pow,map_add,along_C,along_X]
    exact ((bound_y K ordinary).mono (by decide)).sub
      (((((hx.pow 2).C_mul u).mono (by decide)).add
        (((hx.pow 3).C_mul v).mono (by decide))).add ((hx.pow 4).C_mul w))
  exact (((((hy.pow 3).C_mul a).mono (by decide)).add
    ((((hx.pow 8).mul hy).C_mul b).mono (by decide))).add
    (((hx.pow 12).C_mul c).mono (by decide))).add ((hx.pow 13).C_mul t)

theorem partner_degree [CharZero K] (hp : Bound ordinary P 7) (hm : MonicY P 7)
    (hj : Bound ordinary (localJac 7 8 P Q) 13) : Bound ordinary Q 8 := by
  by_cases hz : Q = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨d,hq⟩ := top_exists ordinary hz
  apply hq.bound.mono
  by_contra! hd
  have ht : Top (axis 1) (face ordinary 7 P) 7 := by
    have hb : Bound (axis 1) (face ordinary 7 P) 7 :=
      fun i hi => hm.bound i (mem_face_iff.mp hi).1
    apply top_of_mem hb (m := idx 0 7) _ (by simp)
    rw [mem_face_iff,mem_support_iff]
    refine ⟨?_,by simp [degree_pair]⟩
    change entry P 0 7 ≠ 0
    rw [← slice_coeff,hm.top]; simp
  have hh := hp.face_localJac hq.bound 7 8
  rw [hj.face_zero (by change (13:ℤ) < 7+d-1; omega)] at hh
  obtain ⟨e,he⟩ := top_exists (axis 1) hq.ne
  have := local_extrema hh.symm ht he
  norm_num [ordinary,axis] at this
  omega

theorem Table.shift (h : Table P e) (f : Polynomial K) :
    MonicY (subst (x K) (moveY f) P) e :=
  ⟨h.monic.bound.subst (bound_x K _) (bound_moveY f),
    (h.monic.bound.slice_moveY f).trans h.monic.top⟩

/-- The inverse shift still has the lower edge of the original table. -/
structure Small (e : ℕ) (u v w : K) (P : Plane K) : Prop where
  monic : MonicY P e
  degree : Bound ordinary P e
  low : ∀ i j, i+4*j < e →
    entry (subst (x K) (y K+along (bend u v w)) P) i j = 0

theorem Table.small (h : Table P e)
    (hd : Bound ordinary (subst (x K) (moveY (bend u v w)) P) e) :
    Small e u v w (subst (x K) (moveY (bend u v w)) P) := by
  refine ⟨h.shift _,hd,?_⟩
  rw [moveY,subst_subst,subst_x,map_sub,subst_y,subst_along,add_sub_cancel_right,subst_id]
  exact h.low

variable [CharZero K]

theorem small_pair (hp : Folded P 7) (hq : Folded Q 8)
    (ha : a ≠ 0) (ht : t ≠ 0) (hj : jac P Q = C a*x K^3+C b*x K+C c+C t*y K) :
    ∃ U V : Plane K, ∃ a b c t u v w : K, Small 7 u v w U ∧ Small 8 u v w V ∧
      a ≠ 0 ∧ t ≠ 0 ∧ localJac 7 8 U V = source a b c t (moveY (bend u v w)) := by
  obtain ⟨r,hr,h₁⟩ := hp.grid
  obtain ⟨s,hs,h₂⟩ := hq.grid
  obtain ⟨u,v,w,hd⟩ := hp.degree h₁
  let Z := bend u v w
  let U := subst (x K) (moveY Z) (C r*lift4 7 P)
  let V := subst (x K) (moveY Z) (C s*lift4 8 Q)
  have he : localJac 7 8 U V = source (r*s*a) (r*s*b) (r*s*c) (r*s*t) (moveY Z) := by
    rw [localJac_subst_y,lift4_jac hp hq hj]
    simp only [source,map_add,map_mul,map_pow,subst_C,subst_y,subst_x]
    simp [moveY,y,along_dy]
  have hl : Bound ordinary V 8 :=
    partner_degree hd (h₁.shift Z) (he.symm ▸ source_degree _ _ _ _ u v w)
  exact ⟨_,_,_,_,_,_,_,_,_,h₁.small hd,h₂.small hl,mul_ne_zero (mul_ne_zero hr hs) ha,
    mul_ne_zero (mul_ne_zero hr hs) ht,he⟩

omit [CharZero K] in
theorem shear (hp : Small 7 u v w P) (hq : Small 8 u v w Q) :
    ∃ R, Small 8 u v w R ∧ entry R 1 7 = 0 ∧ localJac 7 8 P R = localJac 7 8 P Q := by
  let r := entry Q 1 7
  have hb : Bound (axis 1) (C (-r)*(x K*P)) 7 :=
    ((bound_x K _).mul hp.monic.bound).C_mul _
  have hd : Bound ordinary (C (-r)*(x K*P)) 8 :=
    ((bound_x K _).mul hp.degree).C_mul _
  refine ⟨Q+C (-r)*(x K*P),⟨hq.monic.add hb (by decide),hq.degree.add hd,?_⟩,?_,?_⟩
  · intro i j he
    rw [map_add,map_mul,map_mul,subst_C,subst_x,entry_add,entry_scale,hq.low i j he,zero_add,
      ← slice_coeff,slice_x_mul]
    cases i with
    | zero => simp
    | succ i => rw [Polynomial.coeff_X_mul,slice_coeff,hp.low i j (by omega),mul_zero]
  · rw [entry_add,entry_scale,← slice_coeff (x K*P),slice_x_mul,hp.monic.top,mul_one]
    simp [r]
  simp only [localJac,radial,map_add,Derivation.leibniz,pderiv_C,smul_eq_mul,
    x,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  push_cast
  ring

theorem reduction [IsAlgClosed K] (h : Branch P Q H z 40 7 8 30 10 10 3 10 7 3) :
    ∃ U V : Plane K, ∃ a b c t u v w : K, Small 7 u v w U ∧ Small 8 u v w V ∧
      entry V 1 7 = 0 ∧ a ≠ 0 ∧ t ≠ 0 ∧ localJac 7 8 U V = source a b c t (moveY (bend u v w)) := by
  obtain ⟨_,_,hp,hq,_,_,_,_,ha,ht,hj⟩ := input h
  obtain ⟨_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,he⟩ := small_pair hp hq ha ht hj
  obtain ⟨R,hR,hz,hr⟩ := shear h₁ h₂
  exact ⟨_,_,_,_,_,_,_,_,_,h₁,hR,hz,h₃,h₄,hr.trans he⟩

end J2.SevenEight
