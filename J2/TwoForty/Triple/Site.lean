module

public import J2.TwoForty.Triple.Input
public import J2.TwoForty.Triple.Away
public import J2.TwoForty.Triple.Cubic
public import J2.OneNinetyTwo.Satellite

/-! # A uniform local chart for a triple and a simple point -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V R : Plane K} {z J a v : K} {f : Polynomial K}
    {n r i : ℕ}

/-- A fourfold point has split into a triple and a simple point at distance one. -/
structure Site (P Q : Plane K) (J : K) (f : Polynomial K) (z : K) : Prop where
  hp : Bound (inward 1 1) P (-12)
  hq : Bound (inward 1 1) Q (-16)
  jn : J ≠ 0
  equation : localJac 36 48 P Q = MvPolynomial.C J*x K^77
  ne : f ≠ 0
  degree : f.natDegree = 4
  root : f.rootMultiplicity z = 3
  first : border (inner 12 P) = f^3
  second : border (inner 16 Q) = f^4

def TripleAt (P Q : Plane K) (J : K) := ∃ f z, Site P Q J f z

theorem make_site (hp : Bound (inward 1 1) P (-12)) (hq : Bound (inward 1 1) Q (-16))
    (hn : J ≠ 0) (hj : localJac 36 48 P Q = MvPolynomial.C J*x K^77)
    (ha : a ≠ 0) (h₁ : (border P).coeff 12 = a^3) (h₂ : (border Q).coeff 16 = a^4)
    (hm : f.Monic) (hd : f.natDegree = 4) (ho : f.rootMultiplicity z = 3)
    {p q : K} (h₃ : border (inner 12 P) = C p*f^3) (h₄ : border (inner 16 Q) = C q*f^4) :
    TripleAt P Q J := by
  have hu : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(12:ℕ))) := hp
  have hv : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) Q (-((↑(1:ℕ):ℤ)*↑(16:ℕ))) := hq
  have h : C a*f ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) hm.ne_zero
  refine ⟨C a*f,z,hp,hq,hn,hj,h,by rw [natDegree_C_mul ha,hd],
    by rw [rootMultiplicity_mul h,rootMultiplicity_C,zero_add,ho],?_,?_⟩
  · exact border_from_top hm.ne_zero hd h₃ ((hu.initial_top (by decide)).trans h₁) |>.trans
      (by simp [GD.unitLeading,hm.leadingCoeff])
  · exact border_from_top hm.ne_zero hd h₄ ((hv.initial_top (by decide)).trans h₂) |>.trans
      (by simp [GD.unitLeading,hm.leadingCoeff])

theorem move_inner (hp : Bound (inward 1 1) P (-(n:ℤ))) (i : ℕ) (z : K) :
    inner n (subst (x K) (shiftY (i+1) z) P) = subst (x K) (shiftY i z) (inner n P) := by
  simpa [Poles.child,center,Cluster.focus,inner] using
    child_shift (a := 1) (z := 0) hp i z

theorem TripleAt.shear (h : TripleAt P Q J) (hi : 0 < i) (t : K) :
    TripleAt (subst (x K) (shiftY i t) P) (subst (x K) (shiftY i t) Q) J := by
  obtain ⟨f,z,h⟩ := h
  have hj : localJac 36 48 (subst (x K) (shiftY i t) P) (subst (x K) (shiftY i t) Q) =
      MvPolynomial.C J*x K^77 := by
    rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]
  rcases Nat.eq_or_lt_of_le (show 1 ≤ i from hi) with rfl|hh
  · have he (P : Plane K) : subst (x K) (shiftY 0 t) P = center t P := by simp [shiftY,center]
    refine ⟨f.comp (X+C t),z-t,step_inward (k := 12) h.hp 0 t,step_inward (k := 16) h.hq 0 t,
      h.jn,hj,mt comp_X_add_C_eq_zero_iff.mp h.ne,?_,?_,?_,?_⟩
    · rw [natDegree_comp,natDegree_X_add_C,mul_one,h.degree]
    · rw [order_comp h.ne (by simp),eval_add,eval_X,eval_C,sub_add_cancel,h.root]
    · rw [move_inner (n := 12) h.hp 0,he,border_center,h.first,pow_comp]
    · rw [move_inner (n := 16) h.hq 0,he,border_center,h.second,pow_comp]
  obtain ⟨l,hl⟩ := inner_shift (n := 12) h.hp hh t
  obtain ⟨r,hr⟩ := inner_shift (n := 16) h.hq hh t
  exact ⟨f,z,l,r,h.jn,hj,h.ne,h.degree,h.root,hl.trans h.first,hr.trans h.second⟩

theorem TripleAt.back (path : Shifts 3 4 7 4 P Q U V) (h : TripleAt U V J) : TripleAt P Q J := by
  induction path with
  | refl => exact h
  | @push U V H i t _ w _ _ _ ih =>
    apply ih
    have he (W : Plane K) : subst (x K) (shiftY i (-t)) (subst (x K) (shiftY i t) W) = W := by
      simp [subst_subst,shiftY,add_assoc]
    simpa only [he] using h.shear w.ap (-t)

theorem Frame.origin (w : Frame P Q a J f) : TripleAt P Q J := by
  obtain ⟨z,hz⟩ := w.root
  obtain ⟨p,_,hp⟩ := w.left.innerFace
  obtain ⟨q,_,hq⟩ := w.right.innerFace
  let g := (X-C a)*(X-C (-a))
  have hu : base a = (X-C 0)^1*g := by simp [base,g,mul_assoc]
  have he (n : ℕ) (W : Plane K) (hw : border W = base a^n) :
      (border W).coeff n = (g.eval 0)^n := by
    simpa [center,subst_id] using centered_top hw hu
  refine make_site w.left.low w.right.low w.jn w.equation (a := (g.eval 0)^4)
    (pow_ne_zero _ (by simp [g,w.nz])) ?_ ?_ w.monic w.degree hz hp hq
  · rw [← pow_mul]; exact he 12 P w.left.first
  · rw [← pow_mul]; exact he 16 Q w.right.first

namespace Site

variable (h : Site P Q J f z)
include h

theorem jac : localJac 24 32 (inner 12 P) (inner 16 Q) = MvPolynomial.C J*x K^50 := by
  simpa [inner] using inward_source h.hp h.hq h.equation

theorem src : Source (inner 12 P) (inner 16 Q) 24 32 6 := ⟨_,h.jac⟩

theorem centered :
    localJac 24 32 (center z (inner 12 P)) (center z (inner 16 Q)) = MvPolynomial.C J*x K^50 := by
  rw [center,localJac_subst_y,h.jac]
  simp [y]

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem chart : Chart (center z (inner 12 P)) (center z (inner 16 Q)) 3 4 8 6 3 := by
  have ho : (f.comp (X+C z)).rootMultiplicity 0 = 3 := by
    rw [order_comp h.ne (by simp),eval_add,eval_X,eval_C,zero_add,h.root]
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.ne
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    Double.Column.starts ?_ hn ho,Double.Column.starts ?_ hn ho,J,h.jn,h.centered⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]

def Path (P Q U V : Plane K) (z : K) :=
  Shifts 3 4 6 3 (center z (inner 12 P)) (center z (inner 16 Q)) U V

theorem terminal : ∃ U V, Path P Q U V z ∧ Tie U V 3 4 3 5 2 ∧
    ∃ u : K, EndForm 3 4 3 2 (initialCol U 5 2 9) (initialCol V 5 2 12) u (2*J) := by
  obtain ⟨U,V,p,g,t⟩ := h.chart.forced (a := 5) (b := 2) (by decide +kernel)
    (by decide) (by decide)
  obtain ⟨T,ht,_⟩ := order_factor h.ne z
  rw [h.root] at ht
  have he := t.endForm g p h.first h.second (n := 50) h.centered ht (d := 1) rfl (by decide) rfl
  exact ⟨U,V,p,t,_,by simpa using he⟩

omit [CharZero K] [IsAlgClosed K] in
theorem order_iff {t : K} {B W : Plane K} {n N : ℕ}
    (g : Piece (inner 12 P) W B R n N) (hn : 0 < N) (hm : n = 12) :
    (border B).rootMultiplicity t = 3*f.rootMultiplicity t := by
  subst n
  have he := g.border_scalar (by rw [h.first,natDegree_pow,h.degree]) (by
    rw [h.first];exact pow_ne_zero _ h.ne) hn
  obtain ⟨a,ha,hb⟩ := he
  rw [← order_pow h.ne,← h.first,hb,
    rootMultiplicity_mul (mul_ne_zero g.monic.border_ne (C_ne_zero.mpr ha)),rootMultiplicity_C,add_zero]

theorem nonzero (hv : Value P Q 12 512 15 v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨B,W,hw,he⟩ := hv.next (by decide) (a := 1) (b := 1) (by decide) (by decide)
    (n := 16) h.hp h.hq (j := 10) (M := 128) rfl (by decide)
  have hx : Piece (inner 12 P) (inner 16 Q) B W 12 128 := hw
  have ht := hx.select (z := z) (k := 9) (by rw [h.order_iff hx (by decide) rfl,h.root])
    (by decide) (by decide) (i := 10) (by decide) h.src (by
      intro t hn _
      have h₁ := Cover.two_orders h.ne hn
      rw [h.root,h.degree] at h₁
      rw [h.order_iff hx (by decide) rfl]
      constructor <;> omega)
  rw [he] at ht
  obtain ⟨U,V,path,t,u,g⟩ := h.terminal
  obtain ⟨D,hd,hr,hg⟩ := (ht.shifts (by decide) path).leading (by decide) t.ap t.bp
    t.first t.second rfl (by decide) g.da
  exact First.nonzero g (mul_ne_zero (by norm_num) h.jn) hd (by simpa using hr) hg

end Site

end J2.TwoForty.First
