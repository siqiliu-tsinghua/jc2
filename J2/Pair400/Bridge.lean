module

public import J2.Pair400.Center

/-! # 从第十六条路径构造带两个指定中心的低次多项式 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

def base (d : K) := X*(X-C d)

def movedX (d : K) (p : K[X]) := p.comp (X+C d)

@[simp] theorem shift_zero (P : Plane K) : translateX 0 P = P := by
  simp [translateX,subst_id]

@[simp] theorem base_move (d : K) : movedX d (base d) = base (-d) := by
  simp [movedX,base,mul_comp,sub_comp,mul_comm,sub_neg_eq_add]

@[simp] theorem eval_movedX (p : K[X]) (d t : K) : (movedX d p).eval t = p.eval (t+d) := by
  simp [movedX,eval_comp]

theorem shift_vertical (d : K) (p : K[X]) (P : Plane K) :
    translateX d (translateY p P) = translateY (movedX d p) (translateX d P) := by
  have he : subst (x K+MvPolynomial.C d) (y K) (along p) = along (movedX d p) :=
    translateX_along d p
  simp only [translateX,translateY,subst_subst,subst_x,subst_y,map_add,subst_C,he]

theorem shift_total (h : Bound (dir 1 1) P n) (d : K) :
    Bound (dir 1 1) (translateX d P) n :=
  h.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide))) (bound_y _ _)

structure Bridge (P R : Plane K) (r : ℕ) (d : K) (p : K[X]) : Prop where
  raw : Raised (base d) (5*r) P (translateY (-p) R)
  cap : Bound (dir 1 1) R (↑(10*r:ℕ))
  here : Close R r (p.eval 0)
  there : Close (translateX d R) r (p.eval d)

theorem Bridge.other (h : Bridge P R r d p) :
    Bridge (translateX d P) (translateX d R) r (-d) (movedX d p) := by
  refine ⟨?_,shift_total h.cap _,by simpa using h.there,by simpa [shift_twice] using h.here⟩
  have hg := h.raw.shift d
  change Raised (movedX d (base d)) _ _ _ at hg
  rw [base_move,shift_vertical,show movedX d (-p) = -movedX d p by simp [movedX,neg_comp]] at hg
  exact hg

theorem EndAt.join (h : EndAt P U r z) (k : EndAt (translateX d P) V r w)
    (hd : d ≠ 0) (hp : Bound (axis 1) P m) :
    ∃ R : Plane K, Raised (base d) (5*r) P R ∧ Raised (X-C d) (5*r) U R := by
  have hr := k.lift.shift (-d)
  rw [X_comp,map_neg,← sub_eq_add_neg,shift_twice,neg_add_cancel,shift_zero] at hr
  have hc : IsCoprime X (X-C d) := by
    have he := coprime_linear (v := X-C d) (z := 0) (by simp [hd])
    rw [map_zero,sub_zero] at he
    exact he
  obtain ⟨R,hR⟩ := h.lift.both hr X_ne_zero (monic_X_sub_C d).ne_zero hc hp
  exact ⟨R,hR,hR.cancel h.lift X_ne_zero⟩

theorem EndAt.bridge (h : EndAt P U r z) (k : EndAt (translateX d P) V r w)
    (hd : d ≠ 0) (hr : Raised (base d) (5*r) P R)
    (hb : Bound (dir 1 1) (translateY p R) (↑(10*r:ℕ))) (hq : q.natDegree ≤ 1)
    (he : (p+q).eval 0 = (-d)^5*z) (hf : (p+q).eval d = d^5*w) :
    Bridge P (translateY (p+q) R) r d (p+q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← translate_sum,add_neg_cancel]
    simpa [translateY,subst_id] using hr
  · rw [translate_sum]
    exact hb.subst (bound_x K _) ((bound_y K _).add (along_degree hq 1))
  · apply h.close (hr.cancel h.lift X_ne_zero)
    · simp [hd]
    simpa using he
  · have hR := hr.shift d
    change Raised (movedX d (base d)) _ _ _ at hR
    rw [base_move] at hR
    rw [shift_vertical,← show (movedX d (p+q)).eval 0 = (p+q).eval d by simp]
    apply k.close (hR.cancel k.lift X_ne_zero)
    · simp [hd]
    simpa using hf

variable [CharZero K] [IsAlgClosed K]

theorem bridge (h : Route16 P Q H z) :
    ∃ (d : K) (p : K[X]) (R S : Plane K), d ≠ 0 ∧ p.eval 0 ≠ 0 ∧ p.eval d ≠ 0 ∧
      Bridge P R 3 d p ∧ Bridge Q S 4 d p := by
  obtain ⟨d,w,U,V,U',V',hd,i,j⟩ := twin h
  obtain ⟨R,hr,hr'⟩ := i.first.join j.first hd (h.minimal.horizontal h.centered.left).bound
  obtain ⟨S,hs,hs'⟩ := i.second.join j.second hd (h.minimal.horizontal_right h.centered.right).bound
  obtain ⟨J,hJ⟩ := i.outside
  obtain ⟨p,hp,hp'⟩ := hJ.small i.degree i.tall i.right hr' hs'
  obtain ⟨q,hq,he,hf⟩ := align p hd ((-d)^5*z^5) (d^5*w)
  exact ⟨d,p+q,_,_,hd,he.symm ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hd)) i.nz,
    hf.symm ▸ mul_ne_zero (pow_ne_zero _ hd) j.nz,i.first.bridge j.first hd hr hp hq he hf,
    i.second.bridge j.second hd hs hp' hq he hf⟩

end J2.Pair400
