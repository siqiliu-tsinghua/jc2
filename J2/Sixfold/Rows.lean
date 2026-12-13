module

public import J2.Sixfold.Probe
public import J2.Twisted.Raw
public import J2.Residue.Dilate

/-! # The horizontal degrees and leading polynomials after the quadratic change -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue Cover OneForty Twisted

variable {K : Type*} [Field K] {P S₀ : Plane K} {a t u v z c d : K} {e n p b : ℕ}

theorem Side.upper (h : Side P e a c d) (t u : K) :
    Bound (dir 1 2) (out a t u e P) (↑(e*14:ℕ)) :=
  h.cover.back_bound.subst ((bound_x _ _).add ((bound_C _ _).mono (by decide)))
    (((bound_y _ _).add ((bound_C _ _).mono (by decide))).add
      ((((bound_x _ _).pow 2).C_mul _).mono (by decide)))

theorem Read.entry_iff [CharZero K] (h : Read P S₀ b p n a) (ha : a ≠ 0)
    {i j : ℕ} (he : wt (dir b (-(p:ℤ))) (idx i j) = n) :
    entry P i j = 0 ↔ (border S₀).coeff j = 0 := by
  rw [h.coeff _ _ he]
  simp [pow_ne_zero _ ha,ha]

variable [CharZero K]

theorem Side.edge (h : Side P e a c d) (ha : a ≠ 0) (hh : Late (near a t u P) e) :
    Bound (dir 2 (-1)) (out a t u e P) e :=
  (h.read ha (by decide : 1 < 2*2) (n := e) (m := 27*e) (by omega)
    (show zoom (2*2+1) 2 (near a t u P) = _ from zoom_eq (a := 5) (b := 2) hh)).bound

theorem Side.first (h : Side P e a c d) (ha : a ≠ 0) (hh : First (near a t u P) e) :
    Part (out a t u e P) e 3 Polynomial.X := by
  obtain ⟨hw,S,k,hk,hz,hc⟩ := hh
  have hr := h.read ha (by decide : 0 < 1*2) (n := e*3) (m := 11*e) (by omega) hz
  refine ⟨?_,?_,single_dvd (h.edge ha hw)⟩
  · intro m hm
    have := hr.bound _ hm
    rw [wt_dir] at this
    rw [wt_axis]
    omega
  have he (j : ℕ) := hr.entry_iff ha (i := e*3) (j := j) (by rw [wt_dir,idx_left,idx_right]; omega)
  have hn : (coeffX (out a t u e P) (e*3)).coeff (e*5) ≠ 0 := by
    rw [coeffX_coeff,Ne,he,hc,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    exact hk
  refine ⟨_,hn,?_⟩
  rw [show 2*(e*3)-e = e*5 by omega]
  apply polynomial_single
  intro j hj
  rw [coeffX_coeff,he,hc,Polynomial.coeff_C_mul_X_pow,ite_eq_right hj]

theorem Side.corner (h : Side P e a c d) (ha : a ≠ 0) (he : 0 < e)
    (hh : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) (near a t u P) (-(↑(2*(e*6):ℕ):ℤ))) :
    entry (out a t u e P) (e*2) (e*6) ≠ 0 := by
  have hr := h.read ha (by decide : 0 < 1*2) (n := e*2) (m := 2*(e*6)) (by omega)
    (zoom_eq hh)
  have hd := (h.start t u).column_degree (by decide : 0 < 2) (by decide : 0 < 1)
    (by rw [← Nat.cast_mul]; exact hh)
  rw [← Nat.cast_mul] at hd
  rw [Ne,hr.entry_iff ha (by rw [wt_dir,idx_left,idx_right]; omega)]
  generalize reindex (inward (↑(2:ℕ)) (↑(1:ℕ))) (-(↑(2*(e*6):ℕ):ℤ)) 1 (near a t u P) = S at hd ⊢
  have hs : border S ≠ 0 := by
    intro hz
    rw [hz,Polynomial.natDegree_zero] at hd
    omega
  intro hh
  exact Polynomial.leadingCoeff_ne_zero.mpr hs (by rw [← Polynomial.coeff_natDegree,hd]; exact hh)

theorem Side.second (h : Side P e a c d) (ha : a ≠ 0) (he : 0 < e)
    (hu : Second (near a t u P) e) (hv : Second (near a t v P) e) (hs : u ≠ v) :
    Part (dilate 1 (β a ((u-v)/2)) 1 (out a t ((u+v)/2) e P)) e 2 (quad K) := by
  let w := (u+v)/2
  let r := β a ((u-v)/2)
  have hr : r ≠ 0 := by simp [r,β,ha,sub_ne_zero.mpr hs]
  have move (l q : K) (he : r*l+β a w = β a q) :
      center l (dilate 1 r 1 (out a t w e P)) = dilate 1 r 1 (out a t q e P) := by
    rw [← scale_center]
    congr 1
    simp only [center,out,change,offset,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,
      subst_C]
    rw [← map_mul,add_assoc (y K) (C (r*l)) (C (β a w)),← map_add,he]
  have h₁ := move 1 u (by unfold r w β; ring)
  have h₂ := move (-1) v (by unfold r w β; ring)
  refine two (by rw [h₁]; exact (h.edge ha hu.1).dilate _ _ _)
    (by rw [h₂]; exact (h.edge ha hv.1).dilate _ _ _) ((h.upper t w).dilate _ _ _) ?_
  have hb : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) (near a t w P) (-(↑(2*(e*6):ℕ):ℤ)) := by
    have heq : near a t w P = subst (x K) (shiftY 2 (w-u)) (near a t u P) := by
      simp only [near,shiftY,subst_subst,map_add,map_mul,map_pow,map_sub,subst_x,subst_y,subst_C]
      congr 2
      ring
    rw [heq]
    exact hu.2.subst (bound_x _ _) (bound_shiftY (by decide) _)
  intro hz
  have ht := congrArg (fun f : Polynomial K => f.coeff (e*6)) hz
  simp only [coeffX_coeff,entry_dilate,one_pow,one_mul,Polynomial.coeff_zero] at ht
  exact mul_ne_zero (pow_ne_zero _ hr) (h.corner ha he hb) ht

end J2.Sixfold
