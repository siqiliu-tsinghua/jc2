module

public import J2.TwoForty.Triple.Grid

/-! # The nonvanishing tenth coefficient of the fifth row -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q E F : Plane K} {J z α β a u : K} {f g : Polynomial K}

theorem product (f g : Polynomial K) (n : ℕ) : (f*g).coeff n =
    ∑ i ∈ Finset.range (n+1), f.coeff i*g.coeff (n-i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*g.coeff j) n

open Polynomial in
theorem next_to_triple [CharZero K] (hf : f ≠ 0) (hd : f.natDegree = 4)
    (hz : f.rootMultiplicity z = 3) :
    ((f.comp (Polynomial.X+Polynomial.C z))^3).coeff 10 ≠ 0 := by
  obtain ⟨L,hL,hn⟩ := order_factor hf z
  rw [hz] at hL
  have hne : L ≠ 0 := fun h => hn (by simp [h])
  have he := hd
  rw [hL,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hne,natDegree_pow,
    natDegree_X_sub_C] at he
  let T := L.comp (Polynomial.X+Polynomial.C z)
  have hT : T.natDegree = 1 := by
    rw [show T = _ from rfl,natDegree_comp,natDegree_X_add_C]
    omega
  have ht : T.coeff 1 ≠ 0 := by
    rw [← hT,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hT)
  have h₀ : T.coeff 0 ≠ 0 := by simpa [T,coeff_zero_eq_eval_zero,eval_comp] using hn
  rw [hL,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_pow,← pow_mul]
  change ((Polynomial.X:Polynomial K)^9*T^3).coeff (9+1) ≠ 0
  rw [coeff_X_pow_mul,show (T^3).coeff 1 = 3*T.coeff 1*(T.coeff 0)^2 by
    simp [pow_succ,product,Finset.sum_range_succ]
    ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ht) (pow_ne_zero _ h₀)

theorem stage_border (z α β : K) (n : ℕ) (P : Plane K) :
    border (stage z α β n P) = (border (Poles.inner n P)).comp (Polynomial.X+Polynomial.C z) := by
  rw [stage,Residue.slide,border_subst]
  simp [border_center]

theorem Point.extra [CharZero K] (h : Point P Q J f z α β) :
    entry (corner z α β 12 9 P) 5 10 ≠ 0 := by
  have hp : Bound (inward ↑(5:ℕ) ↑(2:ℕ)) (stage z α β 12 P) (-((↑(5:ℕ):ℤ)*↑(9:ℕ))) :=
    h.tie.first
  rw [← faceCol_entry (w := dir (-1) ↑(5:ℕ)) (d := (↑(5:ℕ)*↑(9:ℕ):ℤ))
    (by decide) (by rw [wt_dir,idx_left,idx_right];decide),
    corner,Cluster.parent hp (by decide),stage_border,h.first,Polynomial.pow_comp]
  exact next_to_triple h.ne h.degree h.root

structure Physical (E F : Plane K) (u J : K) : Prop where
  jn : J ≠ 0
  equation : localJac 3 4 E F = C J
  form : EndForm 3 4 3 2 (border E) (border F) u J
  ge : Four E (-1)
  gf : Four F 0
  left : Bound (slope 5) E 45
  right : Bound (slope 5) F 60
  extra : entry E 5 10 ≠ 0

theorem Frame.physical [CharZero K] (h : Frame P Q a J f) (ho : Point P Q J g z 0 β) :
    ∃ u, Physical (corner z 0 β 12 9 P) (corner z 0 β 16 12 Q) u (2*J) := by
  obtain ⟨u,w⟩ := ho.form
  refine ⟨u,mul_ne_zero (by norm_num) h.jn,ho.terminal_jac,w,
    view_support h.left.parity ho.expand_left (by decide),
    view_support h.right.parity ho.expand_right (by decide),?_,?_,ho.extra⟩
  · exact (Cluster.top ho.tie.first ho.tie.bp (by
      rw [stage_border,ho.first]
      exact mt Polynomial.comp_X_add_C_eq_zero_iff.mp (pow_ne_zero _ ho.ne))).bound
  exact (Cluster.top ho.tie.second ho.tie.bp (by
    rw [stage_border,ho.second]
    exact mt Polynomial.comp_X_add_C_eq_zero_iff.mp (pow_ne_zero _ ho.ne))).bound

theorem Physical.shift (h : Physical E F u J) (c : K) :
    Physical (shear c E) (shear c F) u J := by
  refine ⟨h.jn,?_,by rw [shear_border,shear_border];exact h.form,
    shear_grid h.ge c,shear_grid h.gf c,shear_bound h.left (by decide) c,
    shear_bound h.right (by decide) c,?_⟩
  · rw [shear,localJac_subst_y,h.equation];simp [shiftY,x,y]
  have he : wt (slope 5) (idx 5 10) = 45 := by rw [wt_dir,idx_left,idx_right];decide
  rw [← entry_face he,shear_face h.left (by decide),entry_face he]
  exact h.extra

theorem Physical.adjust (h : Physical E F u J) (r : K) :
    Physical E (F-C r*x K*E) u J := by
  refine ⟨h.jn,?_,by simp;exact h.form,h.ge,?_,h.left,?_,h.extra⟩
  · rw [← h.equation]
    simp [localJac,radial,x]
    ring
  · exact four_sub h.gf (((grid_C r 1 4).mul (grid_x K 1 4)).mul h.ge)
  exact h.right.sub ((((bound_x K (slope 5)).C_mul r).mul h.left).mono (by decide))

end J2.TwoForty.First
