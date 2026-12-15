module

public import J2.Variation.Field
public import J2.Local.Grid

/-! # Transport of the fourth-order gap to a degree bound on the horizontal field -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}

open OuterFour

theorem grid_diff {b : ℤ} (h : Grid P 1 3 b) : Grid (diff P) 1 3 b := by
  intro t ht
  apply h
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  have he := diff_coeff P (t 0)
  have hh := congrArg (fun p : K[X] => p.coeff (t 1)) he
  rw [← C_eq_natCast,coeff_C_mul,coeffX_coeff,coeffX_coeff,entry,entry,idx_eta,hz,mul_zero] at hh
  exact MvPolynomial.mem_support_iff.mp ht hh

theorem grid_sub {b : ℤ} (hp : Grid P 1 3 b) (hq : Grid Q 1 3 b) : Grid (P-Q) 1 3 b := by
  intro t ht
  by_cases hn : t ∈ P.support
  · exact hp t hn
  apply hq
  rw [MvPolynomial.mem_support_iff] at *
  rw [MvPolynomial.coeff_sub,not_ne_iff.mp hn,zero_sub,neg_ne_zero] at ht
  exact ht

theorem grid_horiz (hp : Grid P 1 3 (-12)) (hq : Grid Q 1 3 (-16)) (J : K) :
    Grid (horizontal J P Q) 1 3 (-28) := by
  rw [horizontal,← map_ofNat (MvPolynomial.C : K →+* Plane K),
    ← map_ofNat (MvPolynomial.C : K →+* Plane K)]
  exact (grid_C _ _ _).mul (grid_sub (((grid_C _ _ _).mul hp).mul (grid_diff hq))
    (((grid_C _ _ _).mul (grid_diff hp)).mul hq))

theorem angle_grid (h : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*m))) :
    Grid (angle P m) 1 3 (-((m:ℤ))) := by
  simpa only [angle,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,Nat.cast_one,
    Nat.mul_zero,mul_zero,zero_sub,mul_one,one_mul] using! (grid_one P).zero_child h

theorem angle_width (h : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*m)))
    (hd : x K^n ∣ P) :
    Bound width (angle P m) ((m:ℤ)-3*n) := by
  intro t ht
  have hv := MvPolynomial.mem_support_iff.mp ht
  rw [width,wt_dir]
  by_contra! hh
  apply hv
  rw [← idx_eta t,← entry]
  apply h.focus_zero hd
  omega

structure Data (U D B : Plane K) : Prop extends FieldEq U D B where
  deg : (border U).natDegree = 12
  low : Bound width U 12
  bound : Bound width D 16
  grid : Grid D 1 3 (-28)

theorem contact (hp : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) P (-((↑(1:ℕ):ℤ)*↑(12:ℕ))))
    (hq : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) Q (-((↑(1:ℕ):ℤ)*↑(16:ℕ))))
    (sp : Starts P 12) (sq : Starts Q 16)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) (hn : (3:K)*J ≠ 0)
    (he : x K^4 ∣ Q^3-P^4) :
    ∃ D B, Data (angle P 12) D B := by
  have hu : Bound width (angle P 12) 12 := angle_width hp (n := 0) (by simp)
  have hq' : Bound width (angle Q 16) 16 := angle_width hq (n := 0) (by simp)
  have hv : Top width (angle Q 16) 16 := by
    apply top_of_mem hq' (m := idx 0 16) _ (by simp [width,wt_dir])
    rw [MvPolynomial.mem_support_iff,← border_coeff]
    have ht := ne_zero_of_natDegree_gt
      ((sq.column_degree (by decide) (by decide) hq).trans_gt (by decide : 0 < 16))
    have hl := leadingCoeff_ne_zero.mpr ht
    rw [← coeff_natDegree,sq.column_degree (by decide) (by decide) hq] at hl
    exact hl
  have hh : Bound width (angle Q 16^3-angle P 12^4) 36 := by
    have hb : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (Q^3-P^4) (-((↑(1:ℕ):ℤ)*↑(48:ℕ))) :=
      (hq.pow 3).sub (hp.pow 4)
    have ht := angle_width hb he
    have hx : angle (Q^3-P^4) 48 = angle Q 16^3-angle P 12^4 := by
      rw [show angle (Q^3-P^4) 48 = focus 1 3 48 (Q^3)-focus 1 3 48 (P^4)
        from map_sub (reindex _ _ _) _ _,hq.focus_power 3,hp.focus_power 4]
    rw [hx] at ht
    exact ht
  have hs := inward_source hp hq hj
  norm_num at hs
  have hs' : localJac 6 8 (angle P 12) (angle Q 16) = MvPolynomial.C (3*J) := by rw [map_mul]; exact hs
  exact ⟨_,_,field hs' hn,sp.column_degree (by decide) (by decide) hp,hu,
    horizontal_bound _ hu hv hh,grid_horiz (angle_grid hp) (angle_grid hq) _⟩

theorem at_center [CharZero K] (t : Tie (center z P) (center z Q) 3 4 4 1 3)
    (sp : Starts (center z P) 12) (sq : Starts (center z Q) 16)
    (hp : border P = f^3) (hq : border Q = f^4)
    (hs : f.rootMultiplicity a = 1) (hd : 0 < f.natDegree)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) (hn : J ≠ 0) :
    ∃ D B, Data (angle (center z P) 12) D B := by
  obtain ⟨c,hc⟩ := remove hp hq hs hd hj
  have hv : center z (adjust c P Q) = adjust c (center z P) (center z Q) := by
    simp [adjust,center]
  have hs' : Starts (adjust c (center z P) (center z Q)) 16 := by
    have hh : border (adjust c (center z P) (center z Q)) = border (center z Q) := by
      simp [adjust]
    exact ⟨hh.trans_ne sq.ne,by rw [hh,sq.ord]⟩
  have hb : Bound (inward ↑(1:ℕ) ↑(3:ℕ)) (adjust c (center z P) (center z Q))
      (-((↑(1:ℕ):ℤ)*↑(16:ℕ))) := by
    apply t.second.sub
    exact ((((bound_x _ _).pow 2).mul t.first).C_mul c).mono (by decide)
  apply contact t.first hb sp hs' _ (mul_ne_zero (by norm_num : (3:K) ≠ 0) hn)
  · rw [← hv]
    simpa only [map_pow,map_sub,center,subst_x] using map_dvd (center z) hc
  rw [adjust_jac,center,localJac_subst_y,hj]
  simp [y]

end J2.Variation
