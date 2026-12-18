module

public import J2.Twelve375.Scene
public import J2.Local.Improve

/-! # Removing the first outer translation and the redundant sixth power of the parameter -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d p : K}

theorem Sheet.moved (h : Sheet P k p) (b : K) : Sheet (tilt b P) k p := by
  refine ⟨h.toPlate.translate (((bound_x K _).pow 1).C_mul b |>.mono (by decide))
    (((bound_x K _).pow 1).C_mul b |>.mono (by decide)),h.low.tilt (by decide) b,?_⟩
  rw [entry,← border_coeff,border_tilt,border_coeff]
  exact h.lead

theorem Sheet.original (h : Sheet P k p) (he : 3*i+2*j = 4*k) (b : K) :
    entry (tilt b P) i j = entry P i j := by
  have hw : wt (inward 2 3) (idx i j) = -↑(4*k:ℕ) := by rw [wt_inward,idx_left,idx_right]; omega
  have hu := bound_x K (inward 2 3)
  have hv := hu.C_mul b
  rw [← entry_face hw,← entry_face (P := P) hw,tilt,shiftY,pow_one,
    h.low.face_subst hu ((bound_y K _).add (hv.mono (by decide))),map_add,
    hv.face_zero (by decide),add_zero,show
      face (inward 2 3) (inward 2 3 0) (x K) = x K from
      (isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,show
      face (inward 2 3) (inward 2 3 1) (y K) = y K from
      (isWeightedHomogeneous_X K _ 1).weightedHomogeneousComponent_same,subst_id]

theorem tilt_first (P : Plane K) (b : K) :
    entry (tilt b P) 1 5 = entry P 1 5 + b*entry P 0 6*6 := by
  have he : pderiv 0 (tilt b P) = tilt b (pderiv 0 P)+C b*tilt b (pderiv 1 P) := by
    rw [tilt,pderiv_subst]
    simp [shiftY,x,y,mul_comm]
  have hh := congrArg (fun S => entry S 0 5) he
  rw [entry_dx,entry_add,entry_scale] at hh
  have h₀ (F : Plane K) : entry (tilt b F) 0 5 = entry F 0 5 := by
    rw [entry,← border_coeff,border_tilt,border_coeff,entry]
  rw [h₀,h₀,entry_dx,entry_dy] at hh
  norm_num at hh
  linear_combination hh

theorem Scene.move (h : Scene P Q t 0 J) (b : K) : Scene (tilt (-b) P) (tilt (-b) Q) t b J := by
  refine ⟨h.left.moved _,h.right.moved _,h.nz,?_⟩
  rw [tilt,localJac_subst_y,h.eqn]
  have he : subst (x K) (shiftY 1 (-b)) (line 0) = line b := by simp [line,shiftY]; ring
  have hs : subst (x K) (shiftY 1 (-b)) (t.shape (x K) (line 0)) = t.shape (x K) (line b) := by
    simp only [Jet.shape,map_mul (subst _ _),map_pow (subst _ _),map_add,he,subst_x,subst_C]
  rw [map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,hs]
  simp [shiftY,x,y]

def shear (P Q : Plane K) := Q-C (entry Q 6 6)*(x K^6*P)

theorem Scene.sheared (h : Scene P Q t d J) : Scene P (shear P Q) t d J ∧ entry (shear P Q) 6 6 = 0 := by
  have hh := (((bound_x K (dir 1 2)).pow 6).mul h.left.high).C_mul (entry Q 6 6)
  have hl := (((bound_x K (inward 2 3)).pow 6).mul h.left.low).C_mul (entry Q 6 6)
  have he := (((bound_x K ordinary).pow 6).mul h.left.total).C_mul (entry Q 6 6)
  refine ⟨⟨h.left,⟨⟨h.right.total.sub he,h.right.high.sub (hh.mono (by decide)),?_,?_⟩,
    h.right.low.sub (hl.mono (by decide)),?_⟩,h.nz,?_⟩,?_⟩
  · rw [shear,edgeValue,map_sub,hh.face_zero (by decide),sub_zero]
    exact h.right.edge
  · intro he'
    have hw : wt (dir 1 2) (idx (2*5) 5) = ↑(4*5:ℕ) := by rw [wt_dir,idx_left,idx_right]; decide
    rw [shear,← entry_face hw,map_sub,hh.face_zero (by decide),sub_zero,entry_face hw]
    exact h.right.central he'
  · rw [shear,entry_sub,entry_scale,entry_x_pow_mul (by decide),mul_zero,sub_zero]
    exact h.right.lead
  · rw [shear,localJac_sub,h.eqn,localJac_C_mul,show
      localJac 9 15 P (x K^6*P) = x K^6*localJac 9 9 P P from
        localJac_pad (by decide : (9:ℤ) ≤ 15) 9 P P,show localJac 9 9 P P = 0 by
        unfold localJac;ring,mul_zero,mul_zero,sub_zero]
  rw [shear,entry_sub,entry_scale,show entry (x K^6*P) 6 6 = entry P 0 6 from entry_pad _ 0 6 6,
    show entry P 0 6 = 1 from h.left.lead,mul_one,sub_self]

structure Tidy (P Q : Plane K) (t : Jet K) (d J : K) : Prop extends Scene P Q t d J where
  main : entry P 2 3 = 1
  first : entry P 1 5 = 0
  sixth : entry Q 6 6 = 0

theorem Scene.tidy [CharZero K] (h : Scene P Q t 0 J) (hp : entry P 2 3 = 1) :
    ∃ U V d, Tidy U V t d J := by
  let b := entry P 1 5/6
  obtain ⟨hs,hq⟩ := (h.move b).sheared
  refine ⟨_,_,_,hs,(h.left.original (by decide) (-b)).trans hp,?_,hq⟩
  rw [tilt_first,show entry P 0 6 = 1 from h.left.lead]
  dsimp [b]; ring

end J2.Twelve375
