module

public import J2.Split360.Nine.Width
public import J2.Pivot.Reverse
public import J2.Split360.Nine.Change

/-! # The reverse chart of width six and its constant Jacobian order -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}
variable {p : K[X]}

def last (p : K[X]) (n : ℕ) (P : Plane K) :=
  reindex (inward 6 1) (-(n:ℤ)) 1 (translateY p (atInfinity n P))

theorem last_degree (hp : Bound (dir 1 1) P ↑(6*k:ℕ))
    (hy : Bound (axis 1) P ↑k) (hs : slice P k ≠ 0) (hd : (slice P k).natDegree+k=6*k)
    (hw : Light.Deep 6 (6*k) (translateY p (atInfinity (6*k) P))) :
    (border (last p (6*k) P)).natDegree=k := by
  have ht : (slice (translateY p (atInfinity (6*k) P)) k).eval 0 ≠ 0 := by
    rw [atInfinity,(reindex_y (w := dir 1 1) _ hy).translateY_top]
    exact hp.dir_top (i := (slice P k).natDegree) (by decide) (by omega)
      (by rw [Polynomial.coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hs)
  have hu := hw.starts (by decide) ht
  rw [last,Nat.cast_mul]
  exact hu.column_degree (by decide) (by decide) (by rw [← Nat.cast_mul]; exact hw)

theorem last_bound (p : K[X]) (n : ℕ) (hy : Bound (axis 1) P ↑k) :
    Bound (axis 1) (last p n P) ↑k := by
  apply reindex_y
  apply Bound.translateY
  exact reindex_y _ hy

theorem last_jac (hk : Keller P Q)
    (hp : Bound (dir 1 1) P ↑(216:ℕ)) (hq : Bound (dir 1 1) Q ↑(360:ℕ))
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P)))
    (hu : Light.Deep 6 360 (translateY p (atInfinity 360 Q))) :
    ∃ J : K, J ≠ 0 ∧ jac (last p 216 P) (last p 360 Q)=MvPolynomial.C J*x K^3 := by
  obtain ⟨J,hJ,hj⟩ := hk
  have hm : mixed 1 (-1) = dir 1 1 := by funext i;fin_cases i <;> rfl
  rw [← hm] at hp hq
  have hz := column_source hp hq hj
  rw [Int.cast_neg,Int.cast_one,neg_neg,one_mul,hm] at hz
  have hz' : localJac 216 360 (atInfinity 216 P) (atInfinity 360 Q) =
      MvPolynomial.C J*x K^574 := hz
  have hv : localJac 216 360 (translateY p (atInfinity 216 P))
      (translateY p (atInfinity 360 Q)) = MvPolynomial.C J*x K^574 := by
    rw [translateY,localJac_subst_y,hz']
    simp [along_dy,y]
  refine ⟨-J,neg_ne_zero.mpr hJ,Pivot.ordinary (n:=3) ?_⟩
  have hy := inward_source ht hu hv
  norm_num at hy
  exact hy

private theorem together {u v c s t d : E} {A B D : E[X]}
    (h : Scaled u v c A B) (g : Scaled s t d B D) :
    Scaled (u*s) (u*t+v) (c*d) A D := by
  have ht : affine (u*s) (u*t+v) = (affine u v).comp (affine s t) := by
    simp [affine,mul_comp,add_comp]; ring
  rw [Scaled,ht,← comp_assoc,h,mul_comp,C_comp,g,map_mul,mul_assoc]

theorem back (h : Point K E) (hp : Bound (dir 1 1) P ↑n)
    (ht : Light.Deep 6 n (translateY p (atInfinity n P))) :
    Scaled (h.e^5) (h.e⁻¹*p.eval₂ h.ι h.e) (h.e^5)⁻¹
      (h.crit (h.e^1)⁻¹ P) (h.crit h.e (last p n P)) := by
  have hd : Bound (inward ↑(6:ℕ) ↑(1:ℕ)) (center 0 (translateY p (atInfinity n P))) (-(n:ℤ)) :=
    by simpa [center,Light.Deep] using ht
  have hc := move_scaled h.ι h.e hd
  simp only [move,center,map_zero,add_zero,subst_id,pow_one] at hc
  have ha := fiber_arc h.ι h.e (atInfinity n P) p
  change Scaled 1 _ 1 _ (fiber _ _ (translateY p (atInfinity n P))) at ha
  have he := retreat_scaled (a:=1) (b:=1) h.ι h.en hp
  have hf := together he (together ha hc)
  rw [one_mul,mul_zero,zero_add,one_mul,pow_one,add_zero,
    inv_mul_cancel₀ (pow_ne_zero _ h.en),
    show h.e⁻¹*h.e^6=h.e^5 from by rw [pow_succ',inv_mul_cancel_left₀ h.en]] at hf
  rw [pow_one]
  exact hf.deriv (pow_ne_zero _ h.en) (mul_inv_cancel₀ (pow_ne_zero _ h.en)).symm

end J2.Split360.Nine
