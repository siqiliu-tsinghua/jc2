module

public import J2.Hankel.Cross
public import J2.Residue.Unpad

/-! # Transformation law of the two by two residue determinant -/

@[expose] public section
noncomputable section
namespace J2.Hankel
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T U V Z : Plane K}
    {i j k m n N E F a b l : ℕ} {c : ℤ} {z : K}
    {f g h p q r u v w : K[X]}

/-- Both powers of the centered coordinate are removed after the change
of variables. Their contribution to the determinant is exactly 2a. -/
theorem Triple.zoom (t : Triple P Q B m N f g h) (hm : 0 < m)
    (he : border B = X^m) (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*m))) (hl : a*m+(2*a+n) ≤ b*N) :
    ∃ f' g' h', Triple (reindex (inward a b) (-((a:ℤ)*m)) 1 P) (Residue.zoom a b Q)
      (reindex (inward a b) (-((a:ℤ)*m)) 1 B) m n f' g' h' ∧
      X^(2*(a*(m-1)))*expand K b (det f g h) = X^(2*a)*det f' g' h' := by
  obtain ⟨⟨R,tr,rfl⟩,⟨S,ts,rfl⟩,⟨T,tt,rfl⟩⟩ := t
  have r := tr.zoom hm he ha hb hw (l := n) (by omega)
  have s := ts.zoom hm he ha hb hw (l := a+n) (by omega)
  have u := tt.zoom hm he ha hb hw hl
  have h₁ : Residue.zoom a b (y K*Q) = x K^a*(y K*Residue.zoom a b Q) := by
    rw [map_mul,show Residue.zoom a b (y K) = x K^a*y K from subst_y ..,mul_assoc]
  have h₂ : Residue.zoom a b (y K*(y K*Q)) =
      x K^(2*a)*(y K*(y K*Residue.zoom a b Q)) := by
    rw [map_mul,h₁,show Residue.zoom a b (y K) = x K^a*y K from subst_y ..,two_mul,pow_add]
    ring
  rw [h₁] at s
  rw [h₂] at u
  obtain ⟨V,v,hv⟩ := s.unpad
  obtain ⟨W,w,hw'⟩ := u.unpad
  refine ⟨_,_,_,⟨⟨_,r,rfl⟩,⟨_,v,rfl⟩,⟨_,w,rfl⟩⟩,?_⟩
  calc
    _ = det (slice (Residue.zoom a b R) (m-1)) (slice (Residue.zoom a b S) (m-1))
          (slice (Residue.zoom a b T) (m-1)) := by
        rw [det,det,map_sub,map_mul,map_mul,slice_zoom,slice_zoom,slice_zoom,two_mul,pow_add]
        ring
    _ = _ := by
        rw [hv,hw',slice_x_pow_mul,slice_x_pow_mul,det,det,two_mul,pow_add]
        ring

theorem zoom_index (hb : 0 < b)
    (hd : X^(2*(a*(m-1)))*expand K b f = X^(2*a)*g) (hn : f.coeff i ≠ 0) :
    ∃ j, b*i+2*(a*(m-1)) = j+2*a ∧ g.coeff j ≠ 0 := by
  have he : (X^(2*a)*g).coeff (b*i+2*(a*(m-1))) ≠ 0 := by
    rw [← hd,coeff_X_pow_mul,mul_comm b,coeff_expand_mul hb]
    exact hn
  have ht : 2*a ≤ b*i+2*(a*(m-1)) := le_of_not_gt fun h =>
    he (X_pow_dvd_iff.mp (dvd_mul_right (X^(2*a)) g) _ h)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' ht
  rw [hj,coeff_X_pow_mul] at he
  exact ⟨j,hj,he⟩

theorem zoom_precision (hb : 0 < b) (hl : a*m ≤ b*E) (hi : i+4*E < N)
    (hj : b*i+2*(a*(m-1)) = j+2*a) :
    j+4*(b*E-a*m) < b*N-a*m-2*a := by
  have ht := Nat.mul_lt_mul_of_pos_left hi hb
  rw [mul_add,mul_left_comm b 4] at ht
  rw [Nat.mul_sub] at hj
  omega

theorem zoom_bound (hm : 0 < m) (hb : 0 < b) (hl : a*m ≤ b*E)
    (hh : (2*(E:ℤ)+i-2*F)*m < 4*E) (hj : b*i+2*(a*(m-1)) = j+2*a) :
    (2*(↑(b*E-a*m:ℕ):ℤ)+j-2*↑(b*F:ℕ))*m < 4*↑(b*E-a*m:ℕ) := by
  have hj' : (b:ℤ)*i+2*(a*(m-1:ℤ)) = j+2*a := by
    have he : (b:ℤ)*i+2*(a*↑(m-1:ℕ)) = j+2*a := by exact_mod_cast hj
    simpa only [Nat.cast_sub hm,Nat.cast_one] using he
  rw [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  linear_combination (b:ℤ)*hh - (m:ℤ)*hj'

end J2.Hankel
