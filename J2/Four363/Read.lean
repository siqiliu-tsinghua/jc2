module

public import J2.Four363.Angle
public import J2.Residue.UnitLeading
public import J2.RatioMoment.Heavy
public import J2.Poles.Three

/-! # The local contribution of a test with a double zero -/

@[expose] public section
noncomputable section
namespace J2.Four363
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}

theorem scaled (h : EndForm 3 11 4 11 A B u (11*J)) (hn : J ≠ 0) (hw : w ≠ 0)
    (hd : T.degree < 36) (hr : T.coeff 35 = v*(A^3).coeff 36)
    (ht : A^3 ∣ C w*(X^2*B)-T) : 55*v^5*u^4 = -16*J*w^5 := by
  have he : A^3 ∣ X^2*B-T*C w⁻¹ := by
    convert dvd_mul_of_dvd_left ht (C w⁻¹) using 1
    rw [sub_mul,mul_right_comm (C w),← map_mul,mul_inv_cancel₀ hw,map_one,one_mul]
  have hh := angle h hn (v := v*w⁻¹) (by rwa [degree_mul_C (inv_ne_zero hw)])
    (by rw [coeff_mul_C,hr];ring) he
  field_simp at hh
  linear_combination hh

variable [IsAlgClosed K]

theorem read (h : Face 3 11 3 2 9 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hf : f = (X-C z)^4*F) (hg : g.eval z ≠ 0)
    (hv : Value (center z (P^3)) (center z (vertical ((X-C z)^2*g)*Q)) 36 128 8 v) :
    55*v^5*(F.eval z)^4 = -16*J*(g.eval z)^5 := by
  have hs := h.chart hz (by decide)
  obtain ⟨U,V,path,h',t⟩ :=
    hs.forced (by decide +kernel) (by decide : Nat.Coprime 8 11) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hs (by decide)
  have ha := t.endForm h' path h.first h.second (h.centered z) hf
    (d := 1) rfl (by decide) rfl
  simp only [Nat.cast_one,div_one,Nat.cast_ofNat] at ha
  have ht : center z (vertical (X-C z)) = y K := by simp [center]
  rw [map_pow,map_mul,map_mul (vertical : K[X] →ₐ[K] Plane K),map_pow (vertical : K[X] →ₐ[K] Plane K),map_mul,
    map_pow,ht] at hv
  have hG : Bound (inward 8 11) (center z (vertical g)) (-((↑(8:ℕ):ℤ)*↑(0:ℕ))) := by
    simpa using nonpos (center z (vertical g)) 8 11
  obtain ⟨hy,he⟩ := MomentOrder.y_lead K 8 11 2
  obtain ⟨hl,hL⟩ := hy.initial_mul hG
  obtain ⟨hq,hQ⟩ := hl.initial_mul t.second
  obtain ⟨T,hT,hr,hd⟩ := hv.leading (by decide) t.ap t.bp (t.first.inward_power 3)
    hq rfl (by decide) (by rw [t.first.initial_power,natDegree_pow,ha.da])
  rw [t.first.initial_power] at hr hd
  rw [hQ,hL,he,initial_unit _ t.ap t.bp,border_vertical,mul_comm (X^2),mul_assoc] at hd
  exact scaled ha h.jn hg hT hr hd

end J2.Four363
