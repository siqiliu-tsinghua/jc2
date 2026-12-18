module

public import J2.Seven348.Triple.Affine

/-! # Transport under a common affine change of the three pole positions -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

theorem change_velocity (hz : a*y+b = z) (T : K[X]) (c g d : K) :
    velocity (affineRow a b c T) y (a*g) d = c*a*velocity T z g d := by
  rw [velocity,velocity,change_first hz,change_value hz]; ring

theorem change_bend (hz : a*y+b = z) (T : K[X]) (c g h d e : K) :
    bend (affineRow a b c T) y (a*g) (a^2*h) d e = c*a^2*bend T z g h d e := by
  rw [bend,bend,change_tay hz,change_first hz,change_value hz]; ring

theorem Dynamics.affine (f : Dynamics M D B z g h k u w i j) (hz : a*y+b = z) (c : K) :
    Dynamics (affineRow a b c M) (affineRow a b c D) (affineRow a b c B)
      y (a*g) (a^2*h) (c*k) (a*u) (a*w) (a^2*i) (a^2*j) := by
  constructor
  · rw [change_velocity hz,change_value hz]
    linear_combination c*a*f.g₀
  · rw [change_velocity hz,change_value hz,change_value hz]
    linear_combination c*a*f.g₁
  · rw [change_velocity hz,change_value hz]
    linear_combination c*a*f.g₅
  · rw [change_bend hz,change_velocity hz,change_value hz]
    linear_combination c*a^2*f.h₀
  · rw [change_bend hz,change_velocity hz,change_velocity hz,change_value hz,change_value hz]
    linear_combination c*a^2*f.h₁
  rw [change_bend hz,change_velocity hz,change_value hz]
  linear_combination c*a^2*f.h₅

theorem Window.affine (p : Window z T ε g h) (ha : a ≠ 0) (hz : a*y+b = z) :
    Window y (affineRow a b (a^3)⁻¹ T) (a*(a^3)⁻¹*ε) (a*g) (a^2*h) := by
  have hh := inv_ne_zero (pow_ne_zero 3 ha)
  refine ⟨by rw [change_value hz,p.root,mul_zero],by rw [change_first hz,p.simple],
    mul_ne_zero (mul_ne_zero ha hh) p.unit,?_,?_,change_monic ha p.cubic p.degree,
    (change_degree ha hh _ _).trans p.degree⟩
  · rw [change_tay hz,p.slope]; ring
  field_simp
  exact p.last

theorem Three.affine (p : Three T) (ha : a ≠ 0) (b c : K) :
    Three (affineRow a b c T) := by
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hz⟩ := p.roots
  let f := fun z : K => (z-b)/a
  have he (z : K) : a*f z+b = z := by unfold f; field_simp; ring
  have hf : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse (fun y => a*y+b) f from he)
  refine ⟨f p,f q,f r,hf.ne hp,hf.ne hq,hf.ne hr,?_,?_,?_⟩
  · rw [change_value (he p),hx,mul_zero]
  · rw [change_value (he q),hy,mul_zero]
  rw [change_value (he r),hz,mul_zero]

theorem Record.affine (f : Record T M D B c z) (ha : a ≠ 0) (hz : a*y+b = z)
    (ht : M.coeff 2-T.coeff 2 = a)
    (hm : (affineRow a b (a^3)⁻¹ M).coeff 2-(affineRow a b (a^3)⁻¹ T).coeff 2 = 1) :
    Record (affineRow a b (a^3)⁻¹ T) (affineRow a b (a^3)⁻¹ M)
      (affineRow a b (a^3)⁻¹ D) (affineRow a b (a^3)⁻¹ B) c y := by
  obtain ⟨ε,g,h,p,u,w,i,j,t⟩ := f.shape
  refine ⟨by rw [change_value hz]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ ha)) f.unit,
    ?_,?_,?_,_,_,_,p.affine ha hz,a*u,a*w,a^2*i,a^2*j,?_⟩
  · rw [hm,one_pow,change_first hz,change_value hz]
    have he := f.balance
    rw [ht] at he
    field_simp
    exact he
  · rw [change_value hz,change_value hz,f.first]; ring
  · rw [change_value hz,change_value hz,f.fifth]; ring
  rw [change_value hz]
  exact t.affine hz _

end J2.Seven348.Triple
