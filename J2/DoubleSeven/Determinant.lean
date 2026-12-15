module

public import J2.DoubleSeven.Surfaces

/-! # A necessary determinant equation at the two angular values -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

variable {K : Type*} [Field K]
    {r s u v x y h k A l e w₀ w₁ q t n : K}

def system (r s u v h k : K) : Frame K :=
  ⟨r,s,u,v,h,k,h⁻¹,(11*r-21)⁻¹,(11*u-21)⁻¹⟩

theorem Linked.values (g : Linked h r u x y e l t k A n) (c : Coupled h r s u v x y l q t w₀ w₁)
    (hh : h ≠ 0) (hr : 11*r-21 ≠ 0) (hu : 11*u-21 ≠ 0) :
    let f := system r s u v h k
    f.low A l = 0 ∧ f.high A l = 0 ∧ f.skew A l = 0 ∧ f.q₀ A l = q ∧ f.t A l = t := by
  let p := system r s u v h k
  have hx : p.x A = x := by
    change h⁻¹*(A-adjust h r u) = x
    rw [g.left,add_sub_cancel_right,inv_mul_cancel_left₀ hh]
  have hy : p.y A = y := by
    change k*A-adjust h r u = y
    rw [g.right,add_sub_cancel_right]
  have hz : p.z₀ A = start₀ h r u x := by rw [Frame.z₀,hx]; rfl
  have hz' : p.z₁ A = start₁ h r u y := by
    rw [Frame.z₁,hy,start₁,div_eq_inv_mul,← inv_pow]; rfl
  have hw : p.w₀ A = w₀ := by
    rw [Frame.w₀,hz]
    change (11*r-21)⁻¹*(start₀ h r u x+5*r-9) = _
    rw [← c.first,inv_mul_cancel_left₀ hr]
  have hw' : p.w₁ A = w₁ := by
    rw [Frame.w₁,hz']
    change (11*u-21)⁻¹*(start₁ h r u y+5*u-9) = _
    rw [← c.other,inv_mul_cancel_left₀ hu]
  have hq : p.q₀ A l = q := by
    rw [Frame.q₀,hz,hw]
    exact c.left.symm
  have ht : p.t A l = t := by
    rw [Frame.t,Frame.q₁,hz',hw',hq]
    change tilt₁ h r s u v y l w₁-q = t
    rw [← c.right,add_sub_cancel_left]
  change p.low A l = 0 ∧ p.high A l = 0 ∧ p.skew A l = 0 ∧ p.q₀ A l = q ∧ p.t A l = t
  refine ⟨?_,?_,?_,hq,ht⟩
  · rw [Frame.low,hz,hw,hx,hy,hq,ht]
    have he := c.low
    rw [bend₀,div_eq_inv_mul] at he
    exact he
  · rw [Frame.high,hz',hw',hx,hy,hq,ht]
    have he := c.high
    rw [bend₁,div_eq_inv_mul,div_eq_inv_mul,div_eq_inv_mul,div_eq_inv_mul,div_eq_inv_mul,
      ← inv_pow,← inv_pow,show h⁻¹*(2*(y+l)) = 2*h⁻¹*(y+l) by ring] at he
    exact he
  · rw [Frame.skew,ht]
    exact g.skew

theorem Linked.test (g : Linked h r u x y e l t k A n) (c : Coupled h r s u v x y l q t w₀ w₁)
    (hh : h ≠ 0) (hr : 11*r-21 ≠ 0) (hu : 11*u-21 ≠ 0) :
    (system r s u v h k).test = 0 := by
  obtain ⟨h₀,h₁,h₂,_⟩ := g.values c hh hr hu
  exact Frame.vanishes _ h₀ h₁ h₂

end Extra

end J2.DoubleSeven
