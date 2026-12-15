module

public import J2.DoubleSeven.Reduction

/-! # Forcing identical marks by reducing the angular determinant -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

variable {K : Type*} [Field K] {B : ValuationSubring K} {i j : Fin 5}
    {p ν p' ν' h r s u v k x y w₀ w₁ A t e l q n : K}
    {r' s' u' v' h' k' : ResidueField B}

variable [CharP (ResidueField B) 5189]
    (g : Chosen B i p ν r s) (f : Chosen B j p' ν' u v)
    (ht : (ν/p^5)*h^3 = -(ν'/p'^5))
include g f ht

theorem Chosen.separate : h ≠ 1 := by
  intro he
  rw [he,one_pow,mul_one] at ht
  exact (transition i j).1 (g.invariant.unique (ht.symm ▸ f.invariant.neg))

theorem Chosen.residue :
    ∃ z : ResidueField B, Red B h z ∧ z ≠ 0 ∧ z^3 = ratio i j 1^3 := by
  have hr := (matched (K := ResidueField B) i).2.2.1
  obtain ⟨z,hz,he⟩ := (f.invariant.neg.solve g.invariant hr ht (transition i j).2.1).root
    (by decide)
  have hd := left_ne_zero_of_mul_eq_one (transition (K := ResidueField B) i j).2.2.1
  refine ⟨z,hz,?_,he⟩
  intro h₀
  exact pow_ne_zero 3 hd (by rw [← he,h₀,zero_pow (by decide : 3 ≠ 0)])

theorem Linked.align (d : Linked h r u x y e l t k A n) (w : Coupled h r s u v x y l q t w₀ w₁) :
    i = j ∧ Red B h (-1) := by
  obtain ⟨z,hz,hn,he⟩ := g.residue f ht
  have hf := (f.first.sub (.one B))
  have hg := (g.first.sub (.one B))
  have he' : (((seed i).r:ResidueField B)-1)*(z*scale i j false (ResidueField B))^2 =
      z^2*((seed j).r-1) := by
    rw [mul_pow,mul_left_comm,(transition i j).2.2.2]
  obtain ⟨b,hb,hk⟩ := (((hz.pow 2).mul hf).solve hg (matched i).2.1
    ((mul_comm ..).trans d.ratio) he').root (by decide)
  have ho := d.test w (hz.ne hn) ((red_den g.first).ne g.den) ((red_den f.first).ne f.den)
  have hs := system_red g.first g.second f.first f.second hz hb hn g.den f.den
  obtain ⟨eq,rfl⟩ := classify he hk (hs.of_eq_zero ho)
  exact ⟨eq,hz⟩

end Extra

end J2.DoubleSeven
