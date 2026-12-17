module

public import J2.TripleSeven.Ordinary
public import J2.TripleSeven.Even

/-! # The exceptional face and the whole conjugate-triples case in degree 392 -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {c d t D E J z : K}

theorem Even.impossible (g : MonicPair 5 14 P Q c d t D E J)
    (hf : Fixed 5 14 P Q) (h₀ : entry P 0 3 = 0) (h₁ : entry P 0 1 = 5) : False := by
  have hv := g.five
  rw [h₀,h₁] at hv
  obtain ⟨hu,hv,hw,hl,hm,hn,hj⟩ := hv.even
  apply g.en
  apply vanishes (P := P) (Q := Q) (c := c) (d := d) (t := t) (D := D)
  refine ⟨?_,hf,?_,?_,⟨.inl 4,g.en⟩⟩
  · rw [show (even.j:K) = J by norm_num [even,hj]]
    exact g.toTable
  · intro i hi
    change i < 6 at hi
    interval_cases i <;> norm_num [even,h₀,h₁,g.p] <;> exact g.left.blank (by decide)
  · intro i hi
    change i < 15 at hi
    interval_cases i <;> norm_num [even,hu,hv,hw,hl,hm,hn,g.q] <;> exact g.right.blank (by decide)

variable [IsAlgClosed K]

theorem Actual.large (g : Actual 5 14 P Q c d t D E J) : False := by
  obtain ⟨P,Q,J,h⟩ := g.monic
  by_cases h₀ : entry P 0 3 = 0
  · have hb : entry P 0 1 ≠ 0 := by
      intro hb
      have hj := h.five.e8
      rw [hb] at hj
      simp [h.jn] at hj
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (entry P 0 1/5) (by decide : 0 < 4)
    have hv' : v ≠ 0 := by
      intro h
      exact div_ne_zero hb (by norm_num : (5:K) ≠ 0) (by simpa [h] using hv.symm)
    obtain ⟨_,_,_,_,_,_,w⟩ := h.scale hv'
    obtain ⟨U,V,u,f,hp,_⟩ := w.fix
    apply Even.impossible u f
    · rw [hp,entry_dilate,h₀,mul_zero]
    · rw [hp,entry_dilate,one_pow,one_mul,pow_one,
        inv_mul_eq_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 5 hv')]
      linear_combination -5*v*hv
  obtain ⟨_,_,_,_,_,_,_,_,w,f,hp⟩ := h.ordinary h₀
  exact Large.ordinary w f hp

theorem at392 (g : Branch P Q H z 28 5 14 21 7 7 2 7 5 3) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := input (.inr ⟨rfl,rfl⟩) g
  obtain ⟨_,_,_,_,_,_,_,_,w⟩ := h.actual
  exact w.large

end J2.TripleSeven
