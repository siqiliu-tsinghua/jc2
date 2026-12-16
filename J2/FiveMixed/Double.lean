module

public import J2.GD.SmallVariation
public import J2.Thirteen.Amplitude
public import J2.Sixteen.Primitive

/-! # Vanishing of the third residue at the double orbit when the first row is zero -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem odd_le (hp : coeffX P 1 = 0) (hi : i = 1 ∨ i = 3) :
    (coeffX (focus 2 3 4 P) i).natDegree ≤ 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  obtain ⟨d,hd,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  rw [idx_eq_iff,wt_inward] at he
  have hh : d = idx 1 j := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  rw [hh] at hd
  exact MvPolynomial.mem_support_iff.mp hd (by
    rw [← entry,← coeffX_coeff,hp,coeff_zero])

omit [IsAlgClosed K] in
theorem odd_zero (hp : coeffX P 1 = 0) (h : Chart P Q 2 3 4 14 2)
    (t : Tie P Q 2 3 2 2 3) (hv : Value P Q 4 256 3 v) : v = 0 := by
  obtain ⟨J,hj,he⟩ := h.equation
  have hs : localJac 16 24 (focus 2 3 4 P) (focus 2 3 6 Q) = MvPolynomial.C (3*J) := by
    have hh := inward_source t.first t.second he
    norm_num at hh
    rw [map_mul]
    exact hh
  have hd : (border (focus 2 3 4 P)).natDegree = 4 :=
    h.first.column_degree t.ap t.bp t.first
  have hn : 3*J ≠ 0 := mul_ne_zero (by norm_num) hj
  obtain ⟨h₁,h₂⟩ := small_odd (by decide : 0 < 16) (by decide : 0 < 39)
    (by decide : 16+24 = 39+1) hn hs (Or.inl rfl)
    (by rw [hd]; have := odd_le hp (Or.inl rfl); omega) (by rw [hd]; decide)
  obtain ⟨h₃,h₄⟩ := small_odd (by decide : 0 < 16) (by decide : 0 < 37)
    (by decide : 16+24 = 37+3) hn hs (Or.inr ⟨rfl,h₁,h₂⟩)
    (by rw [hd]; have := odd_le hp (Or.inr rfl); omega) (by rw [hd]; decide)
  have hh : AtIndex (focus 2 3 4 P) (focus 2 3 6 Q) 4 32 3 v :=
    hv.next (by decide) t.ap t.bp t.first t.second rfl (by decide)
  have ha := hh.third (by decide) (by decide) hd h₁ h₂
  exact ha.unique (Amplitude.small (by
    rw [h₃,h₄,mul_zero,zero_mul,sub_zero,natDegree_zero,natDegree_pow,hd]
    decide))

theorem double_zero (hp : coeffX P 1 = 0) (h : Chart P Q 2 3 4 14 2)
    (hv : Value P Q 4 256 3 v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  exact odd_zero hp h t hv

end J2.FiveMixed
