module

public import J2.Split360.Nine.Marker
public import J2.Pivot.Light
public import J2.GD.Count

/-! # Exact critical products for two moving groups and a middle critical point -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial
open scoped Classical

open Pivot Pivot.Point
variable {K E : Type*} [Field K] [Field E] {P Q U V : Plane K} {a b z J : K}
    {f g : K[X]} {m n i j k l : ℕ} {h : Point K E}

theorem clean (h : Point K E) (hi : 0 < i)
    (hs : h.Separation (h.line i P) (h.line i Q) 0) :
    h.total i P Q = 1 := by
  have hu : ∀ z ∈ h.portion i P, h.ν ((h.line i Q).eval z) = 1 := by
    intro z hz
    have he := (h.line_lift Q hi).le (portion_unit hz)
    have hb := hs z (portion_unit hz)
    have ha := isRoot_of_mem_roots (Multiset.mem_of_le (h.portion_le i P) hz)
    rw [pow_zero,show (h.line i P).eval z = 0 from ha,map_zero,max_eq_right zero_le] at hb
    exact le_antisymm he hb
  rw [total,weights_const _ _ _ _ hu,one_pow]

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed E]

theorem pair_product (h : Point K E) {A B : ℤ} (hi : 0 < i)
    (he : localJac A B P Q=MvPolynomial.C J*x K^n) (hj : J ≠ 0)
    (ha : 0 < A) (hne : a ≠ b)
    (hz : ∀ z, z ≠ a → z ≠ b → (border P).eval z ≠ 0)
    (ha' : (border P).rootMultiplicity a=k) (hb' : (border P).rootMultiplicity b=l)
    (hk : 1 < k) (hl : 1 < l) (hd : (border P).natDegree=k+l) :
    h.total i P Q=h.single i P Q a*h.single i P Q b*h.r^(i*n) := by
  have hn := base_nz hd (by omega)
  let S := (base P).roots.toFinset
  let U := h.pieces (h.line i P) ((S.erase a).erase b)
  have hₐ : a ∈ S := (GD.root_mem hn).mpr (by rw [base_order ha' (by omega)];omega)
  have hᵦ : b ∈ S.erase a := Finset.mem_erase.mpr
    ⟨hne.symm,(GD.root_mem hn).mpr (by rw [base_order hb' (by omega)];omega)⟩
  have hs : h.portion i P=h.piece i P a+(h.piece i P b+U) := by
    unfold portion part pieces
    rw [← Finset.add_sum_erase _ _ hₐ,← Finset.add_sum_erase _ _ hᵦ]
    rfl
  have hc : U.card=1 := by
    have hx := h.portion_card hi hn
    rw [hs,Multiset.card_add,Multiset.card_add,h.piece_card hi hn,h.piece_card hi hn,
      base_order ha' (by omega),base_order hb' (by omega),base_degree hd] at hx
    omega
  have hh : h.weight U (fiber h.ι (h.e^i) (radial A P))=1 := by
    rw [weights_const _ _ _ (1:h.O.ValueGroup),one_pow]
    intro z hzu
    obtain ⟨_,c,hs',hz'⟩ := mem_pieces.mp hzu
    obtain ⟨hcb,hca⟩ := Finset.mem_erase.mp hs'
    apply (h.specialize (radial A P) hi).eval hz'
    simp [radial,hz c (Finset.mem_erase.mp hca).1 hcb,ha.ne']
  have ht := h.jac_weight he hj U (h.pieces_le _ _)
  rw [hh,one_mul,hc,mul_one,map_pow,← pow_mul] at ht
  rw [total,hs,weights_sum,weights_sum,← mul_assoc]
  exact congrArg (_*·) ht

end J2.Split360.Nine
