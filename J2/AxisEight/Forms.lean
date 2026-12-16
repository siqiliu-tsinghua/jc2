module

public import J2.AxisEight.Jets

/-! # The quadratic and cubic initial forms in translated coordinates -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

def square (k u : K) : K[X] := (X+C k)^2+C u

def cube (k u v : K) : K[X] := (X+C k)^3+C u*(X+C k)+C v

variable [CharZero K]

theorem Point.quadratic (h : Point P z k c 1) (hs : speed P ≠ 0)
    (he : (speed P).rootMultiplicity z = 1) :
    ∃ a : K, a ≠ 0 ∧ form (site P z) 2 = C a*square k (2*c) := by
  have h₁ := h.first
  have h₀ := Point.next (m := 0) h
  let f := form (site P z) 2
  change f.coeff 0 = _ at h₀
  change f.coeff 1 = _ at h₁
  have ht : f.coeff 0 = (2*c+k^2)*f.coeff 2 := by
    rw [h₀]
    change _ * (f.coeff 2 * _) = _
    norm_num
    ring
  have hu : f.coeff 1 = 2*k*f.coeff 2 := by rw [h₁];norm_num [f]; ring
  have hd : f.natDegree ≤ 2 := form_degree _ _
  refine ⟨_,form_top hs he,?_⟩
  change f = C (f.coeff 2)*_
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f (show f.natDegree < 3 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,ht,hu,map_add,
    map_mul,map_pow,map_ofNat,square]
  ring

theorem Point.cubic (h : Point P z k c 2) (hs : speed P ≠ 0)
    (he : (speed P).rootMultiplicity z = 2) :
    ∃ a v : K, a ≠ 0 ∧ form (site P z) 3 = C a*cube k (3*c) v := by
  have h₂ := h.first
  have h₁ := Point.next (m := 1) h
  let f := form (site P z) 3
  let a := f.coeff 3
  have hn : a ≠ 0 := form_top hs he
  have ht : f.coeff 1 = (3*c+3*k^2)*a := by
    change (form (site P z) (1+1+1)).coeff 1 = _
    rw [h₁]
    change _ * (a * _) = _
    norm_num
    ring
  have hu : f.coeff 2 = 3*k*a := by
    change (form (site P z) (2+1)).coeff 2 = _
    rw [h₂]
    change k*(a*_) = _
    norm_num
    ring
  have hd : f.natDegree ≤ 3 := form_degree _ _
  let v := f.coeff 0 / a-k^3-3*c*k
  have hv : f.coeff 0 = (v+k^3+3*c*k)*a := by
    unfold v
    rw [add_right_comm _ (k^3),sub_add_cancel,sub_add_cancel,div_mul_cancel₀ _ hn]
  refine ⟨a,v,hn,?_⟩
  change f = _
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f (show f.natDegree < 4 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hv,ht,hu,map_add,
    map_mul,map_pow,map_ofNat,cube]
  change _ + C a * X^3 = _
  ring

omit [CharZero K] in
theorem site_degree (hs : speed P ≠ 0)
    (he : (speed P).rootMultiplicity z = m) :
    (form (site P z) (m+1)).natDegree = m+1 :=
  (form_degree _ _).antisymm (le_natDegree_of_ne_zero (form_top hs he))

end J2.AxisEight
